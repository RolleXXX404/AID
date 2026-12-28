"""Local source anchors and executable AID adapters for the finite IPC experiment."""

from __future__ import annotations

from functools import lru_cache
from hashlib import sha256
import os
from pathlib import Path
import subprocess

from aidllvm import emit
from model import run
from objectinfo import inspect_elf, require
from verification.aid_core import NOTIFICATION_REVISION as REVISION, example_module
from verification.frontend import checked_ir
from verification.publication import check_paths, instructions

ABI = 'abi/src/lib.rs'
RING = 'kernel/nucleus/src/ring.rs'
NOTIFY = 'kernel/nucleus/src/notify.rs'
DIGESTS = {
    ABI: '7840faedd85c39a102009475e12b81d5812d32dcc0daee7918ee3f921cca8401',
    RING: '37af83c11ed66adc3d65d7afb32ecd098912f5e566979e67408a317597334f1e',
    NOTIFY: '7b35cbb76eb3f7480dac3765474ffd6ab851878b93b501765b091c55a77f1938',
}
ANCHORS = {
    ABI: {
        'abi': 'pub const ABI_VERSION: u32 = 2;',
        'signal': 'pub const NOTIFY_SIGNAL: u64 = 28;',
        'wait': 'pub const NOTIFY_WAIT: u64 = 29;',
        'cancel': 'pub const RING_CANCEL: u64 = 58;',
        'sqe': 'pub struct Sqe {',
        'cqe': 'pub struct Cqe {',
        'cancelled': 'Cancelled = 11,',
    },
    RING: {
        'space': 'fn can_reserve(',
        'take': 'fn take(&mut self, words:',
        'post': 'fn post(&mut self, cqe:',
        'retire': 'fn retire(',
        'add': 'fn add(',
        'recheck': 'pub fn check_queued(',
        'deliver': 'pub fn deliver(',
        'cancel': 'pub fn cancel(id: u32, user_data:',
    },
    NOTIFY: {
        'return_bits': 'fn deliver_ring(',
        'send': 'fn signal_as(',
        'arm': 'fn wait_ring(',
        'withdraw': 'pub fn cancel_req(',
    },
}
CANCELLED = -11
MASK32 = (1 << 32) - 1
SQ_SIZE = 2
CQ_SIZE = 2 * SQ_SIZE


def core_manifest(repository: Path):
    """Read the exact local Git objects. Do not fetch, switch revisions or look at working files."""
    files = {}
    env = dict(os.environ, GIT_ALLOW_PROTOCOL='file', GIT_NO_LAZY_FETCH='1', GIT_TERMINAL_PROMPT='0')
    for path, digest in DIGESTS.items():
        data = subprocess.check_output(
            [
                'git',
                '--no-replace-objects',
                '-C',
                repository.resolve(),
                'cat-file',
                'blob',
                f'{REVISION}:{path}',
            ],
            env=env,
            timeout=30,
        )
        require(sha256(data).hexdigest() == digest, f'{path}: wrong pinned source')
        lines = data.decode('utf-8').splitlines()
        anchors = {}
        for label, prefix in ANCHORS[path].items():
            matches = [i for i, line in enumerate(lines, 1) if line.lstrip().startswith(prefix)]
            require(len(matches) == 1, f'{path}: invalid anchor {label}')
            anchors[label] = matches[0]
        files[path] = {'sha256': digest, 'lines': anchors}
    return {'revision': REVISION, 'abi': 2, 'files': files}


def words(tag, status):
    require(status in (0, CANCELLED), 'unknown completion status')
    return (tag, status & MASK32, int(status == 0), 0)


class Client:
    """Only these two transitions invoke AID. The kernel and dispatch policy are explicit abstractions."""

    def __init__(self, rust: bool):
        self.artifacts = {}
        self.modules = {}
        for op, stem in (('post_notify', 'submission'), ('accept_cqe', 'ack')):
            source, module = example_module(f'systems/{stem}', 'aarch64')
            ir = checked_ir(source, module, rust)
            obj = emit(ir, 'aarch64', 'obj', 2)
            code = instructions(obj, op)
            check_paths(op, code)
            info, _ = inspect_elf(obj, 'aarch64', {})
            (symbol,) = (f for f in info['functions'] if f['name'] == op)
            line = next(i for i, s in enumerate(source.splitlines(), 1) if s.startswith('proc ' + op + '('))
            self.artifacts[op] = {
                'file': f'examples/systems/{stem}.aid',
                'line': line,
                'source_sha256': sha256(source.encode()).hexdigest(),
                'llvm_ir_sha256': sha256(ir.encode()).hexdigest(),
                'aarch64_o2_elf_sha256': sha256(obj).hexdigest(),
                'symbol_sha256': symbol['sha256'],
                'bytes': symbol['bytes'],
                'instructions': code,
            }
            proc = module.procs[op]
            fields = tuple(field.name.s for field in proc.params[0][1].record.fields)
            self.modules[op] = (module, fields)

    @lru_cache(maxsize=64)
    def wait(self, tail, tag, handle):
        module, fields = self.modules['post_notify']
        after = (tail + 1) & MASK32
        slot = {'row': dict.fromkeys(fields, 0xDEAD), 'tail': tail, 'next': after}
        trace = run(module, 'post_notify', [slot, tag, handle, 0, 1])
        q = trace['slots']['q']
        row = tuple(q['row'][f] for f in fields)
        require(
            trace['result'] == 0
            and trace['events'][-1] == ['release', 'q', after]
            and q['tail'] == after
            and row == (29, tag, handle, 0, 0, 0, 0, 0),
            'WAIT encoding or release disagrees with ABI',
        )
        return row

    @lru_cache(maxsize=128)
    def accept(self, head, row, expected):
        module, fields = self.modules['accept_cqe']
        after = (head + 1) & MASK32
        receipt = {'row': dict(zip(fields, row, strict=True)), 'head': head, 'next': after}
        trace = run(module, 'accept_cqe', [receipt, *expected])
        code = next((i for i, (a, b) in enumerate(zip(row, expected, strict=True), 1) if a != b), 0)
        require(
            trace['result'] == code
            and trace['receipts']['c']['row'] == receipt['row']
            and trace['receipts']['c']['head'] == (head if code else after)
            and trace['events'][-1] == (['retain', 'c'] if code else ['release', 'c', after]),
            'CQ receipt did not implement full-word match and a single conditional release',
        )
        return code
