#!/usr/bin/env python3
"""Compare AID against a pinned Git snapshot of aid-core. No network access."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))

from abi import interface
from aidllvm import emit
from audit import closed
from check import compile_source
from verification.doccheck import snippets
from verification.frontend import checked_ir
from verification.el0 import MATRIX, run_matrix
from verification.live import prepare
from verification.native import native_target

REVISION = '029271e23f08f4e0363bcae946bce5f2f9e3bf10'
NOTIFICATION_REVISION = '23f58dc7bab433789ab8364e723eaa1bc5b9d025'
CONTRACTS = {
    'access8': {
        name: (32, [('signal', 32, 1), ('int', 32, 1)])
        for name in ('sq_write_offset__n_8', 'cq_read_offset__n_8')
    },
    'ipc': {'ipc_extra': (64, [('int', 64, 1)])},
    'memory': {
        'peek': (64, [('view',64,8), ('int',64,1)]),
        'distance': (32, [('signal',32,1), ('int',32,1)]),
        'byte_count': (64, [('int',64,1)] * 2),
    },
    'completion': {
        'accept_cqe': (32, [('receipt', 64, 4)] + [('int', 64, 1)] * 4),
    },
    'notify': {
        'post_notify': (32, [('slot', 64, 8)] + [('int', 64, 1)] * 3 + [('int', 32, 1)]),
    },
    'queue': {
        'sq_space': (32, [('signal', 32, 1), ('int', 32, 1), ('int', 32, 1)]),
        'cq_space': (32, [('signal', 32, 1), ('int', 32, 1), ('int', 32, 1)]),
        'sq_offset': (32, [('int', 32, 1)] * 2),
        'cq_offset': (32, [('int', 32, 1)] * 2),
        'need_wakeup': (32, [('signal', 32, 1)]),
        'post_completion': (32, [('slot', 64, 4), ('view', 64, 4)]),
    },
    'wire/msg_info': {
        'ipc_extra': (64, [('int', 64, 1)]),
        'ipc_encode': (64, [('int', 64, 1)] * 5),
    },
    'ring': {
        'ring_bytes': (64, [('int', 64, 1)]),
        'post_signal': (32, [('slot', 64, 8)] + [('int', 64, 1)] * 3),
    },
}
CONTRACTS['contracts/sq'] = CONTRACTS['notify']
CONTRACTS['contracts/cq'] = CONTRACTS['completion']
CONTRACTS['systems/submission'] = CONTRACTS['notify']
CONTRACTS['systems/ack'] = CONTRACTS['completion']
CONTRACTS['systems/observe'] = {'observe_cq': CONTRACTS['memory']['distance']}


def snapshot(repository: Path, work: Path, *, revision: str = REVISION) -> Path:
    """Only materialize the pinned Git object. Never edit or build in the caller's checkout."""
    if revision not in (REVISION, NOTIFICATION_REVISION):
        raise ValueError('unsupported local aid-core revision')
    core = work / 'aid-core'
    core.mkdir()
    archive = work / 'source.tar'
    git = ['git', '--no-replace-objects', '-C', repository.resolve()]
    env = dict(os.environ, GIT_ALLOW_PROTOCOL='file', GIT_NO_LAZY_FETCH='1', GIT_TERMINAL_PROMPT='0')
    try:
        subprocess.run([*git, 'archive', '--format=tar', f'--output={archive.resolve()}', revision],
                       env=env, check=True, timeout=90)
    except subprocess.CalledProcessError:
        raise SystemExit(f'Cannot export aid-core {revision} from {repository}. '
                         'Check the repository path and fetch the pinned commit.') from None
    subprocess.run(['tar', '-xf', archive, '-C', core], check=True, timeout=90)
    archive.unlink()
    print(f'aid-core {revision} (Git archive)', flush=True)
    return core


def example_module(name: str, target: str, *, mutant: bool = False):
    if name == 'access8':
        from specialize import specialize
        from verification.access import ACCESS
        source = specialize(ACCESS.read_text(encoding='utf-8'), 'n', 8, target=target)
    else:
        source = (ROOT / 'examples' / f'{name}.aid').read_text(encoding='utf-8')
    if mutant:
        if name != 'ipc' or source.count('guard caps <= 4') != 1:
            raise ValueError('IPC control mutation no longer matches the source')
        source = source.replace('guard caps <= 4', 'guard caps < 4')
    module = compile_source(source, target)
    signatures = {proc: (p.result, [(t.kind, t.width, t.size) for _, t in p.params])
                  for proc, p in module.procs.items() if proc in module.exports}
    if signatures != CONTRACTS[name]:
        raise ValueError(f'{name}: AID signatures disagree with Rust FFI declarations')
    return source, module


def example_ir(name: str, target: str, *, mutant: bool = False, rust=False) -> str:
    source, module = example_module(name, target, mutant=mutant)
    return checked_ir(source, module, rust)


def build_object(work: Path, name: str, target: str, opt: int, *, mutant: bool = False,
                 binding: str | None = None, rust=False) -> Path:
    source, module = example_module(name, target, mutant=mutant)
    data = emit(checked_ir(source, module, rust), target, 'obj', opt)
    closed(data)
    obj = work / (Path(name).name + '.o')
    obj.write_bytes(data)
    if binding:
        suffix = {'c': '.h', 'rust': '.rs'}[binding]
        obj.with_suffix(suffix).write_text(interface(module, binding), encoding='utf-8')
    return obj


def cargo_env():
    env = dict(os.environ, CARGO_NET_OFFLINE='true')
    for key in ('CARGO_TARGET_DIR', 'CARGO_BUILD_TARGET', 'RUSTFLAGS',
                'CARGO_ENCODED_RUSTFLAGS', 'AID_STD_PROBE'):
        env.pop(key, None)
    return env


def compare_host(core: Path, work: Path, *, rust=False, queue_repeat=1):
    target = native_target()
    env = cargo_env()
    subprocess.run(['cargo', 'build', '--offline', '--locked', '--release', '-p', 'aid-abi'],
                   cwd=core, env=env, check=True, timeout=120)
    abi = core / 'target/release/libaid_abi.rlib'

    def link(program, opt, module, *other_objects):
        binary = work / program
        rust_env = dict(env, AID_MODULE_DECLS=str(module.with_suffix('.rs').resolve()),
                        AID_RING_DECLS=str((work / 'ring.rs').resolve()))
        subprocess.run(['rustc', '--edition=2024', HERE / 'core' / (program + '.rs'),
                        '--extern', f'aid_abi={abi}', '-Cpanic=abort', f'-Copt-level={opt}',
                        *(f'-Clink-arg={obj}' for obj in (module, *other_objects)), '-o', binary],
                       cwd=work, env=rust_env, check=True, timeout=90)
        return binary

    example, = snippets('abi.md', 'rust')
    (work / 'caller.rs').write_text(example, encoding='utf-8')
    for opt, mutant in [(0, False), (2, False), (2, True)]:
        print(f'{target} Linux O{opt}' + (' (negative control)' if mutant else ''), flush=True)
        ipc = build_object(work, 'ipc', target, opt, mutant=mutant, rust=rust)
        ring = build_object(work, 'ring', target, opt, binding='rust', rust=rust)
        binary = link('host', opt, ring, ipc)
        if not mutant:
            subprocess.run([binary], check=True, cwd=work, timeout=60)
            subprocess.run(['rustc', '--edition=2024', 'caller.rs', '-Clink-arg=ring.o',
                            '-o', 'caller'], cwd=work, env=env, check=True, timeout=90)
            subprocess.run([work / 'caller'], cwd=work, check=True, timeout=30)
            print('PASS Rust caller from docs/abi.md', flush=True)
            queue = build_object(work, 'queue', target, opt, binding='rust', rust=rust)
            queue_test = link('queue', opt, queue, ring)
            for attempt in range(queue_repeat):
                if queue_repeat > 1:
                    print(f'SQ/CQ repetition {attempt + 1}/{queue_repeat}', flush=True)
                subprocess.run([queue_test], check=True, cwd=work, timeout=100)
            wire = build_object(work, 'wire/msg_info', target, opt, binding='rust', rust=rust)
            subprocess.run([link('wire', opt, wire)], check=True, cwd=work, timeout=60)
            continue
        control = subprocess.run([binary], cwd=work, capture_output=True, text=True, timeout=60)
        expected = 'IPC mismatch x8=0x0000000000400000 Rust=0x0000000000000000 AID=0xffffffffffffffff'
        if control.returncode != 42 or control.stderr.strip() != expected:
            raise RuntimeError(f'unexpected negative control: {control.returncode} {control.stderr}')
        print('PASS negative control:', expected, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repository', type=Path, help='local Git checkout containing ' + REVISION)
    parser.add_argument('--rust', action='store_true', help='use the checked Rust front end')
    parser.add_argument('--queue-repeat', type=int, default=1,
                        help='repeat the SQ/CQ test per optimization level')
    parser.add_argument('--live', action='store_true', help='exercise real SQ/CQ in local QEMU EL0')
    parser.add_argument('--specialized', action='store_true', help='use checked fixed offsets for N=8')
    parser.add_argument('--modular', action='store_true', help='use modular SQ/CQ and bounded polling in --live')
    parser.add_argument('--qemu', action='store_true', help='also run the AArch64 EL0 matrix')
    parser.add_argument('--uefi', action='store_true', help='also boot the 12-vCPU A2 UEFI/ACPI profile')
    parser.add_argument('--smp', type=int, nargs='+', choices=MATRIX, help='select QEMU vCPU counts')
    args = parser.parse_args()
    if args.specialized and not args.live:
        parser.error('--specialized requires --live')
    if args.modular and not args.live:
        parser.error('--modular requires --live')
    if args.live and not args.uefi:
        args.qemu = True
    if args.smp and not args.qemu:
        parser.error('--smp requires --qemu')
    if args.queue_repeat < 1:
        parser.error('--queue-repeat must be positive')
    with tempfile.TemporaryDirectory(prefix='aid-abi-') as tmp:
        work = Path(tmp)
        core = snapshot(args.repository, work)
        compare_host(core, work, rust=args.rust, queue_repeat=args.queue_repeat)
        if args.qemu or args.uefi:
            obj = build_object(work, 'ipc', 'aarch64', 2, rust=args.rust)
            cpus = (args.smp or MATRIX) if args.qemu else ()
            live = prepare(example_module, rust=args.rust, specialized=args.specialized,
                           modular=args.modular) if args.live else None
            run_matrix(core, obj, cargo_env(), cpus, uefi=args.uefi, live=live)


if __name__ == '__main__':
    main()
