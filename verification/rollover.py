#!/usr/bin/env python3
"""Exercise real u32 transitions in a disposable, deliberately seeded AID Core.

This is a separate experiment. It never participates in the stock --live run.
Only the initial values in ring setup change. The queue operations are original.
"""
from __future__ import annotations

import argparse
from contextlib import contextmanager
from hashlib import sha256
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from verification.aid_core import build_object, cargo_env, example_module, snapshot
from verification.el0 import DIRECT, MATRIX, UEFI, boot_installed, install_probe, source_stamp
from verification.live import prepare

RING = Path('kernel/nucleus/src/ring.rs')
CLIENT = Path('user/init/src/aid_live.rs')
ORIGINAL = 'aeeb1ee04de5b461c303cb2949f33fb86297545bd171c11b06486d30d56b7a82'

# Only opt in the nine rings of this probe, during creation and before LIVE.
# Both client-owned cursor words must already carry the chosen initial value.
CHECK = '''        let aid_test_ticket = 0u32.wrapping_sub(if entries == 8 { 30 } else { entries });
        let aid_test_ring = g.word(abi::SQ_TAIL).load(Ordering::Acquire) == aid_test_ticket
            && g.word(abi::CQ_HEAD).load(Ordering::Acquire) == aid_test_ticket;
'''
SEED = '''        if aid_test_ring {
            g.sq_head = aid_test_ticket;
            g.cq_tail = aid_test_ticket;
            for off in [abi::SQ_HEAD, abi::SQ_TAIL, abi::CQ_HEAD, abi::CQ_TAIL] {
                g.word(off).store(aid_test_ticket, Ordering::Relaxed);
            }
        }
'''
CLIENT_SEED = '''    let start = if n == 8 { 0xffff_ffe2u32 } else { u32::MAX - (n - 1) };
    // SAFETY: this is an aligned, private mapping before RING_CREATE.
    for offset in [ring::SQ_TAIL, ring::CQ_HEAD] {
        let p = (base as *mut u8).wrapping_add(offset).cast::<u32>();
        unsafe { AtomicU32::from_ptr(p) }.store(start, Ordering::Release);
    }'''


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError('unexpected ring setup or client layout')
    return text.replace(old, new)


def instrument(kernel, adapter):
    if sha256(kernel).hexdigest() != ORIGINAL:
        raise ValueError('unexpected ring.rs revision')
    begin = '        g.pages = pages;\n'
    end = '        g.word(abi::ENTRIES).store(entries, Ordering::Release);'
    code = replace_once(kernel.decode('utf-8'), begin, begin + CHECK)
    code = replace_once(code, end, SEED + end)
    client = replace_once(adapter.decode('utf-8'), '    let start = 0u32;', CLIENT_SEED)
    return code.encode('utf-8'), client.encode('utf-8')


@contextmanager
def seeded(core: Path):
    """Apply the test fixture to the temporary archive and verify its removal."""
    kernel, adapter = core / RING, core / CLIENT
    if ((core / '.git').exists() or not all(p.is_file() and p.resolve() == core.resolve() / rel
                                           for p, rel in ((kernel, RING), (adapter, CLIENT)))):
        raise ValueError('expected a disposable archive with the live client installed')
    original = source_stamp(core)
    old_kernel, old_client = kernel.read_bytes(), adapter.read_bytes()
    new_kernel, new_client = instrument(old_kernel, old_client)
    print('TEST ONLY: nonzero initial SQ/CQ cursors in a temporary AID Core archive')
    print(f'ring.rs original={ORIGINAL} seeded={sha256(new_kernel).hexdigest()}', flush=True)
    try:
        kernel.write_bytes(new_kernel)
        adapter.write_bytes(new_client)
        modified = source_stamp(core)
        if modified == original:
            raise ValueError('test initialization was not installed')
        yield
        if source_stamp(core) != modified or adapter.read_bytes() != new_client:
            raise ValueError('unexpected change during rollover test')
    finally:
        kernel.write_bytes(old_kernel)
        adapter.write_bytes(old_client)
        if source_stamp(core) != original or adapter.read_bytes() != old_client:
            raise ValueError('could not restore temporary rollover fixture')
    print(f'PASS restored disposable archive, source stamp: {original}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repository', type=Path, help='local Git checkout containing the pinned revision')
    parser.add_argument('--rust', action='store_true', help='use the checked Rust front end')
    parser.add_argument('--specialized', action='store_true', help='exercise fixed offsets at N=8')
    parser.add_argument('--modular', action='store_true', help='use the modular client')
    parser.add_argument('--smp', type=int, nargs='+', choices=MATRIX, default=[1, 4])
    parser.add_argument('--uefi', action='store_true', help='also run the A2 ACPI profile')
    args = parser.parse_args()
    runs = [(DIRECT, n) for n in args.smp]
    if args.uefi:
        runs.append((UEFI, 12))
    with tempfile.TemporaryDirectory(prefix='aid-rollover-') as tmp:
        work = Path(tmp)
        core = snapshot(args.repository, work)
        original = source_stamp(core)
        ipc = build_object(work, 'ipc', 'aarch64', 2, rust=args.rust)
        client = prepare(example_module, rust=args.rust, specialized=args.specialized, modular=args.modular)
        install_probe(core, ipc, client)
        if source_stamp(core) != original:
            raise ValueError('unexpected change before rollover test')
        with seeded(core):
            boot_installed(core, ipc, cargo_env(), runs, client, rollover=True)


if __name__ == '__main__':
    main()
