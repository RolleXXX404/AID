#!/usr/bin/env python3
"""Run the complete experiment from a clean source tree. No downloads."""
from pathlib import Path
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory
import argparse
import hashlib
import platform
import sys
import unittest

ROOT = Path(__file__).resolve().parent


def step(*args, timeout=120):
    print('\n$', 'python3 -B', *args, flush=True)
    run([executable, '-B', *args], cwd=ROOT, check=True, timeout=timeout)


def unit_tests():
    print('\nRunning tests/ (no skips allowed)', flush=True)
    suite = unittest.defaultTestLoader.discover(str(ROOT / 'tests'))
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    if not result.testsRun or not result.wasSuccessful() or result.skipped:
        sys.exit('STOP: unit tests failed, missing or skipped')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--aid-core', type=Path, help='also compare against a local aid-core Git checkout')
    parser.add_argument('--qemu', action='store_true', help='also boot the AArch64 EL0 probe in AID Core')
    parser.add_argument('--uefi', action='store_true', help='also boot A2 with EDK2, ACPI and 16 KiB pages')
    parser.add_argument('--rust', action='store_true', help='compare front ends and execute Rust-generated IR')
    parser.add_argument('--cross', action='store_true', help='also run ELF tests with QEMU user-mode')
    args = parser.parse_args()
    if (args.qemu or args.uefi) and not args.aid_core:
        parser.error('--qemu and --uefi require --aid-core PATH')
    print(platform.system(), platform.machine(), 'Python', platform.python_version(), flush=True)
    with TemporaryDirectory() as work:
        fresh = Path(work) / 'ipc.ll'
        step('aidc.py', 'raw', 'examples/ipc.aid', '-o', str(fresh))
        ir = fresh.read_bytes()
        if ir != (ROOT/'verification/ipc.ll').read_bytes():
            sys.exit('STOP: source and frozen IR disagree')
        print('Fresh IR == verification/ipc.ll, sha256:', hashlib.sha256(ir).hexdigest(), flush=True)
        unit_tests()
        step('verification/protocol.py')
        step('verification/proof.py', str(fresh))
        frontend = ['--rust'] if args.rust else []
        if args.rust:
            step('verification/rust_frontend.py', timeout=900)
        step('verification/contracts.py', *frontend)
        step('verification/publication.py', *frontend)
        step('verification/native.py', *frontend)
        step('verification/wasm.py')
        step('verification/objects.py')
        step('verification/doccheck.py')
        if args.cross:
            step('verification/listings.py')
            step('verification/cross.py', *frontend, timeout=600)
        if args.aid_core is not None:
            options = ['--qemu'] if args.qemu else []
            if args.uefi:
                options.append('--uefi')
            step('verification/aid_core.py', str(args.aid_core.resolve()), *options, *frontend,
                 timeout=None if options else 600)
    print('\nPASS: complete experiment')
