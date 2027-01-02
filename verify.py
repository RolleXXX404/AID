#!/usr/bin/env python3
"""Check AID Language locally. No downloads or changes to the aid-core checkout."""
import argparse
import hashlib
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from verification.core_revisions import PINS, REVISION, local_object

ROOT = Path(__file__).resolve().parent
PORTABLE = ('core', 'wire', 'queue', 'flow', 'joins', 'receipt', 'multiple', 'records', 'system_layout', 'fusion', 'specialize',
            'proof', 'abi', 'guest_abi', 'cli', 'report', 'retry_facts', 'liveness', 'left_shift')


def step(*args, timeout=120):
    print('\n$', 'python3 -B', *args, flush=True)
    try:
        subprocess.run([sys.executable, '-B', *args], cwd=ROOT, check=True, timeout=timeout)
    except subprocess.CalledProcessError as error:
        sys.exit(f'STOP: {args[0]} returned {error.returncode}')
    except subprocess.TimeoutExpired:
        sys.exit(f'STOP: {args[0]} exceeded {timeout} seconds')


def unit_tests(portable):
    print('\nRunning tests/ (no skips allowed)', flush=True)
    loader = unittest.defaultTestLoader
    tests = ROOT / 'tests'
    if portable:
        suite = unittest.TestSuite()
        for name in PORTABLE:
            group = loader.discover(str(tests), pattern=f'test_{name}.py')
            if not group.countTestCases():
                sys.exit(f'STOP: missing test group {name}')
            suite.addTests(group)
    else:
        suite = loader.discover(str(tests))
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    if not result.testsRun or not result.wasSuccessful() or result.skipped:
        sys.exit('STOP: unit tests failed, missing or skipped')


def main(args):
    if args.aid_core:
        revision = PINS[args.aid_core_revision] if args.aid_core_revision else REVISION
        try:
            local_object(args.aid_core, revision)
        except ValueError as error:
            sys.exit(f'STOP: {error}')
    print(platform.system(), platform.machine(), 'Python', platform.python_version(), flush=True)
    if args.portable:
        print('Portable checks: frontend, IR, source model, diagnostics and slot protocols', flush=True)
    else:
        from aidllvm import version
        print('Checking LLVM library', flush=True)
        try:
            print('LLVM', version(), flush=True)
        except (RuntimeError, OSError) as exc:
            sys.exit(f'STOP: {exc} Use --portable for frontend checks without LLVM.')
    with TemporaryDirectory() as work:
        fresh = Path(work) / 'ipc.ll'
        step('aidc.py', 'raw', 'examples/ipc.aid', '-o', str(fresh))
        ir = fresh.read_bytes()
        if ir != (ROOT / 'verification/ipc.ll').read_bytes():
            sys.exit('STOP: source and frozen IR disagree')
        print('Fresh IR == verification/ipc.ll, sha256:', hashlib.sha256(ir).hexdigest(), flush=True)
        unit_tests(args.portable)
        step('verification/protocol.py')
        frontend = ['--rust'] if args.rust else []
        if args.rust:
            step('verification/rust_frontend.py', timeout=900)
        step('verification/retry_contracts.py', *frontend, timeout=300)
        if args.portable:
            print('\nPASS: portable checks')
            return
        step('verification/postconditions.py', *frontend, timeout=600)
        step('verification/system_contracts.py',*frontend,timeout=600)
        step('verification/observations.py', *frontend, timeout=600)
        step('verification/event_order.py', *frontend, timeout=600)
        step('verification/systems.py',*frontend,*(['--cross'] if args.cross else []),timeout=600)
        step('verification/typed_rings.py', *frontend, timeout=180)
        step('verification/proof.py', str(fresh))
        step('verification/contracts.py', *frontend)
        step('verification/fusion.py', *frontend)
        step('verification/linear_ir.py', *frontend)
        step('verification/publication.py', *frontend)
        step('verification/ordered_a64.py', *frontend)
        step('verification/retry_a64.py', *frontend, timeout=180)
        step('verification/observe_a64.py', *frontend, timeout=180)
        step('verification/guards_a64.py', *frontend)
        step('verification/access.py', *frontend)
        step('verification/native.py', *frontend)
        step('verification/records.py', *frontend, timeout=180)
        step('verification/wasm.py', *frontend)
        if args.rust:
            step('-m', 'verification.records_host', timeout=180)
        step('-m', 'verification.vector.checks', *frontend,
             *(['--cross'] if args.cross else []), timeout=600)
        step('-m', 'verification.loops.schedule', *frontend, timeout=300)
        step('-m', 'verification.loops.history', *frontend, timeout=300)
        if args.rust:
            step('-m', 'verification.arithmetic.logic', timeout=180)
            step('-m', 'verification.arithmetic.saved_flags', timeout=300)
            step('-m', 'verification.arithmetic.when_flags', timeout=180)
        step('-m', 'verification.loops.checks', *frontend,
             *(['--cross'] if args.cross else []), timeout=600)
        step('verification/objects.py')
        step('verification/doccheck.py')
        if args.cross:
            step('-m', 'verification.loops.wasm_masks', *frontend, timeout=300)
            step('-m', 'verification.wasm_exports', *frontend, timeout=180)
            if args.rust:
                step('-m', 'verification.arithmetic.boolean', '--cross', timeout=180)
                step('-m', 'verification.loops.flags', '--cross', timeout=300)
                step('-m', 'verification.arithmetic.angles', timeout=300)
                step('-m', 'verification.blocks', timeout=300)
                step('-m', 'verification.row_borrows', timeout=300)
                step('-m', 'verification.budgets', '--cross', timeout=300)
                step('-m', 'verification.block_scale', '--samples', '1', timeout=90)
            step('verification/listings.py')
            step('verification/joins_native.py', *frontend, timeout=360)
            step('verification/cross.py', *frontend, timeout=600)
        if args.aid_core is not None:
            options = ['--qemu'] if args.qemu else []
            if args.live:
                options.append('--live')
            if args.specialized:
                options.append('--specialized')
            if args.modular:
                options.append('--modular')
            if args.uefi:
                options.append('--uefi')
            pin = ['--revision', args.aid_core_revision] if args.aid_core_revision else []
            step('verification/aid_core.py', str(args.aid_core.resolve()), *pin, *options, *frontend,
                 timeout=None if options else 600)
    print('\nPASS: complete experiment')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--portable', action='store_true', help='frontend checks without LLVM or Z3')
    parser.add_argument('--aid-core', type=Path, help='also compare against a local aid-core Git checkout')
    parser.add_argument('--aid-core-revision', choices=PINS,
                        help='local AID Core snapshot, default ' + REVISION[:7])
    parser.add_argument('--qemu', action='store_true', help='also boot the AArch64 EL0 probe in AID Core')
    parser.add_argument('--live', action='store_true', help='test mapped AID SQ/CQ in local QEMU EL0')
    parser.add_argument('--specialized', action='store_true', help='use fixed offsets for N=8 in --live')
    parser.add_argument('--modular', action='store_true', help='use modular SQ/CQ and bounded polling in --live')
    parser.add_argument('--uefi', action='store_true', help='also boot A2 with EDK2, ACPI and 16 KiB pages')
    parser.add_argument('--rust', action='store_true', help='compare front ends and use Rust IR for machine tests')
    parser.add_argument('--cross', action='store_true', help='also run ELF tests with QEMU user-mode')
    parser.add_argument('--report', type=Path, help='save output and environment in a new Markdown file')
    options = parser.parse_args()
    if options.aid_core_revision and not options.aid_core:
        parser.error('--aid-core-revision requires --aid-core PATH')
    if options.specialized and not options.live:
        parser.error('--specialized requires --live')
    if options.modular and not options.live:
        parser.error('--modular requires --live')
    if (options.qemu or options.uefi or options.live) and not options.aid_core:
        parser.error('guest tests (--live, --qemu, --uefi) require --aid-core PATH')
    if options.portable and (options.aid_core or options.cross):
        parser.error('--portable cannot be combined with machine tests')
    if options.report is not None:
        from verification.report import capture
        try:
            sys.exit(capture(options))
        except FileExistsError:
            parser.error('report path already exists. Choose a new Markdown file')
        except OSError as exc:
            sys.exit(f'Cannot write report: {exc}')
    main(options)
