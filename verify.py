#!/usr/bin/env python3
"""Run the complete experiment from a clean source tree. No downloads."""
from pathlib import Path
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory
import hashlib
import platform
import sys
import unittest

ROOT = Path(__file__).resolve().parent


def step(*args):
    print('\n$', 'python3 -B', *args, flush=True)
    run([executable, '-B', *args], cwd=ROOT, check=True, timeout=120)


def unit_tests():
    print('\nRunning tests/ (no skips allowed)', flush=True)
    suite = unittest.defaultTestLoader.discover(str(ROOT / 'tests'))
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    if not result.testsRun or not result.wasSuccessful() or result.skipped:
        sys.exit('STOP: unit tests failed, missing or skipped')


if __name__ == '__main__':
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
        step('verification/native.py')
        step('verification/wasm.py')
        step('verification/objects.py')
        step('verification/doccheck.py')
    print('\nPASS: complete experiment')
