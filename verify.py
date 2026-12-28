#!/usr/bin/env python3
"""Run the complete experiment from a clean source tree. No downloads."""
from pathlib import Path
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory
import hashlib
import platform
import sys

ROOT = Path(__file__).resolve().parent


def step(*args):
    print('\n$', 'python3 -B', *args, flush=True)
    run([executable, '-B', *args], cwd=ROOT, check=True, timeout=120)


if __name__ == '__main__':
    print(platform.system(), platform.machine(), 'Python', platform.python_version(), flush=True)
    with TemporaryDirectory() as work:
        fresh = Path(work) / 'ipc.ll'
        step('aidc.py', 'raw', 'examples/ipc.aid', '-o', str(fresh))
        ir = fresh.read_bytes()
        if ir != (ROOT/'verification/ipc.ll').read_bytes():
            sys.exit('STOP: source and frozen IR disagree')
        print('Fresh IR == verification/ipc.ll, sha256:', hashlib.sha256(ir).hexdigest(), flush=True)
        step('-m', 'unittest', 'discover', '-s', 'tests', '-v')
        step('verification/protocol.py')
        step('verification/proof.py', str(fresh))
        step('verification/native.py')
        step('verification/wasm.py')
        step('verification/objects.py')
        step('verification/doccheck.py')
    print('\nPASS: complete experiment')
