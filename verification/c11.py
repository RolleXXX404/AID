"""Run a freestanding test_abi client on a native host and selected guest targets."""

import shutil
import subprocess

from aidllvm import SIMD_DEFAULTS, resolve_simd
from audit import closed
from objectinfo import require
from verification.cross import FLAGS
from verification.frontend import ROOT
from verification.loops.checks import PROFILES
from verification.vector.checks import CFLAGS, FREESTANDING

SCRIPT = """const fs=require('fs');
const moduleObj = new WebAssembly.Module(fs.readFileSync('test.wasm'));
if (WebAssembly.Module.imports(moduleObj).length) throw Error('unexpected imports');
const {test_abi}=new WebAssembly.Instance(moduleObj).exports;
const code=test_abi();
if(code!==0) throw Error('guest failure at line '+code);
"""


def execute(folder, *args, reject=None):
    task = subprocess.run(args, cwd=folder, timeout=90, capture_output=True)
    if reject is not None:
        require(
            task.returncode != 0 and reject in task.stderr,
            f'wrong rejection from {args[0]}: {task.stderr[:200]!r}',
        )
    elif task.returncode:
        raise ValueError(f'{args[0]} returned {task.returncode}, {task.stderr[:500]!r}')


def exercise(folder, target, objects, cross, host, *, driver, fp=False, simd=None):
    guest = target == 'wasm32'
    profile = resolve_simd(target,simd) or SIMD_DEFAULTS[target]
    cc = shutil.which('clang-19') or shutil.which('clang')
    require(cc, 'missing Clang')
    arithmetic = ['-ffp-contract=off', '-fno-fast-math', '-fno-math-errno'] if fp else []
    common = [*CFLAGS, *FREESTANDING, *arithmetic, '-I.']
    if target == host and profile == SIMD_DEFAULTS[host]:
        execute(folder, 'cc', *CFLAGS, *arithmetic, '-I.', '-no-pie', driver, *objects, '-o', 'native')
        execute(folder, folder / 'native')
        print(f'PASS host {target} C11 caller', flush=True)
    wrong = 'aarch64-linux-gnu' if guest else 'wasm32'
    reason = b'AID guest declarations' if guest else b'AID requires 64-bit pointers'
    execute(folder, cc, f'--target={wrong}', *common, '-fsyntax-only', driver, reject=reason)
    if guest:
        execute(folder, cc, '--target=wasm32', *common, '-c', driver, '-o', 'guest.o')
        execute(
            folder, 'wasm-ld', '--no-entry', '--export=test_abi', 'guest.o', *objects, '-o', 'test.wasm'
        )
        execute(folder, 'node', '-e', SCRIPT)
        print('PASS Node Wasm32 C11 guest, zero imports', flush=True)
    elif cross:
        flags = FLAGS[target]
        if fp and target == 'aarch64':
            flags = ['-march=armv8-a']
        if fp and target == 'riscv64':
            flags = ['-march=rv64imafd', '-mabi=lp64', '-mno-relax']
        opts = [cc, f'--target={target}-linux-gnu', *flags, *common, '-fno-pie', '-c']
        execute(folder, *opts, driver, '-o', 'client.o')
        execute(folder, *opts, ROOT / 'verification/cross.c', '-o', 'start.o')
        execute(folder, 'ld.lld', '-static', '-e', '_start', 'start.o', 'client.o', *objects, '-o', 'test')
        closed((folder / 'test').read_bytes())
        for cpu in PROFILES[profile]:
            execute(folder, f'qemu-{target}', '-cpu', cpu, folder / 'test')
        print(f'PASS QEMU user {target} {len(PROFILES[profile])} CPU profiles', flush=True)
