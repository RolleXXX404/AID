"""Compile and link one C11 client against freshly built native and Wasm32 declarations."""

from __future__ import annotations

import argparse
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from abi_peer import compare
from aidllvm import SIMD_DEFAULTS, emit_bundle
from audit import closed
from check import compile_source
from objectinfo import require
from semantic_verify import checked
from verification.cross import FLAGS
from verification.frontend import ROOT, checked_ir
from verification.loops.checks import PROFILES
from verification.native import native_target
from verification.strata import MANIFEST, TARGETS, case, check_files
from verification.vector.checks import CFLAGS, FREESTANDING

HERE = Path(__file__).parent
UNITS = ('floor', 'archive', 'dispatch', 'fleet', 'routing', 'telemetry')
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


def prepare(folder, read, target, baseline):
    guest = target == 'wasm32'
    objects = []
    for unit in (*UNITS, 'stream'):
        text = read(f'aid/{unit}.aid')
        if unit == 'stream' and guest:
            _, err, _ = checked(text, target, True)
            require(err and err.code == 'E07', 'atomic stream must be rejected for the guest')
            continue
        m = compile_source(text, target, loops='auto')
        simd = SIMD_DEFAULTS[target] if unit == 'routing' else None
        raw = checked_ir(text, m, True, simd=simd)
        generated = emit_bundle(raw, target, 3, simd=simd, loop_counts={})
        files = {
            'raw.ll': raw.encode(),
            'target.ll': generated['ir'],
            'module.s': generated['asm'],
            'module.o': generated['obj'],
        }
        check_files(read, target, unit, files)
        if not guest:
            closed(generated['obj'], target=target, opt=3)
        info = interface(m, simd=simd)
        baseline.setdefault(unit, info)
        compare(m, baseline[unit], simd=simd)
        header = interface(m, 'target-c')
        if not guest:
            require(header == interface(m, 'c'), 'changed native C declarations')
        (folder / f'{unit}.h').write_text(header, encoding='ascii')
        obj = folder / f'{unit}.o'
        obj.write_bytes(generated['obj'])
        objects.append(obj)
    print(
        f'PASS {target} {len(objects)} logical interfaces, two frontends, reference O3 hashes', flush=True
    )
    return objects


def exercise(folder, target, objects, cross, host):
    guest = target == 'wasm32'
    cc = shutil.which('clang-19') or shutil.which('clang')
    require(cc, 'missing Clang')
    driver = HERE / 'caller.c'
    common = [*CFLAGS, *FREESTANDING, '-I.']
    if target == host:
        execute(folder, 'cc', *CFLAGS, '-I.', '-no-pie', driver, *objects, '-o', 'native')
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
        print('PASS Node Wasm32 C11 guest, zero imports, atomic stream rejected with E07', flush=True)
    elif cross:
        opts = [cc, f'--target={target}-linux-gnu', *FLAGS[target], *common, '-fno-pie', '-c']
        execute(folder, *opts, driver, '-o', 'client.o')
        execute(folder, *opts, ROOT / 'verification/cross.c', '-o', 'start.o')
        execute(folder, 'ld.lld', '-static', '-e', '_start', 'start.o', 'client.o', *objects, '-o', 'test')
        closed((folder / 'test').read_bytes())
        for cpu in PROFILES[SIMD_DEFAULTS[target]]:
            execute(folder, f'qemu-{target}', '-cpu', cpu, folder / 'test')
        print(f'PASS QEMU user {target} {len(PROFILES[SIMD_DEFAULTS[target]])} CPU profiles', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('project', type=Path)
    parser.add_argument('--cross', action='store_true')
    args = parser.parse_args()
    read = case(args.project)
    print('Strata SHA256SUMS', MANIFEST, flush=True)
    baseline = {}
    with TemporaryDirectory() as work:
        for target in TARGETS:
            folder = Path(work) / target
            folder.mkdir()
            objects = prepare(folder, read, target, baseline)
            exercise(folder, target, objects, args.cross, native_target())
    print(
        'PASS each execution checked 384 archive limits, 384 robot records, 768 wave origins and wrong-target compilation controls'
    )


if __name__ == '__main__':
    main()
