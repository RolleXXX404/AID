"""Compile and link one C11 client against freshly built native and Wasm32 declarations."""

from __future__ import annotations

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from abi import interface
from abi_peer import compare
from aidllvm import SIMD_DEFAULTS, emit_bundle
from audit import closed
from check import compile_source
from objectinfo import require
from semantic_verify import checked
from verification.c11 import exercise
from verification.frontend import checked_ir
from verification.native import native_target
from verification.strata import MANIFEST, TARGETS, case, check_files

HERE = Path(__file__).parent
UNITS = ('floor', 'archive', 'dispatch', 'fleet', 'routing', 'telemetry')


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
            exercise(folder, target, objects, args.cross, native_target(), driver=HERE / 'caller.c')
    print(
        'PASS 384 archive limits, 384 robot records, 768 wave origins, wrong-target controls and atomic stream E07'
    )


if __name__ == '__main__':
    main()
