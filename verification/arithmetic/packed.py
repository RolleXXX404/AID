"""Execute strict scalar and packed IEEE loops and compare proof-free artifacts."""

import argparse
from hashlib import sha256
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from abi import interface
from abi_peer import compare
from aidllvm import emit_bundle, SIMD_FEATURES, TARGETS
from bundle import generate
from check import compile_source
from objectinfo import require
from postcheck import group_claims
from proof_profile import Session
from verification.arithmetic.step_points import NAME, erase, source
from verification.c11 import exercise
from verification.frontend import checked_ir
from verification.native import native_target


FAST = re.compile(rb'\b(?:fast|reassoc|nnan|ninf|nsz|arcp|contract|afn)\b|@llvm\.(?:fma|fmuladd)')
FUSED = re.compile(rb'\b(?:v?f(?:n?m(?:add|sub)|mla|mls)\w*|f(?:32x4|64x2)\.relaxed_\w+)\b')


def build(text, module, raw, control, level, profile, scalar):
    target = module.target
    packed = profile not in (None, 'rvv') and level >= 2 and not scalar
    kept = (NAME,) if scalar else ()
    options = dict(simd=profile, no_builtins=True, keep_scalar=kept)
    files, report = generate(
        module,
        text.encode(),
        level,
        target != 'wasm32',
        **options,
        require_loop=(NAME,),
        require_simd=(NAME,) if packed else (),
    )
    compare(module, files['abi.json'], simd=profile)
    require(files['raw.ll'] == raw.encode(), 'bundle changed the raw IR')
    mirror = emit_bundle(control, target, level, **options)
    for name, key in [('module.s', 'asm'), ('module.o', 'obj'), ('target.ll', 'ir')]:
        require(files[name] == mirror[key], f'proof changed {name}')
    ir = mirror['ir']
    require(not FAST.search(ir) and not FUSED.search(mirror['asm']), 'rounding contraction or fast math')
    require(
        all(x not in ir for x in (b'alloca', b'memcpy', b'memmove', b'malloc', b'ordinal')),
        'runtime ghost or allocation',
    )
    if not profile:
        return mirror['obj'], {}
    row = report['simd']['functions'][NAME]
    if packed:
        lanes = (256 if profile == 'avx2' else 128) // (32 if b'fmul float ' in files['raw.ll'] else 64)
        ty = 'float' if b'fmul float ' in files['raw.ll'] else 'double'
        expected = {f'{op} <{lanes} x {ty}>' for op in ('fmul', 'fadd')}
        require(
            expected <= set(row['ir_fp']) and expected <= set(row['packed_fp']),
            'incomplete packed computation',
        )
    if scalar or profile == 'rvv':
        require(row['status'] == 'scalar' and not row['ir_packed_types'], 'unexpected vector instructions')
    return mirror['obj'], row.get('packed_fp', {})


def check(folder, w, target):
    text = source(w)
    plain = erase(text)
    module = compile_source(text, target, loops='keep')
    lean = compile_source(plain, target, loops='keep')
    types = (
        'typedef float Real;\ntypedef uint32_t Word;\n'
        if w == 32
        else 'typedef double Real;\ntypedef uint64_t Word;\n'
    )
    (folder / 'numbers.h').write_text(interface(module, 'target-c') + '\n' + types, encoding='ascii')
    path = folder / 'checked.o'
    total = 0
    for profile in [None, *(p for p, (arch, _) in SIMD_FEATURES.items() if arch == target)]:
        raw = checked_ir(text, module, True, simd=profile, loops='keep')
        control = checked_ir(plain, lean, True, simd=profile, loops='keep')
        require(
            raw == control and 'ordinal' not in raw and 'rounded' not in raw, 'front-end erasure mismatch'
        )
        levels = [(n, False) for n in range(4)]
        if profile:
            levels.append((3, True))
        for level, scalar in levels:
            label = f'{target} {profile or "default"} f{w} O{level}' + (' keep-scalar' if scalar else '')
            print('checking', label, flush=True)
            data, ops = build(text, module, raw, control, level, profile, scalar)
            path.write_bytes(data)
            exercise(
                folder,
                target,
                [path],
                True,
                native_target(),
                driver=Path(__file__).with_suffix('.c'),
                fp=True,
                simd=profile,
            )
            print('PASS pair', label, len(data), 'bytes', sha256(data).hexdigest(), ops, flush=True)
            total += 1
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target', choices=TARGETS)
    args = parser.parse_args()
    with TemporaryDirectory(prefix='aid-strict-') as tmp, Session(), group_claims(8):
        pairs = sum(
            check(Path(tmp), w, target)
            for w in (32, 64)
            for target in ([args.target] if args.target else TARGETS)
        )
    print('PASS', pairs, 'pairs, 1755 calls per image and execution profile', flush=True)


if __name__ == '__main__':
    main()
