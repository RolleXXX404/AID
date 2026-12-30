"""Verify every bin of the forward entry on C11, Wasm32 and emulated targets."""

import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from abi_peer import compare
from aidllvm import emit_bundle, SIMD_FEATURES, TARGETS
from bundle import generate
from check import compile_source
from objectinfo import require
from postcheck import group_claims
from proof_profile import Session
from verification.arithmetic.packed import FAST, FUSED
from verification.c11 import exercise
from verification.frontend import RUST
from verification.native import native_target
from verification.tomography import source


def lean(text):
    """Keep scalar loop bounds and the return bound needed for the error code."""

    def minimum(m):
        kind, body = m.groups()
        if kind == 'invariant':
            return 'invariant [' + body.split(',', 1)[0].strip() + ']'
        if body.strip().startswith('result <= RAY_COUNT,'):
            return 'ensures [result <= RAY_COUNT]'
        return ''

    s, n = re.subn(r'\b(ensures|invariant)\s*\[(.*?)\](?=\s*\{(?![^\n]*\}))', minimum, text, flags=re.S)
    require(
        n == 12
        and not re.search(r'\ball \w+ in ', s)
        and s.count('invariant [') == 7
        and s.count('ensures [') == 1,
        'lost a loop or minimal bound while removing claims',
    )
    return s


def checked(text, module, profile):
    raw = module.llvm_ir(simd=profile is not None, loops='keep')
    flags = ['--simd=' + profile] if profile else []
    rust = subprocess.check_output(
        [RUST, 'raw', '-', '--target', module.target, '--loops=keep', '--group-claims=8', *flags],
        input=text.encode(),
        timeout=150,
    )
    require(raw.encode() == rust, 'Rust and Python IR differ')
    return raw


def check(text, width, target, folder):
    reference = lean(text)
    m = compile_source(text, target, loops='keep')
    ref = compile_source(reference, target, loops='keep')
    header = interface(m, 'target-c')
    header += (
        '\ntypedef float Real;\ntypedef uint32_t Word;\n'
        if width == 32
        else '\ntypedef double Real;\ntypedef uint64_t Word;\n'
    )
    (folder / 'numbers.h').write_text(header, encoding='ascii')
    path = folder / 'checked.o'
    profiles = [None, *(p for p, (arch, _) in SIMD_FEATURES.items() if arch == target)]
    for profile in profiles:
        raw = checked(text, m, profile)
        control = checked(reference, ref, profile)
        require(raw == control, 'contracts changed the raw IR')
        for level in (2, 3) if profile else range(4):
            print('checking', width, target, profile, level, flush=True)
            packed = bool(profile and profile != 'rvv' and level == 3)
            files, report = generate(
                m,
                text.encode(),
                level,
                target != 'wasm32',
                simd=profile,
                no_builtins=True,
                require_simd=('forward',) if packed else (),
            )
            edges = report['loops']['backedges']
            require(
                sum(edges['raw'].values()) == 7 and sum(edges['target'].values()) > 0, 'missing traversal'
            )
            other = emit_bundle(control, target, level, simd=profile, no_builtins=True)
            require(
                files['raw.ll'] == raw.encode()
                and all(
                    files[key] == other[k]
                    for key, k in [('target.ll', 'ir'), ('module.s', 'asm'), ('module.o', 'obj')]
                ),
                'proof changed emitted bytes',
            )
            compare(m, files['abi.json'], simd=profile)
            require(not FAST.search(other['ir']) and not FUSED.search(other['asm']), 'contracted rounding')
            require(
                not any(
                    k in other['ir']
                    for k in (
                        b'alloca',
                        b'@malloc',
                        b'@llvm.memcpy',
                        b'@llvm.memmove',
                        b'@llvm.memset',
                        b'ordinal',
                        b'rounded',
                    )
                ),
                'unexpected memory operation',
            )
            if packed:
                row = report['simd']['functions']['forward']
                ops = set(row['packed_fp']) & set(row['ir_fp'])
                require({'fadd', 'fmul'} <= {k.split()[0] for k in ops}, 'missing FP lanes')
            path.write_bytes(other['obj'])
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
            print(
                'PASS pair',
                width,
                target,
                profile,
                level,
                len(other['obj']),
                sha256(other['obj']).hexdigest(),
                edges['target'],
                flush=True,
            )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target', choices=TARGETS)
    args = parser.parse_args()
    with TemporaryDirectory() as work, Session(), group_claims(8):
        for width in (32, 64):
            text = source(width)
            for target in [args.target] if args.target else TARGETS:
                check(text, width, target, Path(work))


if __name__ == '__main__':
    main()
