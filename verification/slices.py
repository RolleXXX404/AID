"""Test the pointer/length boundary and a 32-to-33 sample stencil on all targets."""

import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from abi_peer import compare
from aidllvm import TARGETS, emit_bundle
from objectinfo import require
from verification.blocks import checked
from verification.c11 import exercise
from verification.frontend import ROOT, RUST
from verification.composition import replay_cost
from check import compile_with_proofs
from verification.native import native_target


def source(width):
    data = (ROOT / 'examples/arithmetic/stencil.aid').read_text('ascii')
    pair = (ROOT / 'examples/systems/slices.aid').read_text('ascii')
    return data.replace('f32', f'f{width}') + '\n' + pair


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target', choices=TARGETS)
    parser.add_argument('--samples', type=int, help='measure only the selected proof exports')
    args = parser.parse_args()
    if args.samples is not None:
        require(not args.target and 1 <= args.samples <= 100, 'expected 1..100 samples without --target')
        text = source(32)
        _, proofs = compile_with_proofs(text)
        for proof in proofs:
            name = proof.procedure
            data = subprocess.check_output(
                [RUST, 'prove', '-', '--proc', name, '--format', 'smt2'], input=text.encode(), timeout=45
            )
            replay_cost(name, 'Python', proof.query.encode('ascii'), proof, args.samples)
            replay_cost(name, 'Rust', data, proof, args.samples)
        return
    with TemporaryDirectory() as work:
        folder = Path(work)
        for width in (32, 64):
            text = source(width)
            bare = re.sub(r'\bensures\s*\[.*?\](?=\s*\{)', '', text, flags=re.S)
            require(text.count('ensures') == 5 and 'ensures' not in bare, 'unexpected slice fixture')
            reference = None
            for target in [args.target] if args.target else TARGETS:
                for mode in ('expand', 'keep'):
                    module, ir, proofs = checked(text, target, mode)
                    plain, other, _ = checked(bare, target, mode)
                    require(ir == other and len(proofs) == 5, 'postconditions affect execution')
                    require(
                        'alloca' not in ir and 'memcpy' not in ir and 'memmove' not in ir,
                        'implicit temporary',
                    )
                    require(
                        ir.count('icmp ule i64') == 2 and ir.count('icmp ule i32') == 2,
                        'wrong slice checks',
                    )
                    compare(module, interface(plain))
                    if reference is None:
                        reference = interface(module)
                    compare(module, reference)
                    print(
                        target,
                        width,
                        mode,
                        [(p.procedure, p.conditions, len(p.query)) for p in proofs],
                        flush=True,
                    )
                    word = 'double' if width == 64 else 'float'
                    header = f'typedef {word} Real;\n' + interface(module, 'target-c')
                    (folder / 'numbers.h').write_text(header, encoding='ascii')
                    for level in range(4):
                        files = emit_bundle(ir, target, level)
                        require(files == emit_bundle(other, target, level), 'contract changed target code')
                        path = folder / 'checked.o'
                        path.write_bytes(files['obj'])
                        exercise(
                            folder,
                            target,
                            [path],
                            True,
                            native_target(),
                            driver=Path(__file__).with_suffix('.c'),
                            fp=True,
                        )
                        print(
                            'PASS',
                            target,
                            f'f{width}',
                            mode,
                            f'O{level}',
                            len(files['obj']),
                            sha256(files['obj']).hexdigest(),
                            flush=True,
                        )


if __name__ == '__main__':
    main()
