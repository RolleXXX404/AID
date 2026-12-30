"""Exhaustive address controls for a 32-word band and full-size machine tests."""

import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import emit_bundle, SIMD_FEATURES, TARGETS
from bundle import generate
from check import compile_source, compile_with_proofs
from objectinfo import require
from postcheck import group_claims
from proof_profile import Session
from syntax import AidError
from verification.c11 import exercise
from verification.composition import replay_cost
from verification.frontend import ROOT, OUT, RUST, checked_ir
from verification.native import native_target
from verification.rust_frontend import Corpus


def boundaries():
    # The independent oracle below uses only interval membership. There is
    # a real counterexample on a zero array for each interior address.
    corpus = Corpus()
    for base in range(25):
        for j in range(32):
            src = f"""proc test(a: edit buffer<u32,32>, offset: u32) -> u32
                uses [read(a),write(a)]
                ensures [a[{j}] == old(a[{j}])] {{
                guard offset == {base} else return 1;
                for i in 0..8 invariant [i <= 8] {{
                    let at = offset + i;
                    a[at] = 9;
                }}
                return 0;
            }}"""
            fail = base <= j < base + 8
            try:
                corpus.record(src)
            except AidError as ex:
                require(fail and ex.code == 'E72', f'bad refusal {base} {j} {ex}')
                ce = ex.counterexample
                require(ce['cause'] == 'false' and int(ce['inputs']['offset']) == base, 'wrong base')
            else:
                require(not fail, f'missed overwritten address {base} {j}')
    require(corpus.codes == {'OK': 600, 'E72': 200}, 'incomplete cases')
    for mode in ('debug', 'release'):
        corpus.compare(OUT / mode / 'examples/check_corpus')
    print('PASS 25 possible bases × 32 positions, 200 changed and 600 preserved', flush=True)


def machine():
    src = (ROOT / 'examples/systems/shifted_prefix.aid').read_text('ascii')
    lean = src[: src.index('ensures')] + '{\n    ' + src[src.index('guard base') :]
    lean = lean[: lean.index('invariant')] + 'invariant [i <= count' + lean[lean.index('] {') :]
    with TemporaryDirectory() as work, Session(), group_claims(8):
        folder = Path(work)
        path = folder / 'checked.o'
        for target in TARGETS:
            m = compile_source(src, target, loops='keep')
            ref = compile_source(lean, target, loops='keep')
            (folder / 'numbers.h').write_text(interface(m, 'target-c'), encoding='ascii')
            for profile in [None, *(p for p, (arch, _) in SIMD_FEATURES.items() if arch == target)]:
                raw = checked_ir(src, m, True, simd=profile, loops='keep')
                control = checked_ir(lean, ref, True, simd=profile, loops='keep')
                require(raw == control and 'ordinal' not in raw and 'alloca' not in raw, 'changed raw IR')
                for level in (2, 3) if profile else range(4):
                    files, report = generate(
                        m,
                        src.encode(),
                        level,
                        target != 'wasm32',
                        simd=profile,
                        require_loop=('bias_span',),
                        no_builtins=True,
                        require_simd=('bias_span',) if profile else (),
                    )
                    other = emit_bundle(control, target, level, simd=profile, no_builtins=True)
                    require(
                        all(
                            files[key] == other[k]
                            for key, k in [('target.ll', 'ir'), ('module.s', 'asm'), ('module.o', 'obj')]
                        ),
                        'emission changed',
                    )
                    path.write_bytes(other['obj'])
                    exercise(
                        folder,
                        target,
                        [path],
                        True,
                        native_target(),
                        driver=Path(__file__).with_suffix('.c'),
                        simd=profile,
                    )
                    status = report['simd']['functions']['bias_span']['status'] if profile else 'default'
                    print(
                        'PASS pair',
                        target,
                        profile,
                        level,
                        status,
                        len(other['obj']),
                        sha256(other['obj']).hexdigest(),
                        flush=True,
                    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--boundaries', action='store_true')
    parser.add_argument('--samples', type=int)
    args = parser.parse_args()
    if args.boundaries:
        boundaries()
    if args.samples is not None:
        require(args.samples > 0, 'positive sample count required')
        src = (ROOT / 'examples/systems/shifted_prefix.aid').read_bytes()
        _, (proof,) = compile_with_proofs(src.decode('ascii'))
        rust = subprocess.check_output(
            [RUST, 'prove', '-', '--proc', 'bias_span', '--format', 'smt2'], input=src, timeout=60
        )
        for who, data in [('Python', proof.query.encode()), ('Rust', rust)]:
            replay_cost('bias_span', who, data, proof, args.samples)
    elif not args.boundaries:
        machine()


if __name__ == '__main__':
    main()
