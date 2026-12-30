"""Compare a signed 24-bit stencil with the pinned offset-binary Echo fixture."""

import argparse
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

from abi import interface
from aidllvm import TARGETS, SIMD_DEFAULTS
from bundle import generate
from check import compile_with_proofs
from objectinfo import require
from postcheck import group_claims
from verification.arithmetic.echo import REVISION, sources
from verification.c11 import exercise
from verification.frontend import ROOT, RUST
from verification.native import native_target

HERE = Path(__file__).resolve().parent


def build(folder, target, name, source, symbol):
    simd = SIMD_DEFAULTS[target]
    start = perf_counter()
    with group_claims(8):
        module, proofs = compile_with_proofs(source, target, loops='auto')
    seconds = perf_counter() - start
    checks = sum(p.conditions for p in proofs)
    calls = sum(p.call_checks for p in proofs)
    queries = sum(p.query.count('(check-sat') for p in proofs)
    size = sum(len(p.query.encode('ascii')) for p in proofs)
    print(
        f'{target} {name} {checks} claims, {calls} calls, {queries} Python queries, {size} bytes, '
        f'{seconds:.3f}s including analysis',
        flush=True,
    )
    # This file has many queries. Both front ends retain the normal 5 s per query.
    with group_claims(8):
        files, report = generate(module, source.encode('ascii'), 3, False, simd=simd)
    reference = files['raw.ll']
    ir = subprocess.check_output(
        [RUST, 'raw', '-', '--target', target, '--loops=auto', '--simd=' + simd, '--group-claims=8'],
        input=source.encode('ascii'),
        timeout=300,
    )
    require(ir == reference, 'different Python and Rust IR')
    obj = files['module.o']
    status = report['simd']['functions'][symbol]['status']
    print(
        f'PASS {target} {name} {symbol} {status} O3 {len(obj)} bytes {sha256(obj).hexdigest()}', flush=True
    )
    (folder / f'{name}.h').write_text(interface(module, 'target-c'), encoding='ascii')
    binary = folder / f'{name}.o'
    binary.write_bytes(obj)
    return binary


def verify(folder, target, original, signed):
    folder.mkdir()
    reference = build(folder, target, 'wave', original, 'advance')
    candidate = build(folder, target, 'centered', signed, 'propagate')
    exercise(folder, target, [reference, candidate], True, native_target(), driver=HERE / 'centered.c')


def rounding_laws():
    source = (HERE / 'centered.smt2').read_bytes()
    answers = subprocess.check_output(['z3', '-in', '-smt2'], input=source, timeout=45).split()
    require(
        answers == [b'unsat', b'sat', b'unsat', b'sat', b'unsat', b'unsat', b'sat'],
        'incorrect rounding law or inconclusive solver',
    )
    print(
        f'PASS signed arithmetic laws {len(source)} bytes, 4 UNSAT and 3 negative controls SAT', flush=True
    )


def generic(signed):
    start = signed.index('let q = total >> 2;')
    stop = signed.index('previous[k] = when', start)
    return (
        signed[:start]
        + """let rounded = fixed::shift_even_i32(total, 2);
        let delta = fixed::sub_sat_i32(rounded, (previous[k] << 8) >> 8);
        """
        + signed[stop:]
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('echo', type=Path)
    parser.add_argument('--target', choices=TARGETS)
    parser.add_argument('--export', type=Path)
    parser.add_argument(
        '--compare', action='store_true', help='also try general shift and saturating subtraction'
    )
    args = parser.parse_args()
    rounding_laws()
    original, _, _ = sources(args.echo)
    print('Local Echo', REVISION, flush=True)
    signed = (
        (ROOT / 'library/fixed.aid').read_text('ascii') + '\n' + (HERE / 'centered.aid').read_text('ascii')
    )
    with TemporaryDirectory() as work:
        root = Path(work)
        if args.export:
            root = args.export.resolve()
            root.mkdir()
        for target in [args.target] if args.target else TARGETS:
            folder = root / target
            verify(folder, target, original, signed)
            if args.compare:
                second = folder / 'generic'
                second.mkdir()
                for name in ('wave.o', 'wave.h'):
                    shutil.copyfile(folder / name, second / name)
                other = build(second, target, 'centered', generic(signed), 'propagate')
                exercise(
                    second,
                    target,
                    [second / 'wave.o', other],
                    True,
                    native_target(),
                    driver=HERE / 'centered.c',
                )


if __name__ == '__main__':
    main()
