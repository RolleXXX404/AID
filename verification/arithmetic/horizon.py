"""Replay both independent FP proofs and check a locally supplied Horizon fixture.

Only read AID source files with the recorded digests. No external build script
or binary is part of this test.
"""

import argparse
from hashlib import sha256
import json
from math import ceil
from pathlib import Path
from statistics import median
import subprocess
from time import perf_counter_ns

from aidllvm import TARGETS, emit_bundle
from check import compile_source, compile_with_proofs
from objectinfo import require
from postcheck import group_claims
from syntax import AidError
from verification.frontend import RUST, checked_ir

INPUTS = {
    'choice': 'c18cfe63ee78a3876c4848caf7b6c1f2870771de12b11ddb885390fdadcec4d4',
    'delayed': '9863c46e62ff4204f43b6d1aa0df70da50d1f35ab91c475acef3a231f7ca59eb',
    'guarded': '51c6f0c98252f8121b1695ae7323819d028b2b9c58fe74260a7e4a3e0e803800',
    'split': 'b2d42c021e5f7deaabc0554025a39cc7ce3799ef607032fc087e129393a32224',
    'rays': 'bf4593bdf39c1548a5b7d0c0fbb67701a59e64809970e529e5e105ce8d50e6fe',
    'bracket': '6c0dc94adb37a254e757d235762de54967f1654fe829879416457d93a7639271',
}


def source(root, key):
    directory = 'src' if key in ('rays', 'bracket') else 'experiments'
    raw = (root / directory / (key + '.aid')).read_bytes()
    require(sha256(raw).hexdigest() == INPUTS[key], f'unexpected Horizon source {key}')
    return raw.decode('utf-8')


def standalone(data, expected):
    response = subprocess.run(
        ['z3', '-in', '-smt2'], input=data, capture_output=True, timeout=10 * len(expected) + 5, check=True
    )
    require(
        response.stdout.split() == expected and not response.stderr,
        f'unexpected SMT response {response.stdout[:150]!r}',
    )


def quotient_law(w):
    # Compare IEEE equality of two results from the very same division with
    # classification of the operands. Cover all input words, including sNaNs.
    layout, nan = ('8 24', 0x7FC00000) if w == 32 else ('11 53', 0x7FF8000000000000)
    common = f"""(set-logic QF_FPBV)
(set-option :timeout 5000)
(declare-const a (_ BitVec {w}))
(declare-const b (_ BitVec {w}))
(define-fun x () (_ FloatingPoint {layout}) ((_ to_fp {layout}) a))
(define-fun y () (_ FloatingPoint {layout}) ((_ to_fp {layout}) b))
(define-fun val () (_ FloatingPoint {layout}) (fp.div RNE x y))
(define-fun packed () (_ BitVec {w}) (ite (fp.isNaN val) (_ bv{nan} {w}) (fp.to_ieee_bv val)))
(define-fun q () (_ FloatingPoint {layout}) ((_ to_fp {layout}) packed))
(define-fun same () Bool (fp.eq q q))
"""
    invalid = [
        '(fp.isNaN x)',
        '(fp.isNaN y)',
        '(and (fp.isZero x) (fp.isZero y))',
        '(and (fp.isInfinite x) (fp.isInfinite y))',
    ]
    inf = 0x7F800000 if w == 32 else 0x7FF0000000000000
    witnesses = [(nan, 0), (0, nan), (0, 1 << (w - 1)), (inf, inf)]
    for omit in range(-1, len(invalid)):
        check = ' '.join(part for i, part in enumerate(invalid) if i != omit)
        assertion = f'(assert (distinct same (not (or {check}))))\n'
        # The positive run ranges over all input words. Pin a concrete witness
        # only for each deliberately broken rule.
        if omit >= 0:
            x, y = witnesses[omit]
            assertion += f'(assert (= a (_ bv{x} {w})))\n(assert (= b (_ bv{y} {w})))\n'
        command = '(check-sat-using (then simplify solve-eqs fpa2bv simplify bit-blast sat))\n'
        standalone((common + assertion + command).encode('ascii'), [b'unsat' if omit < 0 else b'sat'])
    print(f'PASS f{w} all quotient operands UNSAT and 4 omitted exceptional cases SAT', flush=True)


def timed(data, repeats, count):
    require(
        data.count(b'(check-sat') == count and b'(set-option :timeout 5000)' in data, 'wrong request budget'
    )
    times = []
    for _ in range(repeats):
        start = perf_counter_ns()
        standalone(data, [b'unsat'] * count)
        times.append((perf_counter_ns() - start) / 1e6)
    return (
        f'{len(data)} bytes {count} queries median {median(times):.3f} ms '
        f'p95 {sorted(times)[ceil(0.95 * repeats) - 1]:.3f} ms samples '
        + ','.join(f'{v:.3f}' for v in times)
    )


def reject(text, group):
    with group_claims(group):
        try:
            compile_source(text)
        except AidError as ex:
            require(
                ex.code == 'E72' and ex.counterexample['cause'] == 'false',
                f'unexpected Python outcome {ex}',
            )
        else:
            raise ValueError('missed early write')
    result = subprocess.run(
        [RUST, 'check', '-', '--diagnostic-format=json', f'--group-claims={group}'],
        capture_output=True,
        input=text.encode(),
        timeout=60,
    )
    require(result.returncode and not result.stdout, 'missed early write in Rust')
    d = json.loads(result.stderr)
    require(d['code'] == 'E72' and d['counterexample']['cause'] == 'false', 'wrong Rust rejection')


def verify(root, name, rounds, cross):
    text = source(root, name)
    claims = 12 if name == 'split' else 5
    needle = 'return Launch.BadStep;'
    changed = text.replace(needle, '{ray.u=1.0; ' + needle + '}', 1)
    require(changed != text, 'missing write control')
    for group in (1, 8):
        with group_claims(group):
            _, (proof,) = compile_with_proofs(text)
        require(proof.conditions == claims, 'different clause count')
        rust = subprocess.check_output(
            [RUST, 'prove', '-', '--proc', 'launch', '--format', 'smt2', f'--group-claims={group}'],
            input=text.encode(),
            timeout=90,
        )
        for label, data in [('Python', proof.query.encode('ascii')), ('Rust', rust)]:
            timing = timed(data, rounds, ceil(claims / group))
            print(name, group, label, timing, flush=True)
        reject(changed, group)
        print(f'PASS {name} group {group} early write E72 in both compilers', flush=True)
    if cross:
        prefix, body = text.split('ensures', 1)
        bare = prefix + '{' + body.split('] {', 1)[1]
        for target in TARGETS:
            ir = checked_ir(text, compile_source(text, target), True)
            plain = checked_ir(bare, compile_source(bare, target), True)
            require(ir == plain, 'different raw IR after erasing claims')
            for level in range(4):
                require(
                    emit_bundle(ir, target, level) == emit_bundle(plain, target, level),
                    'different artifacts',
                )
            print(f'PASS {name} {target} O0-O3 equal IR, assembly and object without ensures', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        'horizon', type=Path, nargs='?', help='directory containing the local Horizon project'
    )
    parser.add_argument('--samples', type=int, default=5)
    parser.add_argument('--cross', action='store_true')
    args = parser.parse_args()
    require(1 <= args.samples <= 100, 'expected 1..100 fresh Z3 processes per configuration')
    require(args.horizon or not args.cross, '--cross needs the external fixture')
    for w in (32, 64):
        quotient_law(w)
    if args.horizon:
        for name in ('guarded', 'split', 'delayed'):
            verify(args.horizon, name, args.samples, args.cross)


if __name__ == '__main__':
    main()
