"""Independent proofs of range lowering and concrete integer tests on each target."""

import argparse
from hashlib import sha256
from math import ceil
from pathlib import Path
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from abi import interface
from aidllvm import TARGETS, emit_bundle
from check import compile_source
from objectinfo import require
from postcheck import group_claims
from proof_profile import Session
from syntax import AidError
from verification.c11 import exercise
from verification.frontend import ROOT, OUT, checked_ir
from verification.native import native_target
from verification.rust_frontend import Corpus

sys.path.insert(0, str(ROOT / 'tests'))
from test_intervals import controls, SPEC, RETRY, RECEIPT, READ, ORDER


def script(w, kind):
    ty = f'(_ BitVec {w})'
    a = f'(bv{kind}le lo x)'
    b = f'(bv{kind}le x hi)'
    inside = f'(and {a} {b})'
    delta = '(bvsub x lo)'
    distance = '(bvsub hi lo)'
    out = ['(set-logic QF_BV)', '(set-option :timeout 5000)']
    for name in ('x', 'lo', 'hi'):
        out.append(f'(declare-const {name} {ty})')
    out.append(f'(assert (bv{kind}le lo hi))')
    tests = [
        ('true', f'(distinct {inside} (bvule {delta} {distance}))'),
        ('true', f'(distinct (not {inside}) (bvugt {delta} {distance}))'),
        ('(= lo hi)', f'(distinct {inside} (= x lo))'),
        ('(= lo hi)', f'(distinct (not {inside}) (distinct x lo))'),
        (f'(= lo (_ bv0 {w}))', f'(distinct {inside} (bvule x hi))'),
        ('(= x hi)', f'(distinct {inside} (bvult {delta} {distance}))'),
        ('(= x lo)', f'(distinct (not {inside}) (bvuge {delta} {distance}))'),
    ]
    for pre, difference in tests:
        out.extend(('(push 1)', f'(assert {pre})', f'(assert {difference})', '(check-sat)', '(pop 1)'))
    return ('\n'.join(out) + '\n').encode()


def prove(samples):
    for w in (32, 64):
        for kind in ('u', 's'):
            data = script(w, kind)
            times = []
            for _ in range(samples):
                at = perf_counter_ns()
                result = subprocess.run(['z3', '-smt2', '-in'], input=data, capture_output=True, timeout=44)
                times.append((perf_counter_ns() - at) / 1e6)
                require(
                    not result.stderr
                    and result.returncode == 0
                    and result.stdout.split() == [b'unsat'] * 5 + [b'sat'] * 2,
                    f'inconclusive or wrong answers {kind}{w}: {result.stdout[:144]}',
                )
            print(
                'PASS',
                kind,
                w,
                len(data),
                'bytes, QF_BV 5 UNSAT 2 SAT controls',
                samples,
                'samples',
                f'median {median(times):.3f} ms p95 {sorted(times)[ceil(samples * 0.95) - 1]:.3f} ms',
                [round(t, 3) for t in times],
                flush=True,
            )


def parity():
    for group in (1, 8):
        corpus = Corpus()
        with group_claims(group):
            for i, (text, status) in enumerate(controls()):
                try:
                    corpus.record(text)
                except AidError as ex:
                    require(ex.code == status, f'unexpected refusal {i}: {ex}')
                else:
                    require(status == 'OK', f'accepted {i}')
        print('group', group, 'Python', dict(corpus.codes), flush=True)
        for profile in ('debug', 'release'):
            corpus.compare(OUT / profile / 'examples/check_corpus', group_size=group, batch_size=128)


def bounds(w, signed):
    lo = -(1 << (w - 1)) if signed else 0
    hi = (1 << (w - int(signed))) - 1
    # Distinct signed/unsigned extrema, singleton, middle and sign crossing.
    return [
        (lo, hi),
        (lo, lo),
        (hi, hi),
        (lo, lo + 7),
        (hi - 7, hi),
        (0, 3),
        (1, 4),
        (-2, 2) if signed else (hi // 2, hi // 2 + 2),
        (-1, 0) if signed else (127, 255),
    ]


def c_integer(value, signed):
    if value == -(1 << 63):
        return 'INT64_MIN'
    return str(value) + ('' if signed else 'ULL')


def code():
    text = [SPEC]
    calls = []
    patterns = []
    index = 0
    expected = 0
    for w in (32, 64):
        for signed in (False, True):
            ty = ('i' if signed else 'u') + str(w)
            operand = ty
            for low, high in bounds(w, signed):
                label = f'case_{index}'
                index += 1
                for neg in (False, True):
                    symbol = label + ('_out' if neg else '_in')
                    op = '!in' if neg else 'in'
                    text.append(f"""proc {symbol}(x:{ty})->u32 uses[]{{
                        guard x {op} {low}..={high} else return 0;
                        return 1;
                    }}""")
                    patterns.append((symbol, w, low, high, neg))
                calls.append(
                    f'if (!test_{ty}({operand}, {c_integer(low, signed)}, {c_integer(high, signed)}, '
                    f'{label}_in({operand}), {label}_out({operand}))) return __LINE__;'
                )
                expected += 2
    return '\n'.join(text), '\n'.join(calls), patterns, expected


def emitted(ir, patterns):
    for symbol, w, low, high, neg in patterns:
        body = ir.split('@' + symbol + '(', 1)[1].split('entry:\n', 1)[1].split('\n  br i1', 1)[0].strip()
        if low == high:
            code = 'ne' if neg else 'eq'
            expected = f'%v1 = icmp {code} i{w} %p0, {low}'
        else:
            code = 'ugt' if neg else 'ule'
            prefix = f'%v1 = sub i{w} %p0, {low}\n  ' if low else ''
            expected = (
                prefix + f'%v{2 if low else 1} = icmp {code} i{w} {"%v1" if low else "%p0"}, {high - low}'
            )
        require(body == expected, f'unexpected lowering {symbol}: {body[:152]}')


def machine():
    text, calls, patterns, per_sample = code()
    with TemporaryDirectory() as work:
        folder = Path(work)
        (folder / 'calls.h').write_text(calls + '\n', encoding='ascii')
        for target in TARGETS:
            module = compile_source(text, target)
            ir = checked_ir(text, module, True)
            emitted(ir, patterns)
            (folder / 'ranges.h').write_text(interface(module, 'target-c'), encoding='ascii')
            for level in range(4):
                files = emit_bundle(ir, target, level, no_builtins=True)
                obj = folder / 'checked.o'
                obj.write_bytes(files['obj'])
                exercise(
                    folder, target, [obj], True, native_target(), driver=Path(__file__).with_suffix('.c')
                )
                print(
                    'PASS',
                    target,
                    level,
                    len(patterns),
                    'reviewed comparisons',
                    per_sample * 4 * 65536,
                    'calls plus record and signed updates',
                    len(files['obj']),
                    sha256(files['obj']).hexdigest(),
                    flush=True,
                )
        for label, unit, atomic, volatile in [
            ('atomic', READ, 1, 0),
            ('order', ORDER, 2, 0),
            ('receipt', RECEIPT, 0, 1),
            ('retry', RETRY, 4, 0),
        ]:
            for target in ('aarch64', 'riscv64', 'x86_64'):
                m = compile_source(unit, target)
                ir = checked_ir(unit, m, True)
                require(
                    ir.count('load atomic ') == atomic and ir.count('load volatile ') == volatile,
                    'duplicated observation',
                )
                for level in range(4):
                    files = emit_bundle(ir, target, level, no_builtins=True)
                    require(
                        files['ir'].count(b'load atomic ') == atomic
                        and files['ir'].count(b'load volatile ') == volatile,
                        f'changed observable access count in {target} {label} O{level}',
                    )
                    if target == 'aarch64' and atomic:
                        require(files['asm'].count(b'ldar\t') == atomic, 'different LDAR count')
            print(
                'PASS',
                label,
                atomic,
                'acquire sites and',
                volatile,
                'volatile reads, three targets O0-O3',
                flush=True,
            )


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mode', choices=('parity', 'proof', 'machine', 'all'), default='all')
    parser.add_argument('--samples', type=int, default=3)
    args = parser.parse_args()
    require(args.samples > 0, 'expected a positive sample count')
    if args.mode in ('all', 'proof'):
        prove(args.samples)
    with Session():
        if args.mode in ('all', 'parity'):
            parity()
        if args.mode in ('all', 'machine'):
            machine()
