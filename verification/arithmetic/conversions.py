"""Prove the acceptance domain of emitted fit guards for six input and four output types."""

from itertools import product
import re
import subprocess

from check import compile_source
from objectinfo import require
from verification.frontend import checked_ir


def bits(n, w):
    return f'(_ bv{n % (1 << w)} {w})'


def guard(ir, source, dest, mutate):
    """Parse only the canonical AArch64 raw function emitted for this witness."""
    fp = source.startswith('f')
    w = int(source[1:])
    n = int(dest[1:])
    ty = source if not fp else 'float' if w == 32 else 'double'
    if ty.startswith(('i', 'u')):
        ty = f'i{w}'
    sort = '8 24' if w == 32 else '11 53'
    rows = [row.strip() for row in ir.splitlines()]
    require(rows[0].startswith(f'define i{n} @value({ty} %p0)') and rows[1] == 'entry:', 'wrong ABI')
    value = f'((_ to_fp {sort}) input)' if fp else 'input'
    comparisons = {
        'sge': 'bvsge',
        'sle': 'bvsle',
        'ule': 'bvule',
        'ogt': 'fp.gt',
        'oge': 'fp.geq',
        'olt': 'fp.lt',
    }
    opposite = {
        'sge': 'bvsgt',
        'sle': 'bvslt',
        'ule': 'bvult',
        'ogt': 'fp.geq',
        'oge': 'fp.gt',
        'olt': 'fp.leq',
    }
    known = {'true': 'true'}
    pos = 2
    checks = 0
    while not rows[pos].startswith('br '):
        line = rows[pos]
        pos += 1
        match = re.fullmatch(r'(%v\d+) = and i1 (%v\d+), (%v\d+)', line)
        if match:
            known[match[1]] = f'(and {known[match[2]]} {known[match[3]]})'
            continue
        if fp:
            m = re.fullmatch(
                rf'(%v\d+) = fcmp (ogt|oge|olt) {ty} %p0, bitcast \(i{w} (\d+) to {ty}\)', line
            )
            require(m, 'unexpected FP comparison')
            limit = f'((_ to_fp {sort}) {bits(int(m[3]), w)})'
        else:
            m = re.fullmatch(rf'(%v\d+) = icmp (sge|sle|ule) i{w} %p0, (-?\d+)', line)
            require(m, 'unexpected word comparison')
            limit = bits(int(m[3]), w)
        op = (opposite if mutate and not checks else comparisons)[m[2]]
        known[m[1]] = f'({op} {value} {limit})'
        checks += 1
    br = re.fullmatch(r'br i1 (true|%v\d+), label %b1, label %b2', rows[pos])
    require(br and rows[pos + 1 : pos + 4] == ['b2:', f'ret i{n} 0', 'b1:'], 'not a checked success edge')
    accept = known[br[1]]
    if mutate and not checks:
        accept = 'false'
    if fp or n != w:
        op = (
            ('fptosi' if dest[0] == 'i' else 'fptoui')
            if fp
            else ('trunc' if w > n else 'sext' if source[0] == 'i' else 'zext')
        )
        cast = re.fullmatch(rf'(%v\d+) = {op} {ty} %p0 to i{n}', rows[pos + 4])
        require(cast, 'wrong successful conversion')
        result = cast[1]
        pos += 1
    else:
        result = '%p0'
    require(rows[pos + 4 :] == [f'ret i{n} {result}', '}'], 'unexpected instructions')
    bound = 1 << (n - int(dest[0] == 'i'))
    low = -bound if dest[0] == 'i' else 0
    if fp:
        # Compare *after* mathematical truncation, independent of the open
        # input interval used by both lowerings. Endpoints are powers of two.
        def number(k):
            return f'((_ to_fp {sort}) RNE {bits(k, 66)})'

        rounded = f'(fp.roundToIntegral RTZ {value})'
        fits = f'(and (fp.leq {number(low)} {rounded}) (fp.lt {rounded} {number(bound)}))'
    else:
        op = 'sign_extend' if source[0] == 'i' else 'zero_extend'
        exact = f'((_ {op} {66 - w}) input)'
        fits = f'(and (bvsle {bits(low, 66)} {exact}) (bvslt {exact} {bits(bound, 66)}))'
    logic = 'QF_FPBV' if fp else 'QF_BV'
    check = '(check-sat-using (then simplify fpa2bv simplify solve-eqs qfbv))' if fp else '(check-sat)'
    return (
        f'(set-logic {logic})\n(set-option :timeout 5000)\n'
        f'(declare-const input (_ BitVec {w}))\n(assert (distinct {accept} {fits}))\n{check}\n'
    )


def main():
    types = ('i32', 'i64', 'u32', 'u64')
    for src, dst in product((*types, 'f32', 'f64'), types):
        profile = 'fp' if src.startswith('f') else ''
        text = f'proc value(x:{src})->{dst} uses[{profile}] {{let v:{dst}=fit(x) else return 0;return v;}}'
        raw = checked_ir(text, compile_source(text), True)
        for changed, expected in [(False, b'unsat'), (True, b'sat')]:
            data = guard(raw, src, dst, changed).encode()
            answer = subprocess.check_output(['z3', '-in', '-smt2'], input=data, timeout=10).split()
            require(answer == [expected], f'guard check {src} -> {dst} mutation={changed}: {answer!r}')
        print(f'PASS {src} -> {dst} checked domain UNSAT and perturbed edge SAT', flush=True)


if __name__ == '__main__':
    main()
