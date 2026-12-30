"""Translation check for the four 32-bit products of a checked Wasm i64 multiply.

Read the raw body and abstract each distinct exact partial product to a
separate variable. Their mathematical ranges are sufficient. In particular
this proof cannot rely on correlations in the test inputs.
"""

from hashlib import sha256
import re
import subprocess

from check import compile_source
from objectinfo import require
from verification.frontend import ROOT, checked_ir


def word(n, w=64):
    return f'(_ bv{n % (1 << w)} {w})'


def obligation(body, signed):
    shift = 'ashr' if signed else 'lshr'
    base = 1 << 32
    # Ensure LLVM decomposed the actual parameters with the intended sign.
    expected = [
        f'%v1 = and i64 %p0, {base - 1}',
        f'%v2 = {shift} i64 %p0, 32',
        f'%v3 = and i64 %p1, {base - 1}',
        f'%v4 = {shift} i64 %p1, 32',
    ]
    rows = [line.strip() for line in body.splitlines() if line.strip()]
    require(rows[:5] == ['entry:', *expected], 'different limb decomposition')
    unsigned = (0, base - 1)
    upper = (-base // 2, base // 2 - 1) if signed else unsigned
    intervals = {'%v1': unsigned, '%v2': upper, '%v3': unsigned, '%v4': upper}
    partial = {('%v1', '%v3'): 'll', ('%v1', '%v4'): 'lh', ('%v2', '%v3'): 'hl', ('%v2', '%v4'): 'hh'}
    script = ['(set-logic QF_BV)', '(set-option :timeout 5000)']
    symbols = {}
    extensions = {}
    operators = {
        'and': 'bvand',
        'or': 'bvor',
        'add': 'bvadd',
        'ashr': 'bvashr',
        'lshr': 'bvlshr',
        'shl': 'bvshl',
        'icmp ne': 'distinct',
    }
    branch = ' '.join(rows[-6:-1])
    br = re.fullmatch(r'br i1 (%v\d+), label %b1, label %b2 b1: ret i64 0 b2: (.*)', branch)
    ret = re.fullmatch(r'ret i64 (%v\d+)', rows[-1])
    require(br and ret, 'wrong checked multiply control flow')
    for line in [*rows[5:-6], br[2]]:
        match = re.fullmatch(r'(%v\d+) = ([a-z ]+) i64 (%v\d+), (%v\d+|\d+)', line)
        require(match, f'unsupported multiplication instruction {line}')
        name, op, x, y = match.groups()
        require(name not in symbols and name not in intervals, 'duplicate SSA assignment')
        if op == 'mul':
            require((x, y) in partial, 'unrecognized product')
            tag = partial.pop((x, y))
            limits = [a * b for a in intervals[x] for b in intervals[y]]
            negative = min(limits) < 0
            low, high = (-(1 << 63), (1 << 63) - 1) if negative else (0, (1 << 64) - 1)
            require(low <= min(limits) <= max(limits) <= high, 'partial product may overflow')
            order = 'bvsle' if negative else 'bvule'
            script += [
                f'(declare-const {tag} (_ BitVec 64))',
                f'(assert ({order} {word(min(limits))} {tag}))',
                f'(assert ({order} {tag} {word(max(limits))}))',
            ]
            extensions[tag] = f'((_ {"sign" if negative else "zero"}_extend 64) {tag})'
            symbols[name] = tag
        else:
            require(op in operators and x in symbols, 'unknown product operand')
            if op in ('ashr', 'lshr', 'shl'):
                require(y.isdigit() and int(y) < 64, 'unsafe shift')
            rhs = word(int(y)) if y.isdigit() else symbols[y]
            term = f'({operators[op]} {symbols[x]} {rhs})'
            sort = 'Bool' if op == 'icmp ne' else '(_ BitVec 64)'
            symbols[name] = name[1:]
            script.append(f'(define-fun {name[1:]} () {sort} {term})')
    require(not partial, 'missing limb product')
    cross = f'(bvadd {extensions["lh"]} {extensions["hl"]})'
    wide = f'(bvadd {extensions["ll"]} (bvadd (bvshl {cross} {word(32, 128)}) (bvshl {extensions["hh"]} {word(64, 128)})))'
    sign = 'sign' if signed else 'zero'
    script.extend(
        [
            f'(define-fun product () (_ BitVec 128) {wide})',
            '(define-fun low () (_ BitVec 64) ((_ extract 63 0) product))',
            f'(define-fun fits () Bool (= product ((_ {sign}_extend 64) low)))',
            f'(assert (or (distinct {symbols[ret[1]]} low) (= {symbols[br[1]]} fits)))',
            '(check-sat)',
        ]
    )
    return '\n'.join(script) + '\n'


def main():
    source = (ROOT / 'examples/arithmetic/signed.aid').read_text('ascii')
    ir = checked_ir(source, compile_source(source, 'wasm32'), True)
    for name in ('product64', 'unsigned_product64'):
        signed = name == 'product64'
        body = ir.split(f'@{name}(i64 %p0, i64 %p1) {{', 1)[1].split('}', 1)[0]
        mutation = (
            body.replace('ashr i64 %v8, 32', 'lshr i64 %v8, 32')
            if signed
            else body.replace('lshr i64 %v5, 32', 'ashr i64 %v5, 32')
        )
        require(mutation != body, 'missing carry mutation')
        for verdict, code in [('unsat', body), ('sat', mutation)]:
            data = obligation(code, signed).encode()
            answer = subprocess.check_output(['z3', '-in', '-smt2'], input=data, timeout=10).split()
            require(answer == [verdict.encode()], f'{name} carry proof: {answer!r}')
            print(
                f'PASS {name} carry {"mutation" if code != body else "and low word"} {verdict} {len(data)} bytes {sha256(data).hexdigest()}'
            )


if __name__ == '__main__':
    main()
