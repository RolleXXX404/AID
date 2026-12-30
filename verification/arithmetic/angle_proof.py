"""Exact rational forward-error certificate for the accepted small-angle graphs.

The input is an already represented IEEE word. The only analytic assumption
is the Taylor remainder for sine and cosine on the real interval [-1/8,1/8].
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import factorial
import struct

from check import compile_source
from flow import Branch, Compute, Finish, Store
from objectinfo import require
from postcheck import render_clause
from verification.frontend import ROOT

RADIUS = Q(1, 8)
LIMITS = {
    32: {'sin_small': Q(2, 10**8), 'cos_small': Q(8, 10**8)},
    64: {'sin_small': Q(4, 10**17), 'cos_small': Q(2, 10**16)},
}


def source(width):
    p = ROOT / 'library'
    return (
        (p / 'precision' / f'f{width}.aid').read_text('ascii')
        + '\n'
        + (p / 'angles.aid').read_text('ascii')
        + '\n'
        + (p / 'sincos.aid').read_text('ascii')
    )


def scalar(ref, w):
    require(ref.width == w and ref.domain and ref.domain.name.s == f'f{w}', 'unexpected arithmetic type')
    require(type(ref.key) is int, 'nonconstant scalar')
    value = struct.unpack('<f' if w == 32 else '<d', ref.key.to_bytes(w // 8, 'little'))[0]
    return Q.from_float(value)


@dataclass(frozen=True)
class Bound:
    # Coefficient order is increasing. Magnitude bounds the ideal operation,
    # error bounds the distance from that operation after all prior rounding.
    polynomial: tuple[Q, ...]
    magnitude: Q
    error: Q

    def apply(self, op, b, w):
        a = self
        x, y = a.polynomial, b.polynomial
        if op == '*':
            coeff = [Q(0)] * (len(x) + len(y) - 1)
            require(len(coeff) <= 12, 'degree exceeds certificate')
            for i, left in enumerate(x):
                for j, right in enumerate(y):
                    coeff[i + j] += left * right
            mag = a.magnitude * b.magnitude
            err = a.error * b.magnitude + b.error * a.magnitude + a.error * b.error
        elif op == '-':
            coeff = [Q(0)] * max(len(x), len(y))
            for i, k in enumerate(x):
                coeff[i] += k
            for i, k in enumerate(y):
                coeff[i] -= k
            mag = a.magnitude + b.magnitude
            err = a.error + b.error
        elif op == '/':
            require(len(y) == 1 and y[0] > 0 and b.error == 0, 'expected exact positive denominator')
            coeff = [c / y[0] for c in x]
            mag = a.magnitude / y[0]
            err = a.error / y[0]
        else:
            raise ValueError(f'not a certified operation: {op}')
        # A conservative distance from overflow for both precisions.
        exact_operation_bound = mag + err
        require(exact_operation_bound < 2**32, 'intermediate too large')
        p, tiny = (24, 150) if w == 32 else (53, 1075)
        rounded_error = err + exact_operation_bound / (1 << p) + Q(1, 1 << tiny)
        return Bound(tuple(coeff), mag, rounded_error)


def helper(module, name, w):
    p = module.procs[name]
    require(
        p.fp
        and p.internal
        and len(p.params) == 1
        and p.params[0][1].domain.name.s == f'f{w}'
        and p.returns.name.s == f'f{w}',
        'unexpected helper signature',
    )
    require(
        [render_clause(x, p) for x in p.requires] == ['((x >= -0.125) && (x <= 0.125))'],
        'changed helper precondition',
    )
    graph = module.graphs[name]
    require(
        len(graph.blocks) == 1 and isinstance(graph.blocks[0].end, Finish), 'unexpected helper control flow'
    )
    block = graph.blocks[0]
    values = {'p0': Bound((Q(0), Q(1)), RADIUS, Q(0))}

    def expression(ref):
        if type(ref.key) is int:
            v = scalar(ref, w)
            return Bound((v,), abs(v), Q(0))
        require(ref.key in values, 'unknown operand')
        return values[ref.key]

    ops = 0
    for op in block.instructions:
        require(isinstance(op, Compute) and op.result.width == w, 'not a scalar operation')
        operands = [expression(arg) for arg in op.args]
        if op.op == 'bind':
            (value,) = operands
        else:
            a, b = operands
            value = a.apply(op.op, b, w)
            ops += 1
        values[op.result.key] = value
    output = expression(block.end.result)
    odd = name == 'sin_small'
    degree = 11 if odd else 10
    expected = tuple(Q((-1) ** (n // 2), factorial(n)) if n % 2 == odd else Q(0) for n in range(degree + 1))
    require(output.polynomial == expected, 'unexpected Taylor coefficients')
    # The next same-parity term is the first nonzero term omitted. Equivalently
    # use the Taylor formula through degree+1, whose last coefficient is zero.
    tail = RADIUS ** (degree + 2) / factorial(degree + 2)
    require(output.error + tail < LIMITS[w][name], 'absolute error budget exceeded')
    return ops, output.error, tail


def pair(module, w):
    proc = module.procs['sincos_small']
    require(
        proc.fp
        and not proc.internal
        and len(proc.params) == 2
        and proc.params[0][1].domain.name.s == f'f{w}',
        'unexpected public signature',
    )
    graph = module.graphs['sincos_small']
    blocks = {b.label: b for b in graph.blocks}
    require(len(blocks) == 5, 'unexpected pair graph')
    at = 'entry'
    for operator, k in [('>=', -RADIUS), ('<=', RADIUS)]:
        block = blocks[at]
        require(isinstance(block.end, Branch) and len(block.instructions) == 1, 'missing range guard')
        test = block.instructions[0]
        require(
            isinstance(test, Compute) and test.op == operator and test.result == block.end.condition,
            'wrong comparison',
        )
        x, bound = test.args
        require(x.key == 'p0' and scalar(bound, w) == k, 'changed domain')
        bad = blocks[block.end.no]
        require(
            not bad.instructions and isinstance(bad.end, Finish) and bad.end.result.key == 1,
            'write on rejection',
        )
        at = block.end.yes
    ok = blocks[at]
    require(
        isinstance(ok.end, Finish) and ok.end.result.key == 0 and len(ok.instructions) == 4,
        'missing result pair',
    )
    for index, name in enumerate(('sin_small', 'cos_small')):
        call, write = ok.instructions[2 * index : 2 * index + 2]
        require(
            isinstance(call, Compute)
            and call.op == 'call'
            and call.resource == name
            and len(call.args) == 1
            and call.args[0].key == 'p0',
            'wrong function or argument',
        )
        require(
            isinstance(write, Store)
            and write.resource == 'out'
            and write.index == index
            and write.value == call.result,
            'pair output swapped or changed',
        )
    record = proc.params[1][1].record
    require(
        record
        and [f.name.s for f in record.fields] == ['sine', 'cosine']
        and all(f.domain and f.domain.name.s == f'f{w}' for f in record.fields),
        'wrong pair layout',
    )


def certify(module, w):
    require(w in LIMITS, 'unsupported width')
    pair(module, w)
    return {name: helper(module, name, w) for name in LIMITS[w]}


def main():
    for width in LIMITS:
        m = compile_source(source(width))
        for name, (ops, rounding, tail) in certify(m, width).items():
            print(
                f'PASS f{width} {name} operations={ops} '
                f'rounding={float(rounding):.9e} tail={float(tail):.9e} '
                f'absolute bound < {float(LIMITS[width][name]):.1e}',
                flush=True,
            )


if __name__ == '__main__':
    main()
