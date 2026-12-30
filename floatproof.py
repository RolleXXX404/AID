"""Finite IEEE expressions in the optional FP contract profile.

The surrounding CFG uses fixed-width words. The language never observes
the payload or the sign of a NaN.
"""

from floatmath import infinity, nan, pack as bits, real


def sort(w):
    if w == 32:
        return '8 24'
    if w == 64:
        return '11 53'
    raise ValueError('invalid floating sort')


def unpack(value, width):
    return f'((_ to_fp {sort(width)}) {value})'


def pack(term, width):
    # SMT-LIB leaves fp.to_ieee_bv unspecified for a NaN. Project that one
    # class to a quiet NaN in proofs only. No such instruction goes into IR.
    return (
        f'(let ((rounded {term})) (ite (fp.isNaN rounded) '
        f'(_ bv{nan(width)} {width}) (fp.to_ieee_bv rounded)))'
    )


def convert(value, width, domain, target):
    if real(domain):
        if width == target:
            return value
        term = unpack(value, width)
    else:
        term = value
    op = 'to_fp' if domain else 'to_fp_unsigned'
    return pack(f'((_ {op} {sort(target)}) RNE {term})', target)


def compare_quotients(op, width, numerator, denominator):
    """IEEE equality between identical divisions is false exactly for NaN."""
    x = unpack(numerator, width)
    y = unpack(denominator, width)
    invalid = (
        f'(or (fp.isNaN {x}) (fp.isNaN {y}) '
        f'(and (fp.isZero {x}) (fp.isZero {y})) '
        f'(and (fp.isInfinite {x}) (fp.isInfinite {y})))'
    )
    if op == '==':
        return f'(not {invalid})'
    if op == '!=':
        return invalid
    raise ValueError('unsupported quotient comparison')


def magnitude(value, width):
    return f'(bvand {value} (_ bv{(1 << (width - 1)) - 1} {width}))'


def nan_word(value, width):
    return f'(bvugt {magnitude(value, width)} (_ bv{infinity(width)} {width}))'


def equal_words(a, b, width):
    """Equal non-NaN words or zeros of either sign. Check all bits before
    using equality of words to transport the result of a rounded operation.
    """
    x, y = magnitude(a, width), magnitude(b, width)
    zeros = f'(and (= {x} (_ bv0 {width})) (= {y} (_ bv0 {width})))'
    return f'(or (and (= {a} {b}) (not {nan_word(a, width)})) {zeros})'


class Pointwise:
    """Redundant congruences, never a replacement for the exact IEEE equations."""

    LIMIT = 64

    def __init__(self):
        self.known = {}
        self.seed = []

    @staticmethod
    def initial_words(ctx):
        eligible = (k for k in ctx.float_names if k in ctx.inputs and k.startswith(('buf', 'p')))
        return sorted(eligible, key=lambda k: (not k.startswith('p'), k))[:8]

    def partition(self, ctx):
        # Try distinct non-identity values, NaNs, then a zero buffer with
        # unrestricted scalars. The final alternative covers EVERY other
        # assignment. Do not prescribe different values for later reads:
        # their addresses can coincide with the original observations.
        finite, exceptional = [], []
        for i, key in enumerate(self.seed, start=2):
            w = ctx.float_names[key]
            finite.append(f'(= {key} (_ bv{bits(i, w)} {w}))')
            exceptional.append(f'(= {key} (_ bv{nan(w)} {w}))')
        cells = sorted(k for k in ctx.float_names if k in ctx.inputs and k.startswith(('buf', 'cbuf')))
        zero = [f'(= {key} (_ bv0 {ctx.float_names[key]}))' for key in cells[:16]]
        parts = ['(and ' + ' '.join(case) + ')' for case in (finite, exceptional, zero) if case]
        if parts:
            p = ' '.join(parts)
            ctx.lines.append(f'(assert (or {p} (not (or {p}))))')

    def emit(self, ctx, op, width, a, b=None):
        if op == 'is_nan':
            return nan_word(a, width)
        if op in ('==', '!='):
            equal = equal_words(a, b, width)
            return equal if op == '==' else f'(not {equal})'
        if op not in ('+', '-', '*'):
            return term(op, width, a, b)
        key = op, width, a, b
        if key in self.known:
            return self.known[key]
        if len(self.known) >= self.LIMIT:
            return term(op, width, a, b)
        lines = ctx.lines
        if not self.known:
            self.seed = self.initial_words(ctx)
            lines.append('; aid: fp pointwise')
        name = f'rounded{len(self.known)}'
        lines.append(f'(declare-const {name} (_ BitVec {width}))')
        for (prior, w, x, y), previous in self.known.items():
            if op == prior and width == w:
                # Numeric equality is insufficient: +0 and -0 may yield
                # different bits. Operand positions and precisions matter.
                lines.append(f'(assert (=> (and (= {a} {x}) (= {b} {y})) (= {name} {previous})))')
        lines.append(f'(assert (= {name} {term(op, width, a, b)}))')
        self.known[key] = name
        return name


def term(op, width, a, b=None):
    x = unpack(a, width)
    if op == 'is_finite':
        return f'(not (or (fp.isInfinite {x}) (fp.isNaN {x})))'
    pred = {
        'is_zero': 'isZero',
        'is_nan': 'isNaN',
        'is_inf': 'isInfinite',
        'is_normal': 'isNormal',
        'is_subnormal': 'isSubnormal',
    }
    if op in pred:
        return f'(fp.{pred[op]} {x})'
    if op in ('neg', 'abs', 'sqrt'):
        mode = ' RNE' if op == 'sqrt' else ''
        return pack(f'(fp.{op}{mode} {x})', width)
    y = unpack(b, width)
    relation = {'==': 'eq', '<': 'lt', '<=': 'leq', '>': 'gt', '>=': 'geq'}
    if op == '!=':
        return f'(not (fp.eq {x} {y}))'
    if op in relation:
        return f'(fp.{relation[op]} {x} {y})'
    f = {'+': 'add', '-': 'sub', '*': 'mul', '/': 'div'}[op]
    return pack(f'(fp.{f} RNE {x} {y})', width)
