"""Finite IEEE expressions in the optional FP contract profile.

The surrounding CFG uses fixed-width words. Comparisons always operate in
the floating sort. Neither bits nor the sign of a NaN are observable.
"""

from floatmath import nan, real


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
