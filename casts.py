"""Checked word conversions. The LLVM and proof predicates are independent."""

from math import isfinite
import floatmath as fp
import floatproof
import floatlower
from signedmath import signed

NAMES = {'int': 'i32', 'long': 'i64', 'i32': 'i32', 'i64': 'i64', 'u32': 'u32', 'u64': 'u64'}
TESTS = frozenset('fits_' + key for key in NAMES.values())


def target(width, domain):
    return ('i' if signed(domain) else 'u') + str(width)


def limits(key):
    bits = int(key[1:])
    if key[0] == 'i':
        return -(1 << (bits - 1)), (1 << (bits - 1)) - 1
    return 0, (1 << bits) - 1


def fit(value, key):
    if type(value) is float:
        if not isfinite(value):
            return None
        value = int(value)
    lo, hi = limits(key)
    return value if lo <= value <= hi else None


def source_bounds(value, key, checked):
    destination = limits(key)
    if fp.real(value.ref.domain):
        if checked:
            return destination
        if type(value.ref.key) is int:
            n = fit(fp.unpack(value.ref.key, value.w), key)
            if n is not None:
                return n, n
        return None
    low, high = destination
    if not checked:
        if not low <= value.lo <= value.hi <= high:
            return None
        return value.lo, value.hi
    first, last = max(low, value.lo), min(high, value.hi)
    return (first, last) if first <= last else destination


def llvm_test(out, source, key):
    """Check the original operand. No partial cast is evaluated on failure."""
    typed = out.typed(source)
    low, high = limits(key)
    checks = []
    if fp.real(source.domain):
        w = source.width
        # A truncated integer is in range exactly for min - 1 < x < max + 1.
        # When min-1 is not representable the first admissible value is min.
        below = low - 1
        limit = fp.rounded(abs(below), 1, w, negative=True)
        predicate = 'ogt' if fp.unpack(limit, w) == below else 'oge'
        if predicate == 'oge':
            limit = fp.literal_integer(low, w)
        checks.append(f'fcmp {predicate} {typed}, {floatlower.literal(w, limit)}')
        upper = fp.literal_integer(high + 1, w)
        checks.append(f'fcmp olt {typed}, {floatlower.literal(w, upper)}')
    else:
        start, stop = limits(target(source.width, source.domain))
        if start < low:
            checks.append(f'icmp sge {typed}, {low}')
        if stop > high:
            cmp = 'sle' if signed(source.domain) else 'ule'
            checks.append(f'icmp {cmp} {typed}, {high}')
    if not checks:
        return 'true'
    a = out.fresh(checks[0])
    if len(checks) == 1:
        return a
    b = out.fresh(checks[1])
    return out.fresh(f'and i1 {a}, {b}')


def llvm_cast(out, source, dest):
    if fp.real(source.domain):
        op = 'fptosi' if signed(dest.domain) else 'fptoui'
    elif source.width == dest.width:
        return out.ref(source)
    elif source.width > dest.width:
        op = 'trunc'
    else:
        op = 'sext' if signed(source.domain) else 'zext'
    return out.fresh(f'{op} {out.typed(source)} to i{dest.width}')


def proof(value, width, domain, key):
    """Return a boolean and a result term. Conversion is defined only under the boolean."""
    n = int(key[1:])
    lo, hi = limits(key)
    if fp.real(domain):

        def bound(k):
            bits = fp.literal_integer(k, width)
            return floatproof.unpack(f'(_ bv{bits} {width})', width)

        x = floatproof.unpack(value, width)
        z = f'(fp.roundToIntegral RTZ {x})'
        ok = f'(and (fp.geq {z} {bound(lo)}) (fp.lt {z} {bound(hi + 1)}))'
        kind = 'sbv' if key[0] == 'i' else 'ubv'
        return ok, f'((_ fp.to_{kind} {n}) RTZ {x})'
    ext = 'sign' if signed(domain) else 'zero'
    wide = f'((_ {ext}_extend {65 - width}) {value})'
    ok = f'(and (bvsge {wide} (_ bv{lo % (1 << 65)} 65)) (bvsle {wide} (_ bv{hi} 65)))'
    return ok, f'((_ extract {n - 1} 0) {wide})'
