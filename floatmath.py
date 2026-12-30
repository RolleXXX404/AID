"""Binary32/64 constants and model semantics. Round an exact ratio once.

The model does not use a binary64 division, square root or decimal intermediary
to approximate binary32 rounding. NaN payloads are outside the scalar language.
"""

from math import copysign, isinf, isnan, isqrt
import struct


class DecimalInput(str):
    """Keep JSON number spelling until the parameter type is known."""

PREDICATES = frozenset(('is_nan', 'is_inf', 'is_finite', 'is_normal', 'is_subnormal', 'is_zero'))
FUNCTIONS = PREDICATES | {'abs', 'sqrt'}
OPERATORS = frozenset(('+', '-', '*', '/'))
COMPARISONS = frozenset(('==', '!=', '<', '<=', '>', '>='))


def real(domain):
    return domain is not None and getattr(domain, 'kind', None) == 'float'


def layout(width):
    if width == 32:
        return 23, 127
    if width == 64:
        return 52, 1023
    raise ValueError('invalid floating width')


def infinity(width):
    frac, bias = layout(width)
    return (2 * bias + 1) << frac


def nan(width):
    return infinity(width) | (1 << (layout(width)[0] - 1))


def unpack(bits, width):
    return struct.unpack('>f' if width == 32 else '>d', bits.to_bytes(width // 8, 'big'))[0]


def rounded(numerator, denominator, width, *, negative=False, root=False):
    """Round |n|/d or its square root to nearest, ties to even."""
    if numerator < 0 or denominator <= 0:
        raise ValueError('expected a nonnegative ratio')
    sign = int(negative) << (width - 1)
    if not numerator:
        return sign
    fraction, bias = layout(width)
    exponent = numerator.bit_length() - denominator.bit_length()
    if numerator << max(0, -exponent) < denominator << max(0, exponent):
        exponent -= 1
    if root:
        exponent //= 2
    if exponent > bias:
        return sign | infinity(width)
    exponent = max(exponent, 1 - bias)
    scale = (fraction - exponent) * (2 if root else 1)
    scaled = numerator << max(0, scale)
    divisor = denominator << max(0, -scale)
    if root:
        word = isqrt(scaled // divisor)
        midpoint = 4 * scaled - divisor * (2 * word + 1) ** 2
    else:
        word, rem = divmod(scaled, divisor)
        midpoint = 2 * rem - divisor
    if midpoint > 0 or (not midpoint and word % 2):
        word += 1
    if word == 1 << (fraction + 1):
        exponent += 1
        word >>= 1
    if exponent > bias:
        return sign | infinity(width)
    # The hidden bit increments the biased exponent for every normal.
    return sign | (((exponent + bias - 1) << fraction) + word)


def decimal(text, width):
    """Convert a lexer-approved decimal literal, with bounded input and scaling."""
    raw = text.replace('_', '').lower()
    if len(raw.lstrip('-')) > 128:
        raise ValueError('floating literal exceeds 128 characters')
    mantissa, _, exp = raw.lstrip('-').partition('e')
    integer, _, tail = mantissa.partition('.')
    n = int(integer + tail)
    k = int(exp or '0')
    if abs(k) > 4096:
        raise ValueError('floating exponent exceeds 4096')
    k -= len(tail)
    bits = rounded(n * 10 ** max(k, 0), 10 ** max(-k, 0), width, negative=text.startswith('-'))
    if n and bits % (1 << (width - 1)) in (0, infinity(width)):
        raise ValueError('nonzero decimal rounds to zero or infinity')
    return bits


def literal_integer(value, width, *, negative_zero=False):
    result = rounded(abs(value), 1, width, negative=value < 0 or negative_zero)
    if unpack(result, width) != value:
        raise ValueError('integer literal is not exactly representable')
    return result


def pack(value, width):
    """Encode a model argument or an already rounded scalar."""
    if isinstance(value, DecimalInput):
        return decimal(value, width)
    if type(value) is str:
        if value in ('nan', 'inf', '-inf'):
            return {
                'nan': nan(width),
                'inf': infinity(width),
                '-inf': infinity(width) | (1 << (width - 1)),
            }[value]
        if (
            value.startswith('0x')
            and len(value) == 2 + width // 4
            and all(c in '0123456789abcdefABCDEF' for c in value[2:])
        ):
            return int(value[2:], 16)
        raise ValueError('expected an FP number, a special value or an exact hexadecimal bit pattern')
    if type(value) is int:
        return literal_integer(value, width)
    if type(value) is not float:
        raise ValueError('expected a floating argument')
    if isnan(value):
        return nan(width)
    sign = copysign(1.0, value) < 0
    if isinf(value):
        return infinity(width) | (int(sign) << (width - 1))
    n, d = value.as_integer_ratio()
    return rounded(abs(n), d, width, negative=sign)


def external(value):
    """Use valid JSON even for exceptional values."""
    if type(value) is float:
        if isnan(value):
            return 'nan'
        if isinf(value):
            return '-inf' if value < 0 else 'inf'
    if isinstance(value, dict):
        return {key: external(v) for key, v in value.items()}
    if isinstance(value, list):
        return [external(v) for v in value]
    return value


def evaluate(op, w, a, b=None):
    """IEEE basic operations on bit patterns in the default FP environment."""
    sign = 1 << (w - 1)
    infinity_bits = infinity(w)
    x = a & (sign - 1)
    if op in PREDICATES:
        boundary = 1 << layout(w)[0]
        return {
            'is_nan': x > infinity_bits,
            'is_inf': x == infinity_bits,
            'is_finite': x < infinity_bits,
            'is_zero': x == 0,
            'is_normal': boundary <= x < infinity_bits,
            'is_subnormal': 0 < x < boundary,
        }[op]
    if op == 'abs':
        return x
    if op == 'neg':
        return a ^ sign
    if op == 'sqrt':
        if not x:
            return a
        if a & sign or x > infinity_bits:
            return nan(w)
        if x == infinity_bits:
            return x
        n, d = unpack(x, w).as_integer_ratio()
        return rounded(n, d, w, root=True)
    if op == '-':
        return evaluate('+', w, a, b ^ sign)
    y = b & (sign - 1)
    negative = bool((a ^ b) & sign)
    s = sign if negative else 0
    if x > infinity_bits or y > infinity_bits:
        return nan(w)
    if op == '+':
        if x == y == infinity_bits and negative:
            return nan(w)
        if x == infinity_bits or y == infinity_bits:
            return a if x == infinity_bits else b
    elif op == '*':
        if infinity_bits in (x, y):
            return nan(w) if not x or not y else s | infinity_bits
    elif op == '/':
        if x == y and x in (0, infinity_bits):
            return nan(w)
        if x == infinity_bits or not y:
            return s | infinity_bits
        if not x or y == infinity_bits:
            return s
    else:
        raise ValueError(f'unknown floating operation {op}')
    p, q = unpack(a, w).as_integer_ratio()
    r, t = unpack(b, w).as_integer_ratio()
    if op == '+':
        total = p * t + q * r
        return rounded(abs(total), q * t, w, negative=total < 0 or (total == 0 and bool(a & b & sign)))
    if op == '*':
        return rounded(abs(p * r), q * t, w, negative=negative)
    return rounded(abs(p) * t, q * abs(r), w, negative=negative)
