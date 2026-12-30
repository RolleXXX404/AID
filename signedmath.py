"""Exact signed word semantics and source-level interval transfer.

No host floating conversion, including for negative 64-bit quotients.
The graph verifier independently reconstructs its own range proofs.
"""

ZERO = 1
NEG_ONE = 2


def signed(domain):
    return domain is not None and domain.kind == 'signed'


def bounds(width):
    edge = 1 << (width - 1)
    return -edge, edge - 1


def wrap(value, width):
    sign = 1 << (width - 1)
    return ((value + sign) & (2 * sign - 1)) - sign


def quotient(x, y):
    magnitude = abs(x) // abs(y)
    return -magnitude if (x < 0) != (y < 0) else magnitude


def remainder(x, y):
    return x - quotient(x, y) * y


def failure(x, y, width):
    return y == 0 or y == -1 and x == -(1 << (width - 1))


def evaluate(op, x, y, width):
    if op in ('/', '%'):
        if failure(x, y, width):
            raise ArithmeticError('undefined signed division')
        return quotient(x, y) if op == '/' else remainder(x, y)
    if op in ('>>', '<<'):
        if not 0 <= y < width:
            raise ArithmeticError('invalid signed shift')
        return wrap(x << y, width) if op == '<<' else x >> y
    from operator import add, sub, mul, and_, or_, xor

    func = {'+': add, '-': sub, '*': mul, '&': and_, '|': or_, '^': xor}
    result = func[op[0]](x, y)
    if op in ('+%', '-%', '*%'):
        return wrap(result, width)
    if wrap(result, width) != result:
        raise ArithmeticError('signed overflow')
    return result


def excluded(value):
    return ZERO if value == 0 else NEG_ONE if value == -1 else 0


def division_range(op, left, right, width, holes):
    """Cover both monotone parts of division after removing up to two points."""
    a, b = left
    c, d = right
    minimum, maximum = bounds(width)
    # This function is also used on the success edge of checked division.
    candidates = {c, d, -2, -1, 1}
    denominators = [k for k in candidates if c <= k <= d and k and not (excluded(k) & holes)]
    if not denominators:
        return minimum, maximum
    if op == '%':
        if a == b and len(denominators) == 1 and not failure(a, denominators[0], width):
            r = remainder(a, denominators[0])
            return r, r
        cap = max(map(abs, denominators)) - 1
        return max(-cap, min(a, 0)), min(cap, max(b, 0))
    values = [quotient(x, y) for x in (a, b) for y in denominators]
    return min(min(values), maximum), min(max(values), maximum)


def interval(op, a, b):
    """Return a mathematical hull or a reason why a source step is unsafe."""
    x, y = a.lo, a.hi
    z, t = b.lo, b.hi
    width = a.w
    low, high = bounds(width)
    if op == '+':
        result = x + z, y + t
    elif op == '-':
        result = x - t, y - z
    elif op == '*':
        corners = x * z, x * t, y * z, y * t
        result = min(corners), max(corners)
    elif op in ('/', '%'):
        if z <= 0 <= t and not b.excluded & ZERO:
            return 'E17', 'signed divisor may be zero'
        if x == low and z <= -1 <= t and not b.excluded & NEG_ONE:
            return 'E16', f'i{width} minimum divided by -1 is not representable'
        result = division_range(op, (x, y), (z, t), width, b.excluded)
    elif op in ('<<', '>>'):
        if not 0 <= z <= t < width:
            return 'E15', f'shift count requires 0..{width - 1}'
        if op == '>>':
            result = min(x >> z, x >> t), max(y >> z, y >> t)
        else:
            result = low, high
    elif op == '&' and (x >= 0 or z >= 0):
        result = 0, min(y if x >= 0 else high, t if z >= 0 else high)
    elif op in ('+%', '-%', '*%', '|', '&', '^'):
        result = low, high
    else:
        return 'E12', f'unsupported signed operator {op}'
    if not low <= result[0] <= result[1] <= high:
        return 'E16', f'possible overflow in {op}, computed {result[0]}..{result[1]} outside i{width}'
    return result
