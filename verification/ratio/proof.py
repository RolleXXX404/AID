"""Local identities for the exact 128/64 algorithm, tied to shape.verify.

Every formula is closed except for named finite-width inputs. An identity
is admitted only if its counterexample query is UNSAT. In particular no
timeout establishes a carry, a quotient digit or a loop invariant.
"""

from functools import reduce

from verification.vector.equivalence import Query, bv

MASK = 2**32 - 1


def z(term, bits):
    return f'((_ zero_extend {bits}) {term})'


def add(*args):
    return reduce(lambda a, b: f'(bvadd {a} {b})', args)


def multiply(a, b):
    return f'(bvmul {a} {b})'


def shift(a, k, width=64):
    return f'(bvshl {a} {bv(k, width)})'


def shr(a, k):
    return f'(bvlshr {a} {bv(k, 64)})'


def mask(a, m):
    return f'(bvand {a} {bv(m, 64)})'


def polynomial(q):
    # Normalize finite ring identities before bit-blasting products.
    return q.query().replace(
        '(check-sat)',
        '(check-sat-using (then (using-params simplify :som true :bv-sort-ac true :mul2concat false) qfbv))',
    )


def splitting():
    q = Query()
    x = q.input('x', 64)
    lo = q.term(mask(x, MASK), 64)
    hi = q.term(shr(x, 32), 64)
    q.equal(z(x, 64), add(z(lo, 64), shift(z(hi, 64), 32, 128)))
    for n in (lo, hi):
        q.failures.append(f'(bvugt {n} {bv(MASK, 64)})')
    return q.query()


def limb_bound():
    q = Query()
    x, y = [z(q.input(k, 32), 32) for k in ('x', 'y')]
    q.failures.append(f'(bvugt {multiply(x, y)} {bv(MASK**2, 64)})')
    return q.query()


def distribute():
    # Identity modulo 2^128. The carry lemma below additionally proves that
    # the reconstructed product is in range for the four 32-bit limb products.
    q = Query()
    al, ah, bl, bh = [q.input(k, 128) for k in ('al', 'ah', 'bl', 'bh')]
    base = bv(2**32, 128)
    a = add(al, multiply(ah, base))
    b = add(bl, multiply(bh, base))
    expected = add(
        multiply(al, bl),
        multiply(base, multiply(ah, bl)),
        multiply(base, multiply(al, bh)),
        multiply(bv(2**64, 128), multiply(ah, bh)),
    )
    q.equal(multiply(a, b), expected)
    return polynomial(q)


def low_word():
    q = Query()
    x, y = [q.input(k, 64) for k in ('x', 'y')]
    q.equal(multiply(x, y), f'((_ extract 63 0) {multiply(z(x, 64), z(y, 64))})')
    return q.query()


def carries(broken=False):
    q = Query()
    parts = [q.input(name, 64) for name in ('ll', 'hl', 'lh', 'hh')]
    for name in parts:
        q.lines.append(f'(assert (bvule {name} {bv(MASK**2, 64)}))')
    ll, hl, lh, hh = parts
    # At width 130, no sum of these four weighted words can wrap.
    full = q.term(add(*(shift(z(v, 66), k, 130) for v, k in zip(parts, (0, 32, 32, 64), strict=True))), 130)
    t = q.term(add(hl, shr(ll, 32)), 64)
    u = q.term(add(lh, mask(t, MASK)), 64)
    top = q.term(add(hh, shr(t, 32), shr(u, 33 if broken else 32)), 64)
    q.equal(f'((_ extract 129 128) {full})', bv(0, 2))
    q.equal(top, f'((_ extract 127 64) {full})')
    q.equal(z(t, 1), add(z(hl, 1), z(shr(ll, 32), 1)))
    q.equal(z(u, 1), add(z(lh, 1), z(mask(t, MASK), 1)))
    q.equal(z(top, 2), add(z(hh, 2), z(shr(t, 32), 2), z(shr(u, 32), 2)))
    return q.query()


def division_domain(broken=False):
    q = Query()
    h, l, d = [q.input(v, 64) for v in ('hi', 'lo', 'd')]
    wide = f'(concat {h} {l})'
    threshold = f'(concat {d} {bv(0, 64)})'
    cmp = 'bvule' if broken else 'bvult'
    q.equal(f'({cmp} {h} {d})', f'(and (distinct {d} {bv(0, 64)}) (bvult {wide} {threshold}))')
    return q.query()


def digit(broken=None):
    q = Query()
    r, s, d = [q.input(v, 64) for v in ('rem', 'digits', 'divisor')]
    q.lines.append(f'(assert (bvult {r} {d}))')
    # The 65th bit makes the subtraction mandatory even when the low word
    # is smaller than the divisor.
    full = q.term(f'(concat {r} ((_ extract 63 63) {s}))', 65)
    partial = q.term(f'(bvor {shift(r, 1)} {shr(s, 63)})', 64)
    carry = bv(0, 64) if broken == 'carry' else shr(r, 63)
    cmp = 'bvugt' if broken == 'tie' else 'bvuge'
    take = q.term(f'(ite ({cmp} {partial} {d}) {bv(1, 64)} {carry})', 64)
    rem = q.term(f'(bvsub {partial} {multiply(d, take)})', 64)
    q.equal(partial, f'((_ extract 63 0) {full})')
    q.equal(take, f'(ite (bvuge {full} {z(d, 1)}) {bv(1, 64)} {bv(0, 64)})')
    q.equal(full, add(z(rem, 1), f'(ite (= {take} {bv(1, 64)}) {z(d, 1)} {bv(0, 65)})'))
    q.failures.append(f'(bvuge {rem} {d})')
    return q.query()


def prefix(k):
    # At step k the low k positions are the quotient prefix, all higher
    # positions hold the unconsumed suffix of the original low word.
    q = Query()
    lo = q.input('lo', 64)
    prefix = mask(q.input('quot', 64), 2**k - 1)
    take = z(q.input('bit', 1), 63)
    old = f'(bvor {shift(lo, k)} {prefix})'
    q.equal(shr(old, 63), mask(shr(lo, 63 - k), 1))
    updated = f'(bvor {shift(old, 1)} {take})'
    value = add(prefix, prefix, take)
    q.equal(z(value, 1), add(z(prefix, 1), z(prefix, 1), z(take, 1)))
    q.equal(updated, f'(bvor {shift(lo, k + 1)} {value})')
    q.equal(mask(updated, 2 ** (k + 1) - 1), value)
    if k == 63:
        q.equal(updated, value)
    return q.query()


def invariant():
    # Substituting 2*r+b = digit*d+next in the invariant reduces to
    # this polynomial identity. Its inputs are unconstrained.
    q = Query()
    p, d, t, r = [q.input(v, 128) for v in ('prefix', 'd', 'take', 'next')]
    q.equal(add(multiply(d, add(p, p, t)), r), add(multiply(d, p), multiply(d, p), multiply(d, t), r))
    return polynomial(q)


def cases():
    yield 'split', splitting()
    yield '32-bit-products', limb_bound()
    yield 'distributivity', distribute()
    yield 'low-word', low_word()
    yield 'carries', carries()
    yield 'quotient-domain', division_domain()
    yield 'digit', digit()
    yield 'euclidean-step', invariant()
    for k in range(64):
        yield f'prefix-{k:02}', prefix(k)


def negatives():
    yield 'wrong-carry', carries(True)
    yield 'zero-or-overflow', division_domain(True)
    yield 'lost-bit', digit('carry')
    yield 'wrong-tie', digit('tie')
