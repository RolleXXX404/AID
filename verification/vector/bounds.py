"""Check every local 32-bit transfer rule used before SSE2 signed reductions."""

from math import ceil
from statistics import median

from reductions import ADD, SUB, MUL, SHL, LSHR, AND, OR, XOR, significant_bits
from objectinfo import require
from verification.vector.equivalence import Query, bv, run, z3_api

BINARY = {ADD: 'bvadd', SUB: 'bvsub', MUL: 'bvmul', AND: 'bvand', OR: 'bvor', XOR: 'bvxor'}
SHIFT = {SHL: 'bvshl', LSHR: 'bvlshr'}


def product_step():
    """Prove the two cases of binary multiplication modulo 2**32."""
    q = Query()
    q.input('x', 32)
    q.input('y', 32)
    q.equal('(bvmul x (_ bv0 32))', bv(0, 32))
    for digit in (0, 1):
        y2 = f'(bvmul y {bv(2, 32)})'
        p2 = f'(bvmul (bvmul x y) {bv(2, 32)})'
        q.equal(f'(bvmul x (bvadd {y2} {bv(digit, 32)}))', f'(bvadd {p2} {"x" if digit else bv(0, 32)})')
    # Normalize products before bit-blasting the three polynomial identities.
    return q.query().replace(
        '(check-sat)', '(check-sat-using (then (using-params simplify :som true) smt))'
    )


def cases(op, a, rule=significant_bits):
    """Masking arbitrary x,y enumerates exactly the words allowed by each bit bound."""

    def mask(n):
        require(type(n) is int and 0 <= n <= 32, 'invalid significant bit count')
        return bv((1 << n) - 1, 32)

    q = Query()
    for symbol in ('x', 'y'):
        q.input(symbol, 32)
    left = q.term(f'(bvand x {mask(a)})', 32)
    count = 0
    if op == MUL:
        # Induct on the significant bits of y. A direct nonlinear query over
        # all pairs hit the timeout. The step uses any partial product below
        # the previous limit, and both possible next digits.
        q.lines.append('(declare-const digit Bool)')
        partial = q.input('partial', 32)
        next_value = f'(bvadd (bvmul {partial} {bv(2, 32)}) (ite digit {left} {bv(0, 32)}))'
        previous = 0
        for b in range(33):
            bits = rule(MUL, a, b)
            maximum = ((1 << a) - 1) * ((1 << b) - 1)
            limit = mask(bits)
            if maximum > 0xFFFFFFFF:
                # The modular result is an arbitrary 32-bit word.
                q.failures.append(f'(bvugt y {limit})')
            else:
                bound = min(maximum, (1 << bits) - 1)
                result = next_value if b else bv(0, 32)
                q.failures.append(
                    f'(and (bvule partial {bv(previous, 32)}) (bvugt {result} {bv(bound, 32)}))'
                )
            previous = maximum
            count += 1
    elif op in BINARY:
        for b in range(33):
            limit = mask(rule(op, a, b))
            result = f'({BINARY[op]} {left} (bvand y {mask(b)}))'
            q.failures.append(f'(bvugt {result} {limit})')
            count += 1
    else:
        for amount in range(32):
            # For a packet the left shifts use the largest amount and
            # logical right shifts the smallest, even if they differ by lane.
            bound = rule(op, a, amount.bit_length(), amount)
            for other in range(32):
                extreme = (max if op == SHL else min)(amount, other)
                require(
                    bound <= rule(op, a, max(amount, other).bit_length(), extreme),
                    'unsafe shift aggregation',
                )
            result = f'({SHIFT[op]} {left} {bv(amount, 32)})'
            q.failures.append(f'(bvugt {result} {mask(bound)})')
            count += 1
    return q.query(), count


def check():
    solver = z3_api()
    lemma = product_step()
    conditions, size, times = 0, len(lemma), [run(solver, lemma)]
    for op in (*BINARY, *SHIFT):
        for left in range(33):
            query, n = cases(op, left)
            try:
                times.append(run(solver, query))
            except ValueError as exc:
                raise ValueError(f'bit bound op={op}, left={left}: {exc}') from exc
            size += len(query)
            conditions += n
    print(
        f'PASS unsigned u32 bounds {conditions} inequalities, {len(times)} UNSAT, {size} bytes, '
        f'median {median(times) / 1e6:.3f} ms, p95 {sorted(times)[ceil(0.95 * len(times)) - 1] / 1e6:.3f} ms',
        flush=True,
    )


if __name__ == '__main__':
    check()
