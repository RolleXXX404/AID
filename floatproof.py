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


def finite_word(value, width):
    return f'(bvult {magnitude(value, width)} (_ bv{infinity(width)} {width}))'


def equal_words(a, b, width):
    """Equal non-NaN words or zeros of either sign. Check all bits before
    using equality of words to transport the result of a rounded operation.
    """
    x, y = magnitude(a, width), magnitude(b, width)
    zeros = f'(and (= {x} (_ bv0 {width})) (= {y} (_ bv0 {width})))'
    return f'(or (and (= {a} {b}) (not {nan_word(a, width)})) {zeros})'


def zero_alternatives(a, b, width):
    """Comparison against either zero leaves exactly two possible words."""
    positive = f'(_ bv0 {width})'
    negative = f'(_ bv{1 << (width - 1)} {width})'
    for literal, value in ((a, b), (b, a)):
        if literal in (positive, negative):
            return f'(= {value} {positive})', f'(= {value} {negative})'
    return None


def equal_or_both_nan(a, b, width):
    """Contract equivalence only. Never transport these equalities into arithmetic."""
    zero = f'(_ bv0 {width})'
    zeros = f'(and (= {magnitude(a, width)} {zero}) (= {magnitude(b, width)} {zero}))'
    return f'(or (= {a} {b}) {zeros} (and {nan_word(a, width)} {nan_word(b, width)}))'


def ordered_words(op, a, b, width):
    """Monotone unsigned key for every non-NaN IEEE word, with one zero."""
    zero = f'(_ bv0 {width})'
    sign = f'(_ bv{1 << (width - 1)} {width})'

    def key(x):
        return (
            f'(ite (= {magnitude(x, width)} {zero}) {sign} '
            f'(ite (bvslt {x} {zero}) (bvnot {x}) (bvor {x} {sign})))'
        )

    predicate = {'<': 'bvult', '<=': 'bvule', '>': 'bvugt', '>=': 'bvuge'}[op]
    return f'(and (not {nan_word(a, width)}) (not {nan_word(b, width)}) ({predicate} {key(a)} {key(b)}))'


def scope_premises(lines, start, count):
    """For expensive pointwise goals keep the entry query exactly as emitted.

    The solver otherwise starts lowering the full set of FP assertions on
    push, before the selected tactic gets the goal. After entry each test
    now asks for ¬(H => C), exactly H ∧ ¬C, including grouped tests. No
    condition is discarded. Only compiler-generated single-line commands
    pass here. A split hint, if any, is emitted later.
    """
    tail = lines[start:]
    fixed, assumptions, claims = [], [], []
    for line in tail:
        if line.startswith('(assert '):
            if not line.endswith(')'):
                raise ValueError('malformed pointwise premise')
            assumptions.append(line[len('(assert ') : -1])
        elif line.startswith('(define-fun claim'):
            claims.append(line)
        else:
            fixed.append(line)
    if not assumptions:
        return
    if len(claims) != count:
        raise ValueError('incomplete pointwise proof')
    fixed.append('; aid: scoped premises')
    fixed.append('(define-fun premises () Bool (and ' + ' '.join(assumptions) + '))')
    for i, line in enumerate(claims):
        header = f'(define-fun claim{i} () Bool '
        if not line.startswith(header) or not line.endswith(')'):
            raise ValueError('unexpected pointwise claim')
        fixed.append(header + '(=> premises ' + line[len(header) :] + ')')
    lines[start:] = fixed


def split_cases(ctx, cases):
    """Expose candidates to split-clause together with their full complement."""
    parts = ['(and ' + ' '.join(case) + ')' for case in cases if case]
    if parts:
        p = ' '.join(parts)
        ctx.lines.append(f'(assert (or {p} (not (or {p}))))')


def literal_case(ctx, a, b):
    """Suggest exact words from branch tests, without rewriting IEEE equality."""
    if len(ctx.fp_equalities) >= 8:
        return
    for key, value in ((a, b), (b, a)):
        if key in ctx.float_names and key in ctx.inputs and value.startswith('(_ bv'):
            term = f'(= {key} {value})'
            if term not in ctx.fp_equalities:
                ctx.fp_equalities.append(term)


def scalar_quotients(ctx):
    """Different quotient operands may need a concrete distinguishing input."""
    pairs = iter(ctx.quotients.values())
    first = next(pairs, None)
    if not any(item != first for item in pairs):
        return
    names = sorted(k for k in ctx.float_names if k in ctx.inputs and k.startswith(('m', 'p')))
    if not names:
        return
    fraction, integers = [], []
    for i, key in enumerate(names[:8], start=2):
        w = ctx.float_names[key]
        fraction.append(f'(= {key} (_ bv{bits(0.25, w)} {w}))')
        integers.append(f'(= {key} (_ bv{bits(i, w)} {w}))')
    ctx.lines.append('; aid: scalar quotients')
    split_cases(ctx, (fraction, integers, *([term] for term in ctx.fp_equalities)))


class Pointwise:
    """Redundant congruences, never a replacement for the exact IEEE equations."""

    LIMIT = 64

    def __init__(self):
        self.known = {}
        self.seed = []
        self.addresses = {}

    @staticmethod
    def initial_words(ctx):
        eligible = (k for k in ctx.float_names if k in ctx.inputs and k.startswith(('buf', 'p')))
        return sorted(eligible, key=lambda k: (not k.startswith('p'), k))[:8]

    def alternating(self, ctx):
        """One candidate for neighbour swaps and rounding-order mistakes.

        For binary precision p, 2**p and 1/4 expose a large ULP gap. Use
        address parity instead of the order of reads, so aliases agree.
        Intermediate versions of mutable memory remain unrestricted.
        """
        if not self.addresses or 'ordinal' not in ctx.inputs:
            return []
        # Include the initial fields of a state record. Later versions of
        # the same object may be arbitrary and must not be equated to them.
        names = sorted(k for k in ctx.float_names if k in ctx.inputs and k.startswith(('buf', 'p', 'm')))
        terms = []
        for key in names[:32]:
            w = ctx.float_names[key]
            small = f'(_ bv{bits(0.25, w)} {w})'
            value = small
            if key.startswith('buf') and not ctx.buffers.offsets['addr_' + key][1].writable:
                big = bits(1 << (24 if w == 32 else 53), w)
                value = f'(ite (= ((_ extract 0 0) addr_{key}) #b0) (_ bv{big} {w}) {small})'
            terms.append(f'(= {key} {value})')
        terms.extend(
            f'(= p{i} (_ bv{i} {ty.width}))'
            for i, ty in ctx.params.values()
            if i < 16 and ty.kind == 'int' and ty.domain is None
        )
        return [*terms, '(= ordinal (_ bv0 32))']

    def later_step(self, ctx):
        """Try the second element after earlier loops have finished.

        Index zero is fixed by many permutations. Equal coefficients
        also hide swaps. Leave lengths, prior writes and intermediate
        words free. A short or unreachable loop just makes this case
        infeasible, and the complement still covers the full input.
        """
        if not self.addresses or 'ordinal' not in ctx.inputs:
            return []
        heads = [x.loop for x in ctx.invariants if x.phase == 'invariant_base' and x.number == 1]
        if not 1 <= len(heads) <= 16:
            return []
        names = sorted(k for k in ctx.float_names if k in ctx.inputs and k.startswith(('buf', 'p')))
        if len(heads) == 1 and sum(k.startswith('p') for k in names) < 2:
            return []
        terms = []
        power = 0
        for key in names[:64]:
            w = ctx.float_names[key]
            if key.startswith('p'):
                value = f'(_ bv{bits(2.0 ** (power % 6 - 2), w)} {w})'
                power += 1
            else:
                big = f'(_ bv{bits(3, w)} {w})'
                small = f'(_ bv{bits(0.25, w)} {w})'
                value = f'(ite (= ((_ extract 0 0) addr_{key}) #b0) {big} {small})'
            terms.append(f'(= {key} {value})')
        terms.append('(= ordinal (_ bv1 32))')
        terms.extend(f'(= {ctx.ref(loop.result)} {ctx.ref(loop.count)})' for loop in heads[:-1])
        terms.append(f'(= {ctx.ref(heads[-1].result)} (_ bv1 32))')
        return terms

    def call_cases(self, ctx):
        """Vary the input planes and the scalar results of modular calls.

        A zero result can expose an early store on a numerical failure.
        Nonzero results reach arithmetic updates. Keep the same value at
        every observed entry address of a buffer. No candidate pins the
        intermediate memory returned by a helper or bypasses its contract.
        """
        if not self.known or 'ordinal' not in ctx.inputs:
            return ()

        def result(key):
            return key.startswith('c') and key[1:].isdigit()

        names = sorted(
            k for k in ctx.float_names if k in ctx.inputs and (k.startswith(('p', 'm', 'buf')) or result(k))
        )[:64]
        if not any(result(k) for k in names):
            return ()
        finite, zero = [], []
        for key in names:
            w = ctx.float_names[key]
            if result(key):
                a, b = 1, 0
            elif key.startswith('buf'):
                root = ctx.buffers.offsets['addr_' + key][0]
                a, b = 1 + ctx.params[root][0] % 32, 0
            else:
                a = b = 0.25
            finite.append(f'(= {key} (_ bv{bits(a, w)} {w}))')
            zero.append(f'(= {key} (_ bv{bits(b, w)} {w}))')
        for terms in (finite, zero):
            terms.append('(= ordinal (_ bv0 32))')
        return finite, zero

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
        cases = (
            *self.call_cases(ctx),
            self.later_step(ctx),
            self.alternating(ctx),
            finite,
            exceptional,
            zero,
        )
        split_cases(ctx, cases)

    def emit(self, ctx, op, width, a, b=None):
        if op == 'is_nan':
            return nan_word(a, width)
        if op == 'is_finite':
            return finite_word(a, width)
        if op in ('==', '!='):
            equal = equal_words(a, b, width)
            return equal if op == '==' else f'(not {equal})'
        if op in ('<', '<=', '>', '>='):
            return ordered_words(op, a, b, width)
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


def finish_points(ctx, after_entry):
    """Choose one proof strategy before solving any of the claims."""
    points = ctx.points
    if points is None and not ctx.steps:
        # A summary can permit both signs. The quotient may distinguish
        # them. Cover the two cases and the complement for inactive guards.
        if ctx.zero_cases and ctx.quotients:
            ctx.lines.append('; aid: scalar quotients')
            split_cases(ctx, ([case] for case in ctx.zero_cases))
            return
        scalar_quotients(ctx)
        return
    detailed = points is not None and bool(points.known)
    body = ctx.lines[after_entry:]
    costly = any('(fp.div ' in line or '(fp.sqrt ' in line for line in body)
    # A scalar invariant may still have an FP guard after erasing numerical laws.
    guarded = (
        bool(ctx.steps)
        and not detailed
        and (
            costly
            or (
                any('(fp.mul ' in line for line in body)
                and (ctx.early_finite or any('(fp.isInfinite ' in line for line in body))
            )
        )
    )
    # A direct prefix benefits from the incremental context for grouped errors.
    if costly or (detailed and points.addresses):
        try:
            scope_premises(ctx.lines, after_entry, ctx.count)
        except ValueError as exc:
            ctx.proc.name.fail('E74', str(exc))
    if guarded:
        ctx.lines.append('; aid: guarded FP loop')
        hints = Pointwise()
        hints.seed = hints.initial_words(ctx)
        hints.partition(ctx)
    elif detailed:
        points.partition(ctx)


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
