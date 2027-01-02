"""Recompute the Core graph invariants without importing the checker or LLVM.

Only forward Jump edges may converge. A join keeps dominating scalar references,
and must account for the exact value staged on each live edge.
"""
from __future__ import annotations

from dataclasses import dataclass, field, replace
import re
from typing import TYPE_CHECKING
import signedmath as sm
import floatmath as fm
import casts
from syntax import has_fp_type

from flow import Branch, Change, Checked, Compute, Finish, Graph, Jump, LoanRef, Phi, ScalarPhi, Ref, Slice, Stage, Store
from flowshape import InvalidGraph, Representation, require
from flow import Walk, Repeat, Step, SumLimits
from syntax import MAX_DEPTH, MAX_STEPS
from ownership import Rights
from syntax import MAX_CALL_DEPTH, MAX_CALLS, AidError, Domain, Procedure, Token

if TYPE_CHECKING:
    from postcheck import VerifiedPostconditions

SSA_NAME = re.compile('t[1-9][0-9]*')
BLOCK_NAME = re.compile('b[1-9][0-9]*')
INTEGERS = (32, 64)
SCALARS = (1, *INTEGERS)
COMPARISONS = {'==', '!=', '<', '>', '<=', '>='}


def full(width, domain=None):
    if sm.signed(domain):
        return -(1 << (width - 1)), (1 << (width - 1)) - 1
    return 0, (1 << width) - 1


def signed_division(divide, x, y, ty, excluded, checked):
    """Split the divisor at zero, derive extrema on each nonempty half."""
    low, high = full(ty.width, ty)
    if not checked:
        require(y[1] < 0 or y[0] > 0 or excluded & sm.ZERO, 'unproven nonzero signed divisor')
        require(x[0] > low or y[0] > -1 or y[1] < -1 or excluded & sm.NEG_ONE,
                'signed minimum divided by -1')
    left = min(y[1], -2 if excluded & sm.NEG_ONE else -1)
    right = max(y[0], 1)
    ends = set()
    if y[0] <= left:
        ends.update((y[0], left))
    if right <= y[1]:
        ends.update((right, y[1]))
    if not ends:
        return low, high

    def trunc(n, d):
        q = n // d
        return q + int(n * d < 0 and n != q * d)

    if divide:
        values = [min(trunc(n, d), high) for n in x for d in ends]
        return min(values), max(values)
    if len(ends) == 1 and x[0] == x[1] and not (x[0] == low and -1 in ends):
        divisor, = ends
        r = x[0] - trunc(x[0], divisor) * divisor
        return r, r
    bound = max(abs(n) for n in ends) - 1
    return -min(max(0, -x[0]), bound), min(max(0, x[1]), bound)


def signed_operation(inst, bounds, frame):
    op, args, result = inst.op, inst.args, inst.result
    word = args[0]
    require(len(args) == (1 if op == 'neg' else 2) and inst.resource is None and not inst.spans,
            'invalid signed instruction')
    require(all(v.domain == word.domain and v.width == word.width for v in args),
            'inconsistent signed operand types')
    if op in COMPARISONS:
        require(result.width == 1 and result.domain is None, 'invalid signed comparison')
        return 0, 1
    require(result.width == word.width and result.domain == word.domain, 'wrong signed result type')
    a, b = bounds[0]
    if op == 'neg':
        return -b, -a
    c, d = bounds[1]
    if op == '+':
        return a + c, b + d
    if op == '-':
        return frame.difference(*args)
    if op == '*':
        products = [x * y for x in (a, b) for y in (c, d)]
        return min(products), max(products)
    if op in ('/', '%'):
        return signed_division(op == '/', (a, b), (c, d), word.domain, frame.excluded.get(args[1], 0),
                               args in frame.divisions)
    if op in ('<<', '>>'):
        require(0 <= c and d < word.width, 'unproven signed shift')
        if op == '>>':
            return a // (1 << (d if a >= 0 else c)), b // (1 << (c if b >= 0 else d))
    if op == '&' and max(a, c) >= 0:
        return 0, min(hi for lo, hi in bounds if lo >= 0)
    require(op in ('+%', '-%', '*%', '<<', '&', '|', '^'), 'invalid signed operation')
    return full(word.width, word.domain)


def division_bounds(divide, dividend, divisor, width):
    """Independent interval projection, called only on the nonzero edge."""
    low, high = dividend
    start, stop = divisor
    if stop == 0:
        return full(width)
    start = max(start, 1)
    if divide:
        return low // stop, high // start
    if high < start:
        return dividend
    if start == stop:
        small, r0 = divmod(low, stop)
        large, r1 = divmod(high, stop)
        if small == large:
            return r0, r1
    return 0, min(high, stop - 1)


def shifted_bounds(a, b, c, d, width):
    """Reconstruct the projected interval using periods of the retained bits."""
    modulus = 1 << width
    if b * (1 << d) < modulus:
        return a * (1 << c), b * (1 << d)
    low, high = modulus, 0
    for k in range(c, d + 1):
        scale = 1 << k
        period = modulus // scale
        first, x = divmod(a, period)
        last, y = divmod(b, period)
        if first != last:
            x, y = 0, period - 1
        low, high = min(low, x * scale), max(high, y * scale)
    return low, high


def check_calls(at, depth, work, limit, detail):
    if depth > MAX_CALL_DEPTH or work > limit:
        at.fail('E79', f'call tree needs {work} calls (limit {limit}) at depth {depth} (limit {MAX_CALL_DEPTH})',
                notes=detail() if detail else ())
    return depth, work


def charge_call(at: Token, used: tuple[int, int], callee: tuple[int, int], limit=MAX_CALLS, detail=None):
    """Include the call itself and the entire statically bounded subtree."""
    depth = max(used[0], callee[0] + 1)
    work = used[1] + callee[1] + 1
    return check_calls(at, depth, work, limit, detail)


def charge_steps(at, steps):
    if steps > MAX_STEPS:
        at.fail('E81', f'counted traversals exceed {MAX_STEPS} steps')
    return steps


def charge_walk(at, count, before, after, limit=MAX_CALLS, detail=None):
    depth, work = after
    work = before[1] + count * (work - before[1])
    return check_calls(at, depth, work, limit, detail)


@dataclass(frozen=True, slots=True)
class VerifiedGraph:
    """One pass over one exact definition, available to subsequent callers only."""
    procedure: Procedure
    graph: Graph
    target: str
    budget: tuple[int, int]
    proof: VerifiedPostconditions | None
    steps: int = 0
    bounds: tuple[int, int] = field(init=False)
    result_excluded: int = field(init=False)

    def __post_init__(self):
        # A caller cannot supply independent bounds or forge exclusion
        # bits by replacing a field. Derive both from the same contract.
        fn = self.procedure
        if fn.internal and fn.ensures:
            require(
                self.proof is not None and self.proof.procedure == fn.name.s,
                'missing proof of the result contract',
            )
            bounds, excluded = function_bounds(fn, with_exclusions=True)
        else:
            bounds, excluded = full(fn.result, fn.returns), 0
        object.__setattr__(self, 'bounds', bounds)
        object.__setattr__(self, 'result_excluded', excluded)


@dataclass(frozen=True, slots=True)
class Cell:
    last: Ref | None
    bounds: tuple[int, int]
    bits: tuple[int, int]
    cast: Domain | None
    excluded: int

    @staticmethod
    def joined(cells, common):
        """Join snapshots of one location, independent of edge selection."""
        head = cells[0]
        last = head.last if head.last in common else None
        low, high = head.bounds
        zero, one = head.bits
        cast, excluded = head.cast, head.excluded
        for other in cells[1:]:
            low = min(low, other.bounds[0])
            high = max(high, other.bounds[1])
            excluded &= other.excluded
            zero &= other.bits[0]
            one &= other.bits[1]
            if last != other.last:
                last = None
            if cast != other.cast:
                cast = None
        return Cell(last, (low, high), (zero, one), cast, excluded)


@dataclass(frozen=True, slots=True, eq=False)
class TestPath:
    """Persistent chain of dominating choices, shared by both successors."""

    parent: TestPath | None
    depth: int
    condition: Ref
    truth: bool

    @staticmethod
    def common(frames):
        prefix = frames[0].trail
        for frame in frames[1:]:
            edge = frame.trail
            while prefix is not edge:
                if prefix is None or edge is None:
                    return None
                if prefix.depth > edge.depth:
                    prefix = prefix.parent
                else:
                    edge = edge.parent
        return prefix

    @staticmethod
    def contradicted(end, prefix):
        """Only explicit literal tests below the split can exclude an edge."""
        while end is not prefix:
            if type(end.condition.key) is int and end.condition.key != end.truth:
                return True
            end = end.parent
        return False

    @staticmethod
    def suffix(end, prefix):
        while end is not prefix:
            yield end.condition, end.truth
            end = end.parent


@dataclass
class Frame:
    scalars: dict[Ref, tuple[int, int]]
    fields: dict[tuple[str, int], Ref]
    observed: set[tuple[str, int]]
    rights: Rights = field(default_factory=Rights)
    casts: dict[Ref, Domain] = field(default_factory=dict)
    bits: dict[Ref, tuple[int, int]] = field(default_factory=dict)
    dead: bool = False
    cells: dict[tuple[str, str, int | tuple[int, int]], Cell] = field(default_factory=dict)
    excluded: dict[Ref, int] = field(default_factory=dict)
    divisions: frozenset[tuple[Ref, Ref]] = frozenset()
    ordered: frozenset[tuple[Ref, Ref, bool]] = frozenset()
    fitted: frozenset[tuple[Ref, str]] = frozenset()
    sums: SumLimits = field(default_factory=SumLimits)
    trail: TestPath | None = None

    def fork(self):
        return Frame(
            self.scalars.copy(),
            self.fields.copy(),
            self.observed.copy(),
            self.rights.fork(),
            self.casts.copy(),
            self.bits.copy(),
            self.dead,
            self.cells.copy(),
            self.excluded.copy(),
            self.divisions,
            self.ordered,
            self.fitted,
            self.sums.fork(),
            self.trail,
        )

    def difference(self, left, right):
        a, b = self.bounds(left)
        c, d = self.bounds(right)
        if left == right or ((left, right, False) in self.ordered and (right, left, False) in self.ordered):
            return 0, 0
        minimum = a - d
        if (left, right, False) in self.ordered:
            minimum = max(minimum, int((left, right, True) in self.ordered))
        return minimum, b - c

    def retire(self, last_use: dict[str, int], position: int):
        """Forget only scalar facts with no possible downstream consumer."""
        # Stable cells can be read again under a fresh SSA key. Their last
        # definition is an implicit operand of remember(), even without a
        # later direct use. Rights, staged fields and receipts always survive.
        pinned = {cell.last for cell in self.cells.values() if cell.last is not None} if self.cells else ()
        self.scalars = {
            ref: interval for ref, interval in self.scalars.items()
            if last_use.get(ref.key, -1) > position or ref in pinned
        }
        if self.bits:
            self.bits = {ref: bits for ref, bits in self.bits.items() if ref in self.scalars}
        if self.casts:
            self.casts = {ref: cast for ref, cast in self.casts.items() if ref in self.scalars}
        if self.excluded:
            self.excluded = {ref: v for ref, v in self.excluded.items() if ref in self.scalars}
        if self.divisions:
            self.divisions = frozenset(pair for pair in self.divisions if all(v in self.scalars for v in pair))
        if self.ordered:
            self.ordered = frozenset(p for p in self.ordered if p[0] in self.scalars and p[1] in self.scalars)
        if self.fitted:
            self.fitted = frozenset(
                (r, k) for r, k in self.fitted if type(r.key) is int or r in self.scalars
            )
        if self.sums.rows:
            self.sums.rows = {k: v for k, v in self.sums.rows.items() if k in self.scalars}

    def invalidate(self, resource, alias=None, members=None, span=None):
        def untouched(index):
            if span is not None:
                require(type(index) is tuple, 'expected a record row and member')
                row, index = index
                if row < span[0] or row >= span[1]:
                    return True
            return members is not None and index not in members

        self.cells = {
            key: data
            for key, data in self.cells.items()
            if key[0] != resource or (alias is not None and key[1] != alias) or untouched(key[2])
        }

    def read(self, inst):
        index = inst.args[0].key
        if type(index) is not int:
            return
        if inst.op == 'row_field':
            index = (index, inst.args[1].key)
        key = inst.resource, inst.token.s, index
        value = inst.result
        cell = self.cells.get(key)
        if cell:
            self.scalars[value] = cell.bounds
            self.bits[value] = cell.bits
            if cell.cast:
                self.casts[value] = cell.cast
            if cell.excluded:
                self.excluded[value] = cell.excluded
        self.cells[key] = self.snapshot(value)

    def division_exclusions(self, ref, bounds):
        # A signed operand can rule out a bad divisor by either its current
        # bounds or an earlier test. Check each predecessor before widening.
        holes = self.excluded.get(ref, 0)
        if sm.signed(ref.domain):
            low, high = bounds
            if high < 0 or low > 0:
                holes |= sm.ZERO
            if high < -1 or low >= 0:
                holes |= sm.NEG_ONE
        return holes

    def snapshot(self, ref):
        bounds = self.bounds(ref)
        return Cell(ref, bounds, self.bits.get(ref, (0, 0)), self.casts.get(ref),
                    self.division_exclusions(ref, bounds))

    def remember(self, comparison=None):
        # A condition on a definition from before a store, transfer or end of
        # borrow cannot update the facts of a newly read cell.
        if not self.cells:
            return
        pair = (
            comparison is not None
            and comparison.op in COMPARISONS
            and all(type(ref.key) is str for ref in comparison.args)
        )
        for key, cell in self.cells.items():
            if cell.last is None:
                continue
            if pair and cell.last in comparison.args:
                # The projection of a two-word comparison belongs to the
                # evaluated SSA operands. Both source checkers project it
                # onto scalar bindings only. Preserve the prior cell facts
                # but do not publish the projection on later fresh loads.
                self.cells[key] = replace(cell, last=None)
            else:
                self.cells[key] = self.snapshot(cell.last)

    def bounds(self, ref):
        require(isinstance(ref, Ref), 'scalar reference required')
        if type(ref.key) is int:
            lo, hi = full(ref.width, ref.domain)
            require(ref.width in SCALARS and lo <= ref.key <= hi, 'invalid constant')
            require(
                not ref.domain or (ref.domain.width == ref.width and ref.domain.label(ref.key)),
                'invalid enum literal',
            )
            return ref.key, ref.key
        bounds = self.scalars.get(ref)
        if bounds is not None:
            return bounds
        if ref.domain is not None:
            word = Ref(ref.key, ref.width)
            if self.casts.get(word) != ref.domain:
                raise InvalidGraph(f'unproven type for value {ref}')
            bounds = self.scalars.get(word)
            if bounds is not None:
                return bounds
        raise InvalidGraph(f'undefined or incorrectly typed value {ref}')

    def inherit(self, target, pairs):
        """Only agreeing evidence on possible incoming edges survives a phi."""
        selected = [(frame, ref) for frame, ref in pairs if not frame.dead] or pairs
        candidates = [frame.casts.get(ref) for frame, ref in selected]
        if candidates[0] and all(c == candidates[0] for c in candidates):
            self.casts[target] = candidates[0]
        zeros = ones = (1 << target.width) - 1
        excluded = sm.ZERO | sm.NEG_ONE
        # Start with the two opposite extrema for the incoming hull.
        high, low = full(target.width, target.domain)
        for frame, ref in selected:
            bounds = frame.bounds(ref)
            low, high = min(low, bounds[0]), max(high, bounds[1])
            excluded &= frame.division_exclusions(ref, bounds)
            z, o = frame.bits.get(ref, (0, 0))
            zeros &= z
            ones &= o
        if zeros or ones:
            self.bits[target] = zeros, ones
        if excluded:
            self.excluded[target] = excluded
        return low, high


def refine_bits(frame, producer, op, k):
    """Reconstruct masked equality directly from verified SSA producers."""
    if producer is None or producer.result.domain is not None:
        return
    if producer.op == '&':
        left, right = producer.args
        if type(left.key) is int:
            left, right = right, left
        if type(right.key) is not int:
            return
        mask = right.key
    elif producer.op == 'bits':
        (left,) = producer.args
        ((start, width),) = producer.spans
        mask = (2**width - 1) << start
        k *= 2**start
    else:
        return
    if type(left.key) is not str:
        return
    if k == 0:
        op = {'<=': '==', '>': '!='}.get(op, op)
    if op == '!=' and mask and not (mask & (mask - 1)) and k in (0, mask):
        k = mask - k
    elif op != '==':
        return
    zero, one = frame.bits.get(left, (0, 0))
    one |= k
    zero |= mask & ~k
    a, b = frame.bounds(left)
    limits = max(a, one), min(b, (2**left.width - 1) ^ zero)
    if (k | mask) != mask or zero & one or limits[0] > limits[1]:
        frame.dead = True
        return
    frame.bits[left] = zero, one
    frame.scalars[left] = limits


def refine_interval(frame, ref, first, last, inside):
    """Intersect the actual SSA word with one interval or its two outer pieces."""
    if type(ref.key) is not str or ref.width not in INTEGERS or ref.domain and not sm.signed(ref.domain):
        return
    floor, ceiling = full(ref.width, ref.domain)
    if not floor <= first <= last <= ceiling:
        return  # Invalid contracts are diagnosed by the contract type checker.
    low, high = frame.bounds(ref)
    pieces = ((first, last),) if inside else ((floor, first - 1), (last + 1, ceiling))
    possible = [(max(a, low), min(b, high)) for a, b in pieces if max(a, low) <= min(b, high)]
    if not possible:
        frame.dead = True
        return
    frame.scalars[ref] = possible[0][0], possible[-1][1]
    if not inside and sm.signed(ref.domain):
        bits = frame.excluded.get(ref, 0)
        if first <= 0 <= last:
            bits |= sm.ZERO
        if first <= -1 <= last:
            bits |= sm.NEG_ONE
        if bits:
            frame.excluded[ref] = bits


def pattern_origin(frame, ref, producers):
    """Recover the operand from a verified bind, never from a name alone."""
    origin = producers.get(ref) if producers else None
    if origin and origin.op == 'bind' and origin.token.s.startswith('$when'):
        source, = origin.args
        definition = producers.get(source)
        if definition and definition.op not in ('bind', 'limit', 'to_int'):
            return ref
        if source in frame.scalars:
            return source
        if source.domain and frame.casts.get(Ref(source.key, source.width)) == source.domain:
            return source
    return ref


def refine_alternatives(frame, root, truth, producers, uses=None):
    """Recover a union only from tests on the exact same SSA operand."""
    pending = [root.result]
    seen = set()
    word = None
    intervals = []
    while pending:
        result = pending.pop()
        if result in seen:
            continue
        seen.add(result)
        test = producers.get(result)
        if test is None:
            return
        if test.op == 'either':
            pending.extend(test.args)
            continue
        if test.op == 'in':
            ref, start, end = test.args
        elif test.op == '==':
            ref, start = test.args
            if type(start.key) is not int:
                return
            end = start
        else:
            return
        if type(ref.key) is not str or word is not None and word != ref:
            return
        word = ref
        intervals.append((start.key, end.key))
    if word is None or fm.real(word.domain):
        return
    word = pattern_origin(frame, word, producers)
    if uses is not None and (root.result, word) not in uses:
        return
    lo, hi = frame.bounds(word)
    if word not in frame.scalars:
        # A checked nominal view can refer to an underlying integer SSA word.
        word = Ref(word.key, word.width)
    if truth:
        matches = [(a, b) for a, b in intervals if a <= hi and b >= lo]
        if not matches:
            frame.dead = True
            return
        lo = max(lo, min(a for a, _ in matches))
        hi = min(hi, max(b for _, b in matches))
    else:
        intervals.sort()
        for a, b in intervals:
            if a <= lo <= b:
                lo = b + 1
        for a, b in reversed(intervals):
            if a <= hi <= b:
                hi = a - 1
        if lo > hi:
            frame.dead = True
            return
    frame.scalars[word] = lo, hi
    if sm.signed(word.domain):
        for k, flag in ((0, sm.ZERO), (-1, sm.NEG_ONE)):
            if any(a <= k <= b for a, b in intervals) != truth:
                frame.excluded[word] = frame.excluded.get(word, 0) | flag


def refine(frame, comparison, truth, producers=None):
    """Apply a comparison to its edge using independent interval intersection."""
    if comparison is not None and comparison.op == 'either' and producers is not None:
        refine_alternatives(frame, comparison, truth, producers)
        return
    if comparison is not None and comparison.op in ('in', '!in'):
        subject, lo, hi = comparison.args
        subject = pattern_origin(frame, subject, producers)
        refine_interval(frame, subject, lo.key, hi.key, truth == (comparison.op == 'in'))
        return
    if comparison is not None and comparison.op in casts.TESTS:
        if truth:
            frame.fitted |= {(comparison.args[0], comparison.op[5:])}
        return
    if comparison is not None and comparison.op in ('is', '!is'):
        (ref,) = comparison.args
        d = comparison.tested
        if type(ref.key) is str and ref.domain is None and ref.width == d.width:
            if truth == (comparison.op == 'is'):
                frame.casts[ref] = d
            elif frame.casts.get(ref) == d:
                frame.dead = True
        return
    if comparison is not None and comparison.op == 'bounded_pow2':
        if truth:
            var, maximum = comparison.args
            lo, hi = frame.bounds(var)
            clipped = max(1, lo), min(maximum.key, hi)
            if clipped[0] <= clipped[1]:
                frame.scalars[var] = clipped
        return
    if comparison is None or comparison.op not in COMPARISONS:
        return
    var, bound = comparison.args
    if fm.real(var.domain) or fm.real(bound.domain):
        return
    op = comparison.op
    if type(var.key) is int:
        var, bound = bound, var
        op = op.translate(str.maketrans('<>', '><'))
    if type(var.key) is int:
        return
    if type(bound.key) is int:
        var = pattern_origin(frame, var, producers)
    if not truth:
        op = {'==': '!=', '!=': '==', '>': '<=', '<=': '>', '>=': '<', '<': '>='}[op]
    if type(bound.key) is not int:
        # Reconstruct the interval projection independently from the SSA
        # definitions actually compared on this edge. Never consult the AST.
        if var.domain != bound.domain or var.domain is not None and not sm.signed(var.domain):
            return
        if var == bound:
            # One integer definition cannot differ from itself. Never
            # overwrite its bounds with one of two contradictory projections.
            frame.dead |= op not in ('==', '<=', '>=')
            return
        (a, b), (c, d) = frame.bounds(var), frame.bounds(bound)
        if op in ('>', '>='):
            var, bound = bound, var
            a, b, c, d = c, d, a, b
            op = '<' if op == '>' else '<='
        if producers and op in ('<', '<=', '==') and var.domain is None:
            # Recover the *actual* subtraction in the verified CFG. A
            # modular difference, another origin or another comparison
            # cannot establish this bound.
            pairs = ((var, bound), (bound, var)) if op == '==' else ((var, bound),)
            for length, remaining in pairs:
                sub = producers.get(remaining)
                if sub is not None and sub.op == '-':
                    capacity, base = sub.args
                    if (type(capacity.key) is int and type(base.key) is str
                            and capacity.domain is None and base.domain is None):
                        frame.sums.learn(length, base, capacity.key - int(op == '<'))
        if op in ('<', '<='):
            strict = int(op == '<')
            frame.ordered |= {(bound, var, False), (bound, var, bool(strict))}
            vl, vr, bl, br = a, min(b, d - strict), max(c, a + strict), d
        elif op == '==':
            frame.ordered |= {(var, bound, False), (bound, var, False)}
            vl = bl = max(a, c)
            vr = br = min(b, d)
        else:
            vl, vr = a + int(a == c == d), b - int(b == c == d)
            bl, br = c + int(c == a == b), d - int(d == a == b)
        for ref, low, high in ((var, vl, vr), (bound, bl, br)):
            if low <= high:
                frame.scalars[ref] = low, high
            else:
                frame.dead = True
        return
    old = frame.bounds(var)
    k = bound.key
    if producers is not None:
        refine_bits(frame, producers.get(var), op, k)
    candidates = {
        '==': (k, k),
        '!=': (old[0] + (old[0] == k), old[1] - (old[1] == k)),
        '<': (old[0], k - 1),
        '<=': (old[0], k),
        '>': (k + 1, old[1]),
        '>=': (k, old[1]),
    }
    low, high = candidates[op]
    clipped = max(low, old[0]), min(high, old[1])
    if clipped[0] <= clipped[1]:
        if sm.signed(var.domain) and op == '!=' and k in (0, -1):
            frame.excluded[var] = frame.excluded.get(var, 0) | (sm.ZERO if k == 0 else sm.NEG_ONE)
        # A proven nominal view can share a raw SSA word. Do not fabricate
        # a new definition when intersecting the view's bounds.
        if var in frame.scalars:
            frame.scalars[var] = clipped
        else:
            frame.scalars[Ref(var.key, var.width)] = clipped
    else:
        frame.dead = True


def function_bounds(fn, *, with_exclusions=False):
    """Only direct conjuncts of a proved result contract restrict a call result."""
    ref = Ref('return', fn.result, fn.returns)
    frame = Frame({ref: full(fn.result, fn.returns)}, {}, set())
    clauses = list(reversed(fn.ensures))
    while clauses:
        clause = clauses.pop()
        if clause.op == '&&':
            clauses.extend(reversed(clause.args))
            continue
        if clause.op in ('in', '!in'):
            value, lo, hi = clause.args
            if value.op == 'result':
                refine_interval(frame, ref, lo, hi, clause.op == 'in')
            continue
        if clause.op not in COMPARISONS:
            continue
        args = []
        for node in clause.args:
            if node.op == 'result':
                args.append(ref)
            elif node.op == 'lit':
                args.append(Ref(node.args[0], fn.result))
            elif node.op == 'const':
                args.append(Ref(node.args[0].value, fn.result, fn.returns))
        if len(args) == 2 and ref in args:
            refine(frame, Compute(clause.t, clause.op, Ref('comparison', 1), tuple(args)), True)
    bounds = frame.bounds(ref)
    return (bounds, frame.excluded.get(ref, 0)) if with_exclusions else bounds


def refine_inputs(entry, inputs, requires):
    """Only direct conjuncts about SSA words can constrain function entry.

    The contract checker still checks every expression, including ill-typed
    uses of a loan as a scalar. A resource never has a parameter Ref.
    """
    pending = list(reversed(requires))
    condition = Ref('condition', 1)
    while pending:
        clause = pending.pop()
        if clause.op == '&&':
            pending.extend(reversed(clause.args))
        elif clause.op in ('in', '!in'):
            value, lo, hi = clause.args
            if value.op == 'name' and value.t.s in inputs:
                refine_interval(entry, inputs[value.t.s], lo, hi, clause.op == 'in')
        elif clause.op == 'is':
            arg, domain = clause.args
            if arg.op == 'name' and arg.t.s in inputs:
                test = Compute(clause.t, 'is', condition, (inputs[arg.t.s],), tested=domain)
                refine(entry, test, True)
        elif clause.op in COMPARISONS:
            pair = []
            for arg in clause.args:
                if arg.op == 'name' and arg.t.s in inputs:
                    pair.append(inputs[arg.t.s])
                elif arg.op == 'lit':
                    pair.append(Ref(arg.args[0], 64))
                elif arg.op == 'const':
                    (c,) = arg.args
                    pair.append(Ref(c.value, c.width, c.domain))
            if len(pair) == 2 and (pair[0].width == pair[1].width or any(type(x.key) is int for x in pair)):
                refine(entry, Compute(clause.t, clause.op, condition, tuple(pair)), True)


def refine_edits(frame, proc, clauses, actuals=None):
    """Reconstruct cell bounds from the verified signature and the CFG arguments."""
    if not proc.effectful:
        return
    places = {}
    for i, (name, ty) in enumerate(proc.params):
        if ty.mode == 'edit':
            ref = actuals[i] if actuals is not None else LoanRef(name, name.s, True)
            places[name.s] = ref, ty

    def constant(node):
        if node.op == 'lit':
            return node.args[0]
        if node.op == 'const':
            return node.args[0].value
        return None

    pending = list(reversed(clauses))
    while pending:
        predicate = pending.pop()
        if predicate.op == '&&':
            pending.extend(reversed(predicate.args))
            continue
        interval = predicate.op in ('in', '!in')
        if interval:
            load, first, k = predicate.args
            if first < 0:
                continue
        elif predicate.op in COMPARISONS:
            left, right = predicate.args
            reverse = constant(left) is not None
            load, k = (right, constant(left)) if reverse else (left, constant(right))
        else:
            continue
        if k is None or load.t.s not in places:
            continue
        actual, ty = places[load.t.s]
        if load.op == 'member':
            index = load.args[0]
        elif load.op in ('index', 'row_field'):
            index = constant(load.args[0])
        else:
            continue
        if index is None or not 0 <= index < ty.size:
            continue
        cell = (index, load.args[1]) if load.op == 'row_field' else index
        field = ty.record.fields[cell[1]] if isinstance(cell, tuple) else ty.element(index)
        if field.domain or not 0 <= k < 1 << field.width:
            continue
        if actual.row is not None:
            if type(actual.row.key) is not int:
                continue
            cell = (actual.row.key, cell)
        key = actual.resource, actual.token.s, cell
        item = Ref('cell', field.width)
        initial = frame.cells[key].bounds if key in frame.cells else full(field.width)
        temp = Frame({item: initial}, {}, set())
        if interval:
            refine_interval(temp, item, first, k, predicate.op == 'in')
        else:
            operands = item, Ref(k, field.width)
            test = Compute(
                predicate.t, predicate.op, Ref('test', 1), operands[::-1] if reverse else operands
            )
            refine(temp, test, True)
        frame.cells[key] = Cell(None, temp.bounds(item), (0, 0), None, 0)


def last_scalar_uses(graph: Graph) -> dict[str, int] | None:
    """Conservative last use by block in a forward-only graph.

    A nominal view and its word share one SSA key. A phi uses each
    incoming value only on its predecessor edge. Refinement inspects the operands
    of earlier comparisons and masks, so extend those lifetimes transitively.
    """
    if not any(isinstance(block.end, Jump) for block in graph.blocks):
        return None
    positions = {block.label: i for i, block in enumerate(graph.blocks)}
    last = {}

    def touch(ref, until):
        if type(ref) is Ref and type(ref.key) is str and last.get(ref.key, -1) < until:
            last[ref.key] = until

    predicates = COMPARISONS | {'!', 'is', '!is', 'in', '!in', 'either', 'bounded_pow2', '&', 'bits'}
    for i in range(len(graph.blocks) - 1, -1, -1):
        block = graph.blocks[i]
        end = block.end
        if isinstance(end, (Repeat,Step)):
            for value in end.updated:
                touch(value, i)
        elif isinstance(end, Branch):
            touch(end.condition, i)
            for _, word in end.proof_uses:
                touch(word, i)
        elif isinstance(end, Checked):
            touch(end.left, i)
            touch(end.right, i)
        elif isinstance(end, Finish):
            touch(end.result, i)
        for inst in reversed(block.instructions):
            if isinstance(inst, Walk):
                touch(inst.count, i)
                for _, ref in inst.captures:
                    touch(ref, i)
                for _, start, _ in inst.carried:
                    touch(start, i)
            elif isinstance(inst, Compute):
                capture = inst.op == 'bind' and inst.token.s.startswith('$when')
                predicate = capture or inst.op in predicates or (inst.op == 'bind' and inst.result.width == 1)
                until = max(i, last.get(inst.result.key, i)) if predicate else i
                for operand in inst.args:
                    touch(operand.row if type(operand) is LoanRef else operand, until)
            elif isinstance(inst, (Phi, ScalarPhi)):
                for predecessor, operand in inst.incoming:
                    # Preserve the input in the saved edge frame. Other arms
                    # do not need to carry it all the way to the join.
                    touch(operand, positions.get(predecessor, i) + 1)
            elif isinstance(inst, (Store, Stage)):
                touch(inst.value, i)
                if isinstance(inst,Store):
                    touch(inst.row, i)
            elif isinstance(inst, Slice):
                touch(inst.offset, i)
    return last


class Verifier:
    def __init__(self, proc: Procedure, target: str, functions=None):
        require(target in ('aarch64', 'riscv64', 'x86_64', 'wasm32'), 'unknown target')
        self.shape = Representation()
        self.shape.signature(proc)
        self.proc = proc
        self.target = target
        self.functions = functions or {}
        self.called = {}
        self.budget = (0, 0)
        self.steps = 0
        self.walks = {}
        self.walk_exits = {}
        self.nesting = {'entry': ()}
        require(not proc.requires or proc.internal, 'unverified external caller')
        require(not proc.compute or all(t.kind in ('int', 'view') for _,t in proc.params),
                'compute profile with protocol resources')
        require(proc.fp or (not fm.real(proc.returns) and not any(has_fp_type(t) for _, t in proc.params)),
                'floating signature outside FP profile')
        require(not proc.fp or all(t.kind in ('int', 'view') for _,t in proc.params),
                'FP profile with protocol resources')
        self.resources = {}
        self.linear = []
        self.effects = {}
        self.keys = set()
        self.producers = {}
        self.implications = {}
        self.resolved_flags = {}
        entry = Frame({}, {}, set())
        self.incoming = {'entry': {'': entry}}
        self.joins = set()
        self.labels = {'entry'}
        names = set()
        inputs = {}
        for i, (name, ty) in enumerate(proc.params):
            require(name.s not in names, 'duplicate parameter')
            require(
                not proc.internal or ty.kind == 'int'
                or ty.kind == 'view' and (ty.mode == 'loan' or proc.effectful and ty.mode == 'edit'),
                'invalid internal resource',
            )
            names.add(name.s)
            if ty.kind == 'int':
                key = f'p{i}'
                ref = Ref(key, ty.width, ty.domain)
                entry.scalars[ref] = full(ty.width, ty.domain)
                if proc.requires:
                    inputs[name.s] = ref
                self.keys.add(key)
            else:
                require(ty.kind in ('slot', 'receipt', 'view', 'signal'),
                        'invalid resource parameter')
                require(target != 'wasm32' or ty.kind == 'view', 'atomic resource on wasm32')
                self.resources[name.s] = ty
                if ty.kind in ('slot', 'receipt'):
                    self.linear.append(name.s)
        if proc.requires:
            refine_inputs(entry, inputs, proc.requires)
            refine_edits(entry, proc, proc.requires)
        require(len(self.linear) <= 1 or proc.order is not None, 'missing resolution order')
        if proc.order is not None:
            order = [t.s for t in proc.order]
            require(order and sorted(order) == sorted(self.linear), 'invalid resolution order')
            self.linear = order
        kinds = {'read': {'view', 'receipt'}, 'acquire': {'signal'},'write':{'view'},
                 'publish': {'slot'}, 'consume': {'receipt'}}
        for effect, name, code in proc.effects:
            require(name.s in self.resources and self.resources[name.s].kind in kinds.get(effect.s, ()),
                    'effect does not match resource')
            key = effect.s, name.s
            require(effect.s!='write' or self.resources[name.s].writable,'invalid write effect')
            require(key not in self.effects, 'duplicate effect')
            if effect.s in ('publish', 'consume'):
                lo, hi = full(proc.result, proc.returns)
                require(type(code) is int and lo <= code <= hi, 'invalid success code')
                require(not proc.returns or proc.returns.label(code), 'unknown success variant')
            else:
                require(code is None, 'unexpected status for read effect')
            self.effects[key] = code
        for name, ty in self.resources.items():
            if ty.block and ty.writable:
                require(('write',name) in self.effects, 'missing exclusive block effect')
        for alias, (root, ty) in proc.slices.items():
            base = self.resources.get(root)
            require(alias not in names and alias not in proc.aliases and base is not None
                    and base.kind == ty.kind == 'view' and (not base.record or base.block)
                    and ty.mode in ('loan', 'edit') and (not ty.writable or base.writable)
                    and not ty.buffer and ty.size <= base.size and ty.width == base.width and ty.block == base.block
                    and ty.record == base.record and ty.domain == base.domain,
                    'invalid derived view')
            self.resources[alias] = ty
            names.add(alias)
            if ('read', root) in self.effects:
                self.effects['read', alias] = None
            if ty.writable and ('write', root) in self.effects:
                self.effects['write', alias] = None
            require(('write' if ty.writable else 'read', alias) in self.effects, 'missing slice effect')
        require(all(alias not in names and root in self.resources and self.resources[root].kind!='signal'
                    for alias,root in proc.aliases.items()),'invalid resource alias')
        for name in self.linear:
            op = 'publish' if self.resources[name].kind == 'slot' else 'consume'
            require((op, name) in self.effects, 'linear resource without terminal contract')

    def define(self, frame, ref, bounds):
        require(self.proc.fp or not fm.real(ref.domain), 'floating definition outside FP profile')
        require(not ref.domain or ref.domain.width == ref.width, 'invalid scalar domain')
        require(type(ref.key) is str and SSA_NAME.fullmatch(ref.key)
                and ref.key not in self.keys, 'duplicate or invalid scalar definition')
        low, high = full(ref.width, ref.domain)
        if ref.width not in (1, 32, 64) or not low <= bounds[0] <= bounds[1] <= high:
            raise InvalidGraph(f'result {bounds} outside {ref.width} bits')
        self.keys.add(ref.key)
        frame.scalars[ref] = bounds

    def edge(self, label, frame, *, jump=False):
        require(type(label) is str and BLOCK_NAME.fullmatch(label)
                and (label not in self.labels or
                     (jump and label in self.joins and label in self.incoming)),
                'invalid label, join or cycle')
        if label not in self.labels:
            self.labels.add(label)
            self.incoming[label] = {}
            if jump:
                self.joins.add(label)
        require(self.current not in self.incoming[label], 'duplicate predecessor')
        pending = tuple(self.walks)
        if self.walk_exits.get(self.current) == label:
            pending = pending[:-1]
        require(self.nesting.setdefault(label, pending) == pending,
                'edge crosses a counted region')
        if self.last_use is not None:
            frame.retire(self.last_use, self.position)
        self.incoming[label][self.current] = frame

    def enter(self, block, edges):
        """Only identical field sets can join. Phi inputs are checked on their own edges."""
        frames = list(edges.values())
        first = frames[0]
        if len(frames) == 1:
            return first, 0
        require(all(f.fields.keys() == first.fields.keys() for f in frames),
                'incompatible staged fields at join')
        common = set(first.scalars).intersection(*(f.scalars for f in frames[1:]))
        merged = Frame({}, {}, set.intersection(*(f.observed for f in frames)))
        possible = [f for f in frames if not f.dead]
        if self.track_flags:
            # A shortcut may end in another shortcut before the final phi.
            # Retain dominators on all literal-compatible paths to that join.
            # The phi itself still needs the original prefix, so its unique
            # remaining input can justify the tests between the two prefixes.
            prefix = TestPath.common(frames)
            excluded_edges = set()
            if len(possible) < len(frames):
                excluded_edges = {label for label, edge in edges.items()
                                  if edge.dead and TestPath.contradicted(edge.trail, prefix)}
            merged.trail = prefix
            eligible = frames
            if excluded_edges and len(excluded_edges) < len(edges):
                eligible = [f for label, f in edges.items() if label not in excluded_edges]
                merged.trail = TestPath.common(eligible)
            if self.requested_tests and len(eligible) > 1:
                # Short-circuit paths can reconverge before the enclosing
                # value phi. Their last branches may differ while proving
                # the very same earlier predicate, e.g. (left || right) && b.
                base = merged.trail
                paths = (TestPath.suffix(edge.trail, base) for edge in eligible)
                for test, bit in self.common_tests(paths):
                    depth = merged.trail.depth + 1 if merged.trail else 1
                    merged.trail = TestPath(merged.trail, depth, test, bit)
        require(all(first.rights.compatible(f.rights) for f in frames[1:]), 'ownership mismatch at join')
        merged.rights=first.rights.fork()
        merged.dead = not possible
        for ref in common:
            merged.scalars[ref] = merged.inherit(ref, [(f, ref) for f in frames])
        possible = possible or frames
        merged.divisions = frozenset.intersection(*(f.divisions for f in possible))
        merged.ordered = frozenset.intersection(*(f.ordered for f in possible))
        merged.fitted = frozenset.intersection(*(f.fitted for f in possible))
        merged.sums = SumLimits.join([f.sums for f in possible])
        for key in set.intersection(*(set(f.cells) for f in possible)):
            merged.cells[key] = Cell.joined([f.cells[key] for f in possible], common)
        for i, value in first.fields.items():
            if all(f.fields[i] == value for f in frames):
                merged.fields[i] = value
        count = 0
        locals_seen=set()
        for phi in block.instructions:
            if isinstance(phi,ScalarPhi):
                require(phi.name not in locals_seen and phi.result.width in SCALARS,
                        'invalid scalar phi')
                locals_seen.add(phi.name)
                require(len(phi.incoming)==len(edges) and {k for k,_ in phi.incoming}==edges.keys(),
                        'incorrect scalar phi predecessors')
                pairs = []
                for label,ref in phi.incoming:
                    require((ref.width,ref.domain)==(phi.result.width,phi.result.domain),
                            'wrong scalar phi type')
                    edges[label].bounds(ref)
                    pairs.append((edges[label], ref))
                self.define(merged, phi.result, merged.inherit(phi.result, pairs))
                if phi.result.width == 1:
                    if excluded_edges:
                        pairs = [(edges[label], ref) for label, ref in phi.incoming if label not in excluded_edges]
                    self.boolean_phi(phi.result, pairs, prefix)
                count+=1
                continue
            if not isinstance(phi, Phi):
                break
            require(phi.slot in self.linear and self.resources[phi.slot].kind == 'slot', 'wrong phi slot')
            key = phi.slot, phi.index
            require(type(phi.index) is int and key in first.fields
                    and key not in merged.fields, 'unexpected or duplicate phi field')
            require(len(phi.incoming) == len(edges) and {k for k, _ in phi.incoming} == edges.keys(),
                    'incorrect phi predecessors')
            field = self.resources[phi.slot].element(phi.index)
            require(phi.result.width == field.width and phi.result.domain == field.domain, 'wrong phi width or domain')
            bounds = []
            for label, ref in phi.incoming:
                edge = edges[label]
                require(ref == edge.fields[key], 'phi differs from staged value on edge')
                bounds.append(edge.bounds(ref))
            self.define(merged, phi.result, (min(b[0] for b in bounds), max(b[1] for b in bounds)))
            merged.fields[key] = phi.result
            count += 1
        require(merged.fields.keys() == first.fields.keys(), 'missing phi for staged field')
        return merged, count

    def operation(self, frame, inst: Compute):
        op, args, w = inst.op, inst.args, inst.result.width
        require(w in (1, 32, 64), 'invalid output type')
        bounds = [frame.bounds(a) for a in args if op!='call' or not isinstance(a,LoanRef)]
        if not self.proc.fp:
            require(not any(fm.real(a.domain) for a in args if isinstance(a,Ref)), 'floating operand outside FP profile')
        if op == 'to_int' or op in casts.TESTS:
            require(
                len(args) == 1
                and args[0].width in INTEGERS
                and (not args[0].domain or sm.signed(args[0].domain) or fm.real(args[0].domain))
                and not (inst.spans or inst.tested or inst.resource),
                'invalid conversion source',
            )
            if op in casts.TESTS:
                require(w == 1 and inst.result.domain is None, 'invalid fit flag')
                return 0, 1
            domain = inst.result.domain
            require(
                w in INTEGERS and (domain is None or sm.signed(domain)), 'invalid conversion destination'
            )
            x = args[0]
            key = casts.target(w, domain)
            lo, hi = full(w, domain)
            guarded = (x, key) in frame.fitted
            if fm.real(x.domain):
                if guarded:
                    return lo, hi
                require(type(x.key) is int, 'missing fit of floating operand')
                value = fm.unpack(x.key, x.width)
                require(lo - 1 < value < hi + 1, 'floating constant outside integer range')
                return int(value), int(value)
            a, b = bounds[0]
            require(guarded or lo <= a <= b <= hi, 'unproved integer conversion')
            return (max(lo, a), min(hi, b)) if a <= hi and lo <= b else (lo, hi)
        if op == 'to_float':
            require(self.proc.fp and len(args)==1 and args[0].width in INTEGERS and
                    (not args[0].domain or sm.signed(args[0].domain) or fm.real(args[0].domain))
                    and fm.real(inst.result.domain) and not (inst.spans or inst.tested or inst.resource),
                    'invalid floating conversion')
            return full(w)
        if op not in ('call','bind','index','member','row_field') and args and fm.real(args[0].domain):
            unary = op in fm.FUNCTIONS or op=='neg'
            boolean = op in fm.PREDICATES or op in COMPARISONS
            require(self.proc.fp and (unary or op in fm.OPERATORS or op in COMPARISONS)
                    and len(args)==(1 if unary else 2) and not (inst.spans or inst.tested or inst.resource),
                    'invalid floating instruction')
            require(all(r.domain == args[0].domain and r.width == args[0].width for r in args),
                    'mixed floating operands')
            expected = (1,None) if boolean else (args[0].width,args[0].domain)
            require((w,inst.result.domain)==expected, 'wrong floating result type')
            return full(w)
        require(not inst.spans or op in ('bits', 'pack'), 'unexpected field information')
        if op in ('is','!is'):
            require(len(args)==1 and inst.tested and not inst.tested.address and not sm.signed(inst.tested)
                    and not fm.real(inst.tested)
                    and args[0].domain is None
                    and w==1 and inst.result.domain is None and inst.resource is None,'invalid membership test')
            self.shape.domain(inst.tested, args[0].width)
            return 0,1
        require(inst.tested is None,'unexpected membership domain')
        if op == '!' or op in ('==', '!=') and args and args[0].width == 1:
            require(len(args) == (1 if op == '!' else 2) and inst.resource is None
                    and all(v.width == 1 and v.domain is None for v in (*args, inst.result)),
                    'invalid boolean operation')
            return (1 - bounds[0][1], 1 - bounds[0][0]) if op == '!' else (0, 1)
        if op in ('in', '!in'):
            require(
                len(args) == 3 and w == 1 and inst.result.domain is None and inst.resource is None,
                'invalid interval test',
            )
            subject, lo, hi = args
            require(
                subject.width in INTEGERS
                and (subject.domain is None or sm.signed(subject.domain))
                and all(
                    type(x.key) is int and (x.width, x.domain) == (subject.width, subject.domain)
                    for x in (lo, hi)
                )
                and lo.key <= hi.key,
                'invalid integer endpoints',
            )
            return 0, 1
        if op == 'either':
            require(len(args)==2 and all(r.width==1 and not r.domain for r in (*args,inst.result))
                    and not inst.resource,'invalid pattern connective')
            return 0,1
        if op in ('unbox','wrap'):
            require(len(args)==1 and args[0].width==w and inst.resource is None,'invalid conversion')
            d=inst.result.domain if op=='wrap' else args[0].domain
            require(d and d.value_class and (args[0].domain if op=='wrap' else inst.result.domain) is None,
                    'invalid value class conversion')
            self.shape.domain(d, w)
            if op=='unbox':
                return d.low,d.high
            require(d.low<=bounds[0][0]<=bounds[0][1]<=d.high,'unproven value class construction')
            return bounds[0]
        if op == 'call':
            callee = self.functions.get(inst.resource)
            require(type(callee) is VerifiedGraph and callee.target == self.target, 'unverified call target')
            fn = callee.procedure
            require(fn.internal and fn.name.s == inst.resource and fn.name.s != self.proc.name.s,
                    'invalid call target')
            require(not fn.effectful or not self.proc.internal or self.proc.effectful,
                    'effectful call from a pure function')
            require(len(args)==len(fn.params),'invalid call signature')
            for group in fn.workspaces:
                # Whole-group borrows cannot be reassembled out of equal
                # looking fields belonging to different allocations.
                field = args[group.first]
                require(isinstance(field,LoanRef), 'missing workspace borrow')
                root = field.resource.partition('.')[0]
                actual_group = next((item for item in self.proc.workspaces if item.name.s == root),None)
                require(actual_group is not None and actual_group.layout == group.layout
                        and (group.mode=='loan' or actual_group.mode=='edit'), 'workspace type mismatch')
                for j, member in enumerate(group.layout.fields,group.first):
                    ref = args[j]
                    require(isinstance(ref,LoanRef) and ref.row is None and ref.resource == root+'.'+member.name.s
                            and ref.token.s == ref.resource, 'workspace borrow has mixed origins')
            references = {}
            changes = []
            for r,(formal,ty) in zip(args,fn.params,strict=True):
                if ty.kind=='int':
                    require(isinstance(r,Ref) and (r.width,r.domain)==(ty.width,ty.domain),'invalid call signature')
                else:
                    require(ty.kind == 'view' and isinstance(r, LoanRef)
                            and ty.mode == ('edit' if r.mutable else 'loan')
                            and (not r.mutable or fn.effectful), 'invalid loan mode at call')
                    access = 'write' if r.mutable else 'loan'
                    span = None
                    if r.row is not None:
                        require(r.row.width in INTEGERS and r.row.domain is None, 'invalid borrowed row type')
                        lo, hi = frame.bounds(r.row)
                        span = lo, hi + 1
                    require(frame.rights.check(self.proc,r.token,r.token.s,access,span)==r.resource,
                            'invalid call borrow')
                    actual = self.resources.get(r.resource)
                    require(
                        actual is not None and actual.kind == 'view'
                        and (not r.mutable or actual.writable)
                        and actual.domain == ty.domain
                        and (actual.width, actual.record) == (ty.width, ty.record),
                        'borrowed object type mismatch',
                    )
                    if span is None:
                        require((actual.block, actual.buffer, actual.size) == (ty.block, ty.buffer, ty.size),
                                'borrowed object extent mismatch')
                    else:
                        require(actual.block and ty.record is not None and not ty.block and not ty.buffer,
                                'invalid record projection')
                        require(0 <= span[0] < span[1] <= actual.size, 'unproved record projection index')
                    for exclusive, earlier in references.get(r.resource, ()):
                        if r.mutable or exclusive:
                            require(span and earlier and (span[0] >= earlier[1] or span[1] <= earlier[0]),
                                    'overlapping mutable call arguments')
                    references.setdefault(r.resource, []).append((r.mutable, span))
                    require(('write' if r.mutable else 'read', r.resource) in self.effects,
                            'undeclared loan at call')
                    if r.mutable:
                        changes.append((r.resource, fn.write_fields.get(formal.s), span))
                    for op, param, _ in fn.effects:
                        if param.s == formal.s:
                            require((op.s, r.resource) in self.effects, 'missing callee effect')
                            if op.s == 'write' and r.resource in self.proc.write_fields:
                                allowed = self.proc.write_fields[r.resource]
                                members = fn.write_fields.get(formal.s, range(ty.cells))
                                require(all(i in allowed for i in members), 'callee exceeds record write set')
            for root, fields, span in changes:
                frame.invalidate(root, members=fields, span=span)
            refine_edits(frame, fn, fn.ensures, args)
            require((w,inst.result.domain)==(fn.result,fn.returns), 'invalid call result')
            require(self.proc.fp or not fn.fp, 'call crosses the FP profile boundary')
            require(self.proc.compute or not fn.compute, 'call crosses the compute profile boundary')
            self.called[inst.resource] = fn
            self.budget = charge_call(inst.token, self.budget, callee.budget, self.proc.call_limit)
            self.steps = charge_steps(inst.token, self.steps + callee.steps)
            if callee.result_excluded:
                require(
                    sm.signed(fn.returns) and callee.proof is not None, 'unproved signed result exclusions'
                )
                frame.excluded[inst.result] = callee.result_excluded
            return callee.bounds
        if args and sm.signed(args[0].domain) and op not in ('bind', 'raw', 'code'):
            return signed_operation(inst, bounds, frame)
        if op not in ('member', 'index', 'row_field', 'bind'):
            require(inst.result.domain is None, 'forged nominal result')
        if op in ('==', '!='):
            require(len(args) == 2 and args[0].domain == args[1].domain, 'comparison of different domains')
        elif op not in ('bind', 'code', 'raw'):
            require(all(arg.domain is None for arg in args), 'nominal operand in integer operation')
        if op in ('acquire', 'index', 'member', 'row_field'):
            name = inst.resource
            if op!='acquire':
                require(frame.rights.check(self.proc,inst.token,inst.token.s,'read')==name,'invalid read alias')
            effect = 'acquire' if op == 'acquire' else 'read'
            require((effect, name) in self.effects, 'access without declared effect')
            ty = self.resources[name]
            if op == 'row_field':
                require(
                    ty.block
                    and (ty.mode in ('loan', 'edit') or ty.buffer)
                    and ty.kind == 'view'
                    and len(args) == 2
                    and args[0].width in INTEGERS
                    and 0 <= bounds[0][0] <= bounds[0][1] < ty.size,
                    'unproven record index',
                )
                index = args[1].key
                require(
                    type(index) is int and args[1].width == 32 and 0 <= index < len(ty.record.fields),
                    'invalid block field',
                )
                field = ty.record.fields[index]
                require((field.width, field.domain) == (w, inst.result.domain), 'wrong block field type')
                return full(w, field.domain)
            if op == 'member':
                require(
                    ty.record
                    and not ty.block
                    and len(args) == 1
                    and type(args[0].key) is int
                    and args[0].width == 32
                    and args[0].key < ty.size,
                    'invalid member select',
                )
                index = args[0].key
                field = ty.element(index)
                require(field.width == w and field.domain == inst.result.domain, 'wrong member type')
                if ty.kind == 'receipt':
                    frame.observed.add((name, index))
                return full(w, field.domain)
            require(not ty.record and ty.width == w and ty.domain == inst.result.domain, 'resource type mismatch')
            if op == 'acquire':
                require(ty.kind == 'signal' and not args, 'invalid atomic read')
            else:
                require(ty.kind in ('view', 'receipt') and len(args) == 1 and args[0].width in INTEGERS
                        and bounds[0][1] < ty.size, 'unproven index')
                if ty.kind == 'receipt' and bounds[0][0] == bounds[0][1]:
                    frame.observed.add((name, bounds[0][0]))
            return full(w, ty.domain)
        require(inst.resource is None, 'unexpected resource')
        if op in ('code','raw'):
            require(len(args) == 1 and args[0].width == w and args[0].domain
                    and not args[0].domain.value_class and not sm.signed(args[0].domain)
                    and args[0].domain.address == (op=='raw'), 'invalid code or address extraction')
            return bounds[0]
        if op=='limit':
            require(len(args)==2 and w in INTEGERS and args[0].width==args[1].width==w
                    and type(args[1].key) is int and bounds[0][1]<=args[1].key,'unproved loop limit')
            return bounds[0]
        if op == 'bounded_pow2':
            require(len(args) == 2 and w == 1 and args[0].width in INTEGERS
                    and all(x.domain is None for x in args)
                    and args[0].width == args[1].width and type(args[0].key) is str
                    and type(args[1].key) is int and args[1].key > 0 and args[1].key.bit_count() == 1,
                    'invalid bounded power-of-two predicate')
            return 0, 1
        if op == 'bind':
            require(len(args) == 1 and w == args[0].width and inst.result.domain == args[0].domain,
                    'invalid scalar binding')
            return bounds[0]
        if op in ('bits', 'pack'):
            require(w in INTEGERS and len(args) == len(inst.spans)
                    and all(a.width == w for a in args), 'invalid field operands')
            require(op != 'bits' or len(args) == 1, 'invalid extraction')
            used = set()
            lo = hi = 0
            for (start, length), (a, b) in zip(inst.spans, bounds, strict=True):
                require(0 <= start < start + length <= w, 'field outside word')
                if op == 'bits':
                    return 0, min((1 << length) - 1, b // (1 << start))
                region = range(start, start + length)
                require(used.isdisjoint(region) and b < 1 << length, 'overlap or field overflow')
                used.update(region)
                lo += a * (1 << start)
                hi += b * (1 << start)
            return lo, hi

        require(len(args) == 2 and args[0].width == args[1].width
                and args[0].width in INTEGERS, 'expected binary integer operation')
        if op in COMPARISONS:
            require(w == 1, 'comparison must produce bool')
            return 0, 1
        require(w == args[0].width, 'binary result width mismatch')
        (a, b), (c, d) = bounds
        if op == '+':
            return frame.sums.add(*args, a + c, b + d)
        if op == '-':
            return frame.difference(*args)
        if op == '*':
            return a * c, b * d
        if op in ('/', '%'):
            require(c > 0, 'unproven nonzero divisor')
            return division_bounds(op == '/', (a, b), (c, d), w)
        if op == '&':
            for var, const in (args, args[::-1]):
                if type(const.key) is int:
                    zeros, ones = frame.bits.get(var, (0, 0))
                    return ones & const.key, min(b, d, const.key & ~zeros)
            return 0, min(b, d)
        if op in ('<<', '>>'):
            require(d < w, 'unproven shift')
            if op == '>>':
                return a // (1 << d), b // (1 << c)
            zeros, ones = (1 << c) - 1, 0
            if c == d:
                known_zero, known_one = frame.bits.get(args[0], (0, 0))
                zeros |= (known_zero << c) % (1 << w)
                ones = (known_one << c) % (1 << w)
            if zeros or ones:
                frame.bits[inst.result] = zeros, ones
            return shifted_bounds(a, b, c, d, w)
        if op not in ('+%', '-%', '*%', '|', '^'):
            raise InvalidGraph(f'unrecognized operation {op}')
        return full(w)

    def open_walk(self, frame, inst, incoming, block):
        require(tuple(incoming) == (inst.predecessor,) and self.current in self.joins,
                'counted region needs one preheader')
        require(len(self.walks) < 8 and all(ty.kind in ('int','view') for _,ty in self.proc.params),
                'invalid counted region')
        require(inst.count.width == inst.result.width == 32 and
                inst.count.domain is None and inst.result.domain is None, 'invalid counter type')
        low, high = frame.bounds(inst.count)
        minimum = 0 if inst.invariants else 1
        require(minimum <= low <= high <= inst.maximum <= self.proc.walk_limit, 'unproved iteration count')
        if inst.invariants:
            require(len(block.instructions) == 2 and isinstance(block.end,Branch),
                    'induction needs one header comparison')
            test = block.instructions[1]
            require(isinstance(test,Compute) and test.op=='<' and test.args==(inst.result,inst.count)
                    and test.result==block.end.condition, 'invalid induction guard')
            self.walk_exits[self.current] = block.end.no
        else:
            require(not inst.captures, 'implicit loop cannot introduce captured words')
        captured = {inst.index.s}
        for name, ref in inst.captures:
            require(name not in captured,'duplicate induction binding')
            frame.bounds(ref)
            captured.add(name)
        saved = {}
        for name, old, target in inst.carried:
            frame.bounds(old)
            require(name not in saved and name not in captured and old.width in SCALARS and
                    (old.width, old.domain) == (target.width, target.domain), 'wrong carried type')
            saved[name] = target
        self.walks[self.current] = (inst, self.budget, self.steps, frame.rights.fork())
        frame.cells = {
            key: value for key, value in frame.cells.items()
            if key[0] == key[1] and key[0] in self.proc.write_fields
            and key[2] not in self.proc.write_fields[key[0]]
        }
        self.define(frame, inst.result, (0, high-minimum))
        for ref in saved.values():
            self.define(frame, ref, full(ref.width, ref.domain))

    def close_walk(self, frame, end):
        require(self.walks and next(reversed(self.walks)) == end.header, 'mismatched counted latch')
        head, before, steps, rights = self.walks.pop(end.header)
        require(isinstance(end,Step) == bool(head.invariants),'wrong kind of counted latch')
        require(rights.compatible(frame.rights), 'ownership changed on counted backedge')
        require(len(head.carried) == len(end.updated), 'wrong number of carried values')
        for (_, _, ref), value in zip(head.carried, end.updated, strict=True):
            frame.bounds(value)
            require((ref.width, ref.domain) == (value.width, value.domain), 'wrong update type')
        self.budget = charge_walk(head.token, head.maximum, before, self.budget, self.proc.call_limit)
        self.steps = charge_steps(head.token, steps + head.maximum * (1 + self.steps - steps))
        if isinstance(end,Repeat):
            self.edge(end.target, frame)

    def boolean_phi(self, target, pairs, prefix):
        """Recover implications from operands and dominators of actual edges."""
        for truth in (False, True):
            candidates = [(edge, r) for edge, r in pairs if type(r.key) is str or r.key == truth]
            if not candidates:
                self.implications[target, truth] = ()
                continue
            if len(candidates) > 1:
                if all(r == candidates[0][1] for _, r in candidates):
                    # The exact same SSA value is selected on every possible
                    # incoming edge. This tells us nothing about the selector.
                    self.implications[target, truth] = [(candidates[0][1], truth)]
                elif self.requested_tests:
                    self.shared_phi(target, candidates, prefix, truth)
                continue
            edge, ref = candidates[0]
            tests = [(ref, truth)]
            tests.extend(TestPath.suffix(edge.trail, prefix))
            # Popped in execution order by branch_facts.
            self.implications[target, truth] = tests

    def shared_phi(self, target, candidates, prefix, truth):
        """A test must be necessary on every path that can return this bit.

        For a short-circuit result the operand on one edge is a literal.
        The test selecting that edge still constrains the result. Compare
        producer identities and required polarities, never inferred ranges.
        """
        paths = (TestPath.suffix(edge.trail, prefix) if type(ref.key) is int else ((ref, truth),)
                 for edge, ref in candidates)
        if shared := self.common_tests(paths):
            self.implications[target, truth] = shared

    def common_tests(self, paths):
        """Only identical proven producers with the same bit on every path."""
        common = None
        for operands in paths:
            row = {}
            for operand, bit in operands:
                for test, value in self.saved_implications(operand, bit):
                    if test.result in self.requested_tests:
                        row[test.result, value] = None
            common = row if common is None else {key: None for key in common if key in row}
            if not common:
                return ()
        return tuple(common) if common and len(common) <= MAX_DEPTH else ()

    def refine_saved(self, path, producer, truth, uses):
        """Use an already validated word, never re-read a memory cell."""
        if producer is None:
            return
        if producer.op == 'either':
            refine_alternatives(path, producer, truth, self.producers, uses)
            return
        mask = None
        if producer.op in ('is', '!is', 'in', '!in'):
            subject = producer.args[0]
        elif producer.op in COMPARISONS:
            subject, k = producer.args
            op = producer.op
            if type(k.key) is not int:
                subject, k = k, subject
                op = op.translate(str.maketrans('<>', '><'))
            if type(k.key) is not int:
                return
            masked = self.producers.get(subject)
            if masked and masked.op == 'bits':
                subject, = masked.args
                mask = masked
            elif masked and masked.op == '&':
                a, b = masked.args
                subject = b if type(a.key) is int else a
                mask = masked
        else:
            return
        subject = pattern_origin(path, subject, self.producers)
        if (producer.result, subject) not in uses:
            return
        origin = self.producers.get(subject)
        if (subject.width not in INTEGERS or type(subject.key) is not str
                or origin and origin.op not in ('bind', 'limit', 'to_int')):
            return
        if subject not in path.scalars:
            raw = Ref(subject.key, subject.width)
            if not subject.domain or path.casts.get(raw) != subject.domain:
                return  # the tested definition has no remaining consumer
        if mask is not None:
            if not truth:
                op = {'==':'!=', '!=':'==', '<':'>=', '>':'<=', '<=':'>', '>=':'<'}[op]
            refine_bits(path, mask, op, k.key)
        else:
            refine(path, producer, truth, self.producers)

    def boolean_source(self, frame, producer, truth):
        """Resolve one logical negation or comparison against a boolean literal."""
        if producer and producer.op == '!':
            return producer.args[0], not truth
        if producer and producer.op in ('==', '!=') and producer.args[0].width == 1:
            x, y = producer.args
            if type(x.key) is int:
                x, y = y, x
            if type(y.key) is int:
                word = pattern_origin(frame, x, self.producers) if frame is not None else x
                return word, truth ^ (producer.op == '!=') ^ (y.key == 0)
        return None

    def saved_implications(self, flag, outcome):
        """Cache producer identities for this graph only, never path bounds."""
        key = flag, outcome
        if key in self.resolved_flags:
            return self.resolved_flags[key] or ()
        tests = self.resolve_flag(key)
        if tests is None or len(tests) <= MAX_DEPTH:
            self.resolved_flags[key] = tests
        return tests or ()

    def resolve_flag(self, root):
        """A contradictory literal cancels the whole set, even through an alias."""
        pending = [root]
        seen = set()
        tests = []
        while pending:
            key = pending.pop()
            if key in seen:
                continue
            if key in self.resolved_flags:
                cached = self.resolved_flags[key]
                if cached is None:
                    return None
                # The cached producer can be this very test (not an alias).
                # Mark the key only after importing that producer.
                for test, bit in cached:
                    identity = test.result, bit
                    if identity not in seen:
                        tests.append((test, bit))
                        seen.add(identity)
                seen.add(key)
                continue
            seen.add(key)
            tested, truth = key
            if type(tested.key) is int:
                if tested.key != truth:
                    return None
                continue
            if key in self.implications:
                required = self.implications[key]
                if not required:
                    return None
                pending.extend(required)
                continue
            producer = self.producers.get(tested)
            if producer and producer.op == 'bind':
                pending.append((producer.args[0], truth))
            elif source := self.boolean_source(None, producer, truth):
                pending.append(source)
            elif producer:
                tests.append((producer, truth))
        return tuple(tests)

    def branch_facts(self, path, tested, truth, uses, requests):
        while True:
            lo, hi = path.bounds(tested)
            if not lo <= int(truth) <= hi:
                path.dead = True
            elif type(tested.key) is str:
                path.scalars[tested] = int(truth), int(truth)
            producer = self.producers.get(tested)
            if source := self.boolean_source(path, producer, truth):
                tested, truth = source
                continue
            if (producer and producer.op == 'bind') or (tested, truth) in self.implications:
                # The requested pair is only a filter. The independent graph
                # walk must establish the actual predicate, subject and bit.
                if requests:
                    proved = {(test.result, bit): test for test, bit in self.saved_implications(tested, truth)}
                    for index, bit in requests:
                        pair = uses[index]
                        if test := proved.get((pair[0], bit)):
                            self.refine_saved(path, test, bit, (pair,))
                return
            refine(path, producer, truth, self.producers)
            path.remember(producer)
            return

    def verify_end(self, frame, end):
        if isinstance(end, (Repeat, Step)):
            self.close_walk(frame, end)
        elif isinstance(end, Jump):
            self.edge(end.target, frame, jump=True)
        elif isinstance(end, Branch):
            frame.bounds(end.condition)
            require(end.condition.width == 1, 'branch requires bool')
            uses = end.proof_uses
            if len(uses) > 1:
                require(len(set(uses)) == len(uses), 'repeated predicate use')
            for predicate, word in uses:
                frame.bounds(word)
                source = self.producers.get(predicate)
                require(source is not None and
                        (source.op in COMPARISONS or source.op in ('in', '!in', 'is', '!is', 'either')),
                        'unknown predicate definition')
            header = self.walks[self.current][0] if self.current in self.walks else None
            inductive = header is not None and bool(header.invariants)
            for label, truth in ((end.yes, True), (end.no, False)):
                path = frame.fork()
                if self.track_flags:
                    depth = frame.trail.depth + 1 if frame.trail else 1
                    path.trail = TestPath(frame.trail, depth, end.condition, truth)
                requests = end.proof_edges[truth] if uses else ()
                self.branch_facts(path, end.condition, truth, uses, requests)
                if inductive:
                    if truth:
                        path.sums.copy(header.result, header.count, below=True)
                    else:
                        path.scalars[header.result] = frame.bounds(header.count)
                    refs = dict(header.captures)
                    refs.update((name,ref) for name,_,ref in header.carried)
                    refs[header.index.s] = header.result
                    refine_inputs(path,refs,header.invariants)
                self.edge(label, path)
        elif isinstance(end, Checked):
            frame.bounds(end.left)
            frame.bounds(end.right)
            w = end.result.width
            require(w in INTEGERS and end.left.width == end.right.width == w, 'invalid checked arithmetic')
            if end.op in ('offset','distance'):
                addr=end.left.domain
                require(addr and addr.address and end.right.domain == (addr if end.op=='distance' else None)
                        and end.result.domain == (addr if end.op=='offset' else None), 'invalid address operation')
            else:
                require(end.op in ('add','sub','mul','div','rem')
                        and end.left.domain == end.right.domain == end.result.domain
                        and (end.result.domain is None or sm.signed(end.result.domain)),
                        'invalid checked arithmetic')
            self.edge(end.failure, frame.fork())
            bounds = full(w, end.result.domain)
            if end.op in ('add', 'sub', 'mul'):
                x, y = frame.bounds(end.left), frame.bounds(end.right)
                candidates = [i+j if end.op == 'add' else i-j if end.op == 'sub' else i*j for i in x for j in y]
                first, last = max(min(candidates), bounds[0]), min(max(candidates), bounds[1])
                if first <= last:
                    bounds = first, last
                if end.op == 'sub' and end.left.domain is None:
                    frame.ordered |= {(end.left, end.right, False)}
            if end.op in ('div', 'rem') and sm.signed(end.result.domain):
                holes = frame.excluded.get(end.right, 0)
                bounds = signed_division(end.op == 'div', frame.bounds(end.left), frame.bounds(end.right),
                                         end.result.domain, holes, True)
                if type(end.right.key) is str:
                    frame.divisions |= {(end.left, end.right)}
                    frame.excluded[end.right] = holes | sm.ZERO
                    frame.remember()
            elif end.op in ('div', 'rem'):
                lo, hi = frame.bounds(end.right)
                bounds = division_bounds(end.op == 'div', frame.bounds(end.left), (lo, hi), w)
                if hi and type(end.right.key) is str:
                    frame.scalars[end.right] = max(lo, 1), hi
                    frame.remember()
            self.define(frame, end.result, bounds)
            self.edge(end.success, frame)
        else:
            require(isinstance(end, Finish), 'missing terminator')
            frame.rights.complete(self.proc,end.token)
            bounds = frame.bounds(end.result)
            require(end.result.width == self.proc.result, 'result width mismatch')
            require(end.result.domain == self.proc.returns, 'result domain mismatch')
            require(not end.actions or end.op == 'finish', 'unexpected attached decisions')
            if not self.linear:
                require(end.op == 'return' and end.slot is None and not end.via, 'resource exit without a linear endpoint')
                return
            if end.op == 'finish':
                require(end.slot is None, 'ambiguous finish')
            elif len(self.linear) != 1 or end.slot != self.linear[0]:
                kind = self.resources[self.linear[0]].kind
                raise InvalidGraph(f'wrong or missing {kind} on exit')
            actions = end.decisions()
            require([name for _, name in actions] == self.linear, 'missing, repeated or reordered endpoint')
            require(not end.via or len(end.via)==len(actions),'wrong endpoint provenance')
            for i,(op, name) in enumerate(actions):
                via=end.via[i] if end.via else name
                require(frame.rights.check(self.proc,end.token,via,'finish')==name,'invalid endpoint alias')
                ty = self.resources[name]
                expected = {(name, i) for i in range(ty.size)}
                if ty.kind == 'receipt':
                    code = self.effects['consume', name]
                    if op == 'consume':
                        require(expected <= frame.observed, 'incomplete receipt observation')
                        require(bounds == (code, code), 'incorrect consumption code')
                    else:
                        require(op == 'retain', 'live receipt on exit')
                        require(not bounds[0] <= code <= bounds[1], 'ambiguous retention')
                else:
                    code = self.effects['publish', name]
                    if op == 'publish':
                        require(expected <= frame.fields.keys(), 'incomplete publication')
                        require(bounds == (code, code), 'incorrect publication code')
                    else:
                        require(op == 'cancel', 'live slot on exit')
                        require(not bounds[0] <= code <= bounds[1], 'ambiguous cancellation')

    def verify(self, graph: Graph):
        self.shape.graph(graph)
        self.track_flags = any(
            isinstance(op, ScalarPhi) and op.result.width == 1
            for block in graph.blocks for op in block.instructions
        )
        # A request can filter the work, never establish a producer or bit.
        self.requested_tests = {
            predicate for block in graph.blocks if isinstance(block.end, Branch)
            for predicate, _ in block.end.proof_uses
        } if self.track_flags else set()
        self.last_use = last_scalar_uses(graph)
        for position, block in enumerate(graph.blocks):
            self.position = position
            require(block.label in self.incoming, 'duplicate, unreachable or out-of-order block')
            self.current = block.label
            require(self.nesting[block.label] == tuple(self.walks), 'misnested counted region')
            incoming = self.incoming.pop(block.label)
            frame, offset = self.enter(block, incoming)
            for inst in block.instructions[offset:]:
                if isinstance(inst, Walk):
                    require(inst is block.instructions[0] and self.current not in self.walks,
                            'counter outside start of block')
                    self.open_walk(frame, inst, incoming, block)
                elif isinstance(inst, Compute):
                    self.define(frame, inst.result, self.operation(frame, inst))
                    if inst.op in ('bind', 'limit'):
                        frame.sums.copy(inst.result, inst.args[0])
                    if inst.op in ('bind', 'raw', 'wrap', 'code', 'limit'):
                        operand = inst.args[0]
                        if operand not in frame.scalars and operand.domain and type(operand.key) is str:
                            operand = Ref(operand.key, operand.width)
                        if operand in frame.bits:
                            frame.bits[inst.result] = frame.bits[operand]
                        if operand in frame.excluded:
                            frame.excluded[inst.result] = frame.excluded[operand]
                    if inst.op in ('member', 'index', 'row_field'):
                        frame.read(inst)
                    self.producers[inst.result] = inst
                elif isinstance(inst, Slice):
                    require(inst.name in self.proc.slices, 'missing slice declaration')
                    parent, ty = self.proc.slices[inst.name]
                    require(ty.writable == (inst.token.s == 'slice_mut'), 'wrong slice mode')
                    require(inst.offset.width in INTEGERS and inst.offset.domain is None, 'invalid slice index')
                    low, high = frame.bounds(inst.offset)
                    last = self.resources[parent].size - ty.size
                    require(0 <= low <= high <= last or frame.dead, 'unproved slice bound')
                    frame.rights.region(self.proc, inst.token, inst.source, inst.name, min(low,last), min(high,last))
                    if ty.writable:
                        frame.invalidate(parent)
                    frame.invalidate(inst.name)
                elif isinstance(inst,Change):
                    root=frame.rights.change(self.proc,self.resources,inst.token,inst.op,inst.source,inst.name)
                    require(root==inst.resource,'invalid ownership transition')
                    if inst.op in ('edit', 'move', 'drop'):
                        frame.invalidate(root)
                    elif inst.op == 'end':
                        frame.invalidate(root, inst.source)
                elif isinstance(inst,Store):
                    require(frame.rights.check(self.proc,inst.token,inst.via,'write')==inst.resource,
                            'invalid store alias')
                    require(('write',inst.resource) in self.effects,'undeclared write')
                    ty=self.resources[inst.resource]
                    require(ty.writable and type(inst.index) is int and 0<=inst.index<ty.cells,'invalid store')
                    if inst.resource in self.proc.write_fields:
                        require(inst.index in self.proc.write_fields[inst.resource], 'store outside record write set')
                    if inst.row is not None:
                        require(ty.buffer and inst.index < ty.cells // ty.size,
                                'invalid buffer store column')
                        require(inst.row.width in INTEGERS and inst.row.domain is None,
                                'invalid buffer store index')
                        lo, hi = frame.bounds(inst.row)
                        require(0 <= lo <= hi < ty.size or frame.dead, 'unproved buffer store bound')
                    frame.bounds(inst.value)
                    member=ty.element(inst.index)
                    require((inst.value.width,inst.value.domain)==(member.width,member.domain),'store type mismatch')
                    # Derive the affected cell from this verified store.
                    # Never use the source's write set as a proof premise.
                    columns = {inst.index} if ty.record is not None and not ty.block and not ty.buffer else None
                    frame.invalidate(inst.resource, members=columns)
                elif isinstance(inst, Stage):
                    require(frame.rights.check(self.proc,inst.token,inst.via or inst.slot,'stage')==inst.slot,
                            'invalid stage alias')
                    require(inst.slot in self.linear and self.resources[inst.slot].kind == 'slot',
                            'wrong staged slot')
                    ty = self.resources[inst.slot]
                    frame.bounds(inst.value)
                    require(type(inst.index) is int and 0 <= inst.index < ty.size, 'invalid staged field')
                    field = ty.element(inst.index)
                    require(inst.value.width == field.width and inst.value.domain == field.domain,
                            'wrong field width or domain')
                    require((inst.slot, inst.index) not in frame.fields, 'duplicate staged field')
                    frame.fields[inst.slot, inst.index] = inst.value
                elif isinstance(inst, (Phi,ScalarPhi)):
                    raise InvalidGraph('phi outside start of join')
                else:
                    raise InvalidGraph('unexpected instruction')
            self.verify_end(frame, block.end)
        require(not self.incoming, 'missing successor block')
        require(not self.walks, 'missing counted latch')


def call_budget(graph, earlier, limit=MAX_CALLS):
    """Reconstruct the conservative bound from the final graph for ABI reporting."""
    budget = (0, 0)
    starts = {}
    for block in graph.blocks:
        for inst in block.instructions:
            if isinstance(inst, Walk):
                starts[block.label] = (budget, inst.maximum)
            if isinstance(inst, Compute) and inst.op == 'call':
                require(inst.resource in earlier, 'missing callee budget')
                budget = charge_call(inst.token, budget, earlier[inst.resource], limit)
        if isinstance(block.end, (Repeat, Step)):
            before, count = starts.pop(block.end.header)
            budget = charge_walk(block.end.token, count, before, budget, limit)
    return budget


def verify_graph(proc: Procedure, graph: Graph, target: str, functions=None) -> VerifiedGraph:
    try:
        verifier = Verifier(proc, target, functions)
        verifier.verify(graph)
        proof = None
        if proc.ensures or proc.requires or verifier.walk_exits or any(fn.requires for fn in verifier.called.values()):
            from postcheck import Obligations
            proof = Obligations(proc, graph, verifier.called).check()
        # A failed proof must never contribute a return interval or call budget.
        return VerifiedGraph(proc, graph, target, verifier.budget, proof, verifier.steps)
    except AidError as exc:
        if exc.code in ('E94', 'E95', 'E96', 'E97'):
            raise InvalidGraph(f'{proc.name.s}: {exc}') from exc
        raise
    except InvalidGraph as exc:
        name = getattr(getattr(proc, 'name', None), 's', '<invalid>')
        raise InvalidGraph(f'{name}: {exc}') from exc


def verify_guard_fusion(proc: Procedure, before: Graph, after: Graph, target: str, functions=None) -> VerifiedGraph:
    """Validate a proposed contraction against the original verified CFG, without the AST matcher."""
    verified = verify_graph(proc, after, target, functions)
    require(len(before.blocks) >= 5, 'missing capacity tests')
    first = before.blocks[0].instructions
    interval = len(first) == 1 and isinstance(first[0], Compute) and first[0].op == 'in'
    removed = 2 if interval else 4
    continuation = removed + 2
    require(len(before.blocks) > continuation and len(after.blocks) == len(before.blocks) - removed,
            'wrong size after guard fusion')
    entry = after.blocks[0]
    require(len(entry.instructions) == 1 and isinstance(entry.instructions[0], Compute)
            and entry.instructions[0].op == 'bounded_pow2', 'missing fused predicate')
    test = entry.instructions[0]
    n, maximum = test.args
    require(n.key.startswith('p'), 'guard reads a non-parameter')
    zero, one = Ref(0, n.width), Ref(1, n.width)
    tests = before.blocks[:continuation:2]
    stops = before.blocks[1:continuation:2]
    lengths = [1, 3] if interval else [1, 1, 3]
    require([len(x.instructions) for x in tests] == lengths, 'extra work in guard')
    for block, stop, yes in zip(tests, stops, (*tests[1:], before.blocks[continuation]), strict=True):
        require(isinstance(block.end, Branch) and block.end.yes == yes.label
                and block.end.no == stop.label and all(isinstance(x, Compute) for x in block.instructions)
                and block.end.condition == block.instructions[-1].result, 'guard edges changed')
        require(not stop.instructions and isinstance(stop.end, Finish) and stop.end.op == 'return'
                and type(stop.end.result.key) is int
                and stop.end.result == stops[-1].end.result, 'distinct or effectful refusals')
    final = tests[-1]
    sub, bits, _ = final.instructions
    expected = [('in', (n, one, maximum))] if interval else [('>=', (n, one)), ('<=', (n, maximum))]
    expected.extend([('-', (n, one)), ('&', (n, sub.result)), ('==', (bits.result, zero))])
    actual = [(i.op, i.args) for block in tests for i in block.instructions]
    require(expected == actual, 'guard operands changed')
    require(entry.end == final.end and test.result == final.end.condition
            and after.blocks[1:] == before.blocks[removed + 1:], 'changed guard continuation')
    return verified
