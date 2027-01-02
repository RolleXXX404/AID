"""Build typed control flow and check source-level resource and integer rules."""

from __future__ import annotations
from dataclasses import dataclass, field, replace
from hashlib import sha256
from types import MappingProxyType
import signedmath as sm
import floatmath as fm
from syntax import F32, F64, INTEGER_TARGETS, OPS, has_fp_type
from choices import original as pattern_origin
import casts
from costs import Charges
from ownership import Rights
from flow import Store, Change, LoanRef, Slice, Walk, Repeat, Step, SumLimits

from flow import Block, Branch, Checked, Compute, Finish, Graph, Jump, Phi, ScalarPhi, Ref, Stage
from aidopt import fuse_guards as optimize_prefix
from flowcheck import InvalidGraph, charge_call, verify_graph, verify_guard_fusion
from flowcheck import charge_steps, charge_walk
from lower import emit_ir
from syntax import (
    MAX_DEPTH,
    I64,
    AidError,
    Constant,
    Domain,
    Node,
    Note,
    Parser,
    Procedure,
    Record,
    Token,
    Wire,
    interval_fits,
    normalize_source,
)


class DefaultChoice(Note):
    """Unannotated decimal arms that can also be typed directly at f32."""

    __slots__ = ()


def decimal_arms(rhs):
    if rhs.op != 'choice':
        return False
    pending = [rhs.args[-1]]
    while pending:
        node = pending.pop()
        if node.op == 'select':
            pending.extend(node.args[1:])
        elif node.op == 'real':
            try:
                fm.decimal(node.args[0], 32)
            except ValueError:
                return False
        else:
            return False
    return True


@dataclass(frozen=True, slots=True)
class SavedTest:
    """A predicate of one scalar definition. Never a recipe for a memory load."""

    subject: str
    version: Ref
    condition: Node
    predicate: Ref
    truth: bool


# None means that a required boolean literal rules the outcome out.
# An empty tuple means the outcome carries no scalar predicates.
Outcome = tuple[SavedTest, ...] | None
Evidence = tuple[Outcome, Outcome]
NO_EVIDENCE: Evidence = ((), ())


def common_outcome(left, right):
    """Keep only identical evaluated predicates on the same scalar version."""
    # A stored flag with no proof for this bit contributes no common
    # fact. Only a literal in the selection itself can force one arm.
    if not left or not right:
        return ()
    if left is right:
        return left
    if len(left) == len(right) == 1:
        x, y = left[0], right[0]
        if x is y or (x.truth == y.truth and x.predicate == y.predicate and x.version == y.version):
            return left
        return ()
    keys = {(t.predicate, t.version, t.truth) for t in right}
    return tuple(t for t in left if (t.predicate, t.version, t.truth) in keys)


@dataclass(frozen=True, slots=True)
class Value:
    ref: Ref
    lo: int
    hi: int
    origin: Note | None = None
    # Facts about this SSA word. A smart cast never changes the declared
    # type of a mutable name, or the type used by its next assignment.
    cast: Domain | None = None
    zeros: int = 0
    ones: int = 0
    # A signed interval may contain a hole at 0 or -1 after an inequality.
    excluded: int = 0
    evidence: Evidence = NO_EVIDENCE

    @property
    def w(self):
        return self.ref.width

    @property
    def interval(self):
        return f'{self.lo}..{self.hi}'

    def division_exclusions(self):
        # A hull can fill the gap between a negative and a positive arm.
        # Preserve evidence supplied by the interval as well as by !=.
        holes = self.excluded
        if sm.signed(self.ref.domain):
            if not self.lo <= 0 <= self.hi:
                holes |= sm.ZERO
            if not self.lo <= -1 <= self.hi:
                holes |= sm.NEG_ONE
        return holes

    @staticmethod
    def joined(values, ref, origin):
        first = values[0]
        zeros, ones, cast = first.zeros, first.ones, first.cast
        excluded = first.division_exclusions()
        for value in values[1:]:
            zeros &= value.zeros
            ones &= value.ones
            excluded &= value.division_exclusions()
            if cast != value.cast:
                cast = None
        evidence = first.evidence if first.ref == ref else NO_EVIDENCE
        return Value(ref, min(v.lo for v in values), max(v.hi for v in values), origin, cast,
                     zeros, ones, excluded, evidence)


def top(ref):
    if sm.signed(ref.domain):
        return Value(ref, *sm.bounds(ref.width))
    return Value(ref, 0, (1 << ref.width) - 1)


def quotient_bounds(op, x, y):
    """Bounds on the defined edge. The zero-only case has no success path."""
    if not y.hi:
        return 0, (1 << x.w) - 1
    smallest = max(1, y.lo)
    if op == '/':
        return x.lo // y.hi, x.hi // smallest
    if x.hi < smallest:
        return x.lo, x.hi
    if smallest == y.hi and x.lo // smallest == x.hi // smallest:
        return x.lo % smallest, x.hi % smallest
    return 0, min(x.hi, y.hi - 1)


def left_shift(a, count):
    """Interval hull of a fixed-width shift for all legal counts in the interval."""
    mask = (1 << a.w) - 1
    c, d = count.lo, count.hi
    zeros, ones = (1 << c) - 1, 0
    if c == d:
        zeros |= (a.zeros << c) & mask
        ones = (a.ones << c) & mask
    if a.hi <= mask >> d:
        return a.lo << c, a.hi << d, zeros, ones
    low, high = mask, 0
    for k in range(c, d + 1):
        x, y = a.lo << k, a.hi << k
        if x >> a.w == y >> a.w:
            low, high = min(low, x & mask), max(high, y & mask)
        else:
            # The interval contains both the last multiple before a wrap
            # and zero. Larger counts can only lower this maximum.
            low, high = 0, max(high, (1 << a.w) - (1 << k))
            break
    return low, high, zeros, ones


@dataclass
class State:
    names: dict[str, Value]
    pending: dict[tuple[str, int], tuple[Token, Ref]]
    observed: set[tuple[str, int]]
    path: list[Note]
    mutable: set[str] = field(default_factory=set)
    rights: Rights = field(default_factory=Rights)
    dead: bool = False
    cells: dict[tuple[str, int | tuple[int, int]], Value] = field(default_factory=dict)
    comparison: tuple[Node, Value, Value] | None = None
    divisions: frozenset[tuple[Ref, Ref]] = frozenset()
    ordered: frozenset[tuple[Ref, Ref, bool]] = frozenset()
    sums: SumLimits = field(default_factory=SumLimits)
    # Shared between forks of a single lowering. Save the concrete result in
    # SavedTest before an unrolled iteration can evaluate the same node again.
    predicates: dict[int, Ref] = field(default_factory=dict)

    def fork(self):
        return State(
            self.names.copy(),
            self.pending.copy(),
            self.observed.copy(),
            self.path.copy(),
            self.mutable.copy(),
            self.rights.fork(),
            self.dead,
            self.cells.copy(),
            self.comparison,
            self.divisions,
            self.ordered,
            self.sums.fork(),
            self.predicates,
        )

    def remember_order(self, left, right, op):
        if (left.op != 'name' or right.op != 'name' or left.t.s == right.t.s
                or left.t.s in self.mutable or right.t.s in self.mutable):
            return
        x, y = self.names.get(left.t.s), self.names.get(right.t.s)
        if not x or not y or x.w != y.w or x.ref.domain != y.ref.domain:
            return
        if x.ref.domain and not sm.signed(x.ref.domain):
            return
        a, b = x.ref, y.ref
        if op in ('<', '<='):
            a, b = b, a
        if op == '==':
            self.ordered |= {(a, b, False), (b, a, False)}
        elif op != '!=':
            self.ordered |= {(a, b, False), (a, b, op in ('<', '>'))}

    def remember_extent(self, left, right, op):
        # Subtraction has already been checked on this exact edge. Accept
        # only a plain literal capacity and two immutable unsigned names.
        if op in ('>', '>=') or (op == '==' and left.op == '-'):
            left, right = right, left
            op = {'>': '<', '>=': '<=', '==': '=='}[op]
        if op not in ('<', '<=', '==') or left.op != 'name' or right.op != '-':
            return
        capacity, base = right.args
        limit = literal(capacity)
        if limit is None or base.op != 'name':
            return
        x, y = left.t.s, base.t.s
        if x in self.mutable or y in self.mutable:
            return
        a, b = self.names[x].ref, self.names[y].ref
        if a.domain is None and b.domain is None and a.width == b.width and a.width in (32, 64):
            self.sums.learn(a, b, limit - int(op == '<'))

    def place(self, node):
        if node.op == 'name':
            return self.names, pattern_origin(node).t.s
        if node.op == 'member':
            return self.cells, (node.t.s, node.args[0])
        if node.op == 'row_field' and (index := literal(node.args[0])) is not None:
            return self.cells, (node.t.s, (index, node.args[1]))
        if node.op == 'index' and (index := literal(node.args[0])) is not None:
            return self.cells, (node.t.s, index)
        # A new acquire has no stable place, even for the same signal.
        return self.cells, None

    def invalidate(self, proc, root, *, alias=None, members=None, span=None):
        for key in list(self.cells):
            name, cell = key
            if proc.aliases.get(name, name) != root or (alias is not None and alias != name):
                continue
            if span is not None:
                # Row and column are distinct coordinates even in a block
                # of one-field records. A dynamic borrow covers its hull.
                row, cell = cell
                if not span[0] <= row < span[1]:
                    continue
            if members is None or cell in members:
                del self.cells[key]

    def fail(self, token, code, message, *values, notes=(), hint=None):
        origins = [v.origin for v in values if v.origin is not None]
        token.fail(code, message, notes=dict.fromkeys([*self.path, *origins, *notes]), hint=hint)


@dataclass(frozen=True, slots=True)
class _BuildInput:
    """Keep immutable definitions by identity. No IR or proof result is cached."""
    digest: bytes
    target: str
    package: object | None
    tables: tuple[tuple[str, tuple[tuple[str, object], ...]], ...]
    loops: object
    layouts: MappingProxyType

    @classmethod
    def capture(cls, module, source, loops, layouts):
        names = ('procs', 'graphs', 'wires', 'constants', 'domains', 'records','workspaces')
        tables = tuple((name, tuple(getattr(module, name).items())) for name in names)
        return cls(sha256(source.encode('utf-8')).digest(), module.target, module.package, tables,
                   loops,MappingProxyType(layouts))


@dataclass
class Module:
    procs: dict[str, Procedure]
    widths: dict[int, int]
    wires: dict[str, Wire]
    graphs: dict[str, Graph]
    target: str
    constants: dict[str, Constant] = field(default_factory=dict)
    domains: dict[str, Domain] = field(default_factory=dict)
    records: dict[str, Record] = field(default_factory=dict)
    package: object | None = None
    numbers: dict[int, Domain] = field(default_factory=dict)
    workspaces: dict = field(default_factory=dict)
    _input: _BuildInput | None = field(default=None, init=False, repr=False, compare=False)

    def for_build(self, source: bytes) -> Module:
        """Only publish the exact unit checked together with this source.

        Tables on the working module are replaceable for CFG experiments.
        All artifacts must instead consume the same detached set of bindings.
        """
        original = self._input
        if original is None:
            raise ValueError('build requires a complete checked module')
        if type(source) is not bytes:
            raise ValueError('expected immutable source bytes')
        text = normalize_source(source.decode('utf-8'))
        if sha256(text.encode('utf-8')).digest() != original.digest:
            raise ValueError('source does not match the checked module')
        if self.target != original.target or self.package is not original.package:
            raise ValueError('target or package changed after checking')
        tables = {}
        for key, entries in original.tables:
            current = getattr(self, key)
            table = dict(entries)
            if (
                type(current) is not dict
                or tuple(current) != tuple(table)
                or any(current.get(name) is not item for name, item in entries)
            ):
                raise ValueError(f'{key} changed after checking')
            tables[key] = table
        # Expression widths belong to the AST interpreter only.
        detached=Module(**tables, widths={}, target=original.target, package=original.package)
        detached._input=original
        return detached

    @property
    def loop_policy(self):
        return self._input.loops if self._input is not None else 'expand'

    def loop_layouts(self, mode):
        if type(mode) is str and mode=='expand':
            return None
        from loopir import policy
        policy(mode)
        original=self._input
        if original is None or original.target!=self.target:
            raise InvalidGraph('compact loop lowering requires the original checked module')
        # A caller editing source nodes or replacing a graph cannot attach
        # provenance from another source, even if its integer literals match.
        for key,entries in original.tables:
            if key in ('procs','graphs'):
                current=getattr(self,key)
                if type(current) is not dict or len(current)!=len(entries) or any(
                        current.get(name) is not value for name,value in entries):
                    raise InvalidGraph(f'{key} changed before compact loop lowering')
        return original.layouts

    def resolve(self, name):
        return self.package.resolve(name) if self.package else name

    def source_name(self, name):
        return self.package.external(name) if self.package else name

    def visible(self, name):
        return not self.package or self.package.visible(name)

    @property
    def ir(self):
        return self.llvm_ir()

    def llvm_ir(self, *, simd=False, loops=None):
        """Recheck the graph before exposing any opt-in alias information."""
        mode=self.loop_policy if loops is None else loops
        return emit_ir(self.procs, self.graphs, self.target, simd=simd, loops=mode,
                       layouts=self.loop_layouts(mode))

    @property
    def exports(self):
        return {key: p for key, p in self.procs.items() if not p.internal}


CMP = {'==', '!=', '<', '>', '<=', '>='}
EFFECTS = {
    'read': ('view', 'receipt'),
    'acquire': ('signal',),
    'publish': ('slot',),
    'consume': ('receipt',),
    'write': ('view',),
}


def literal(node):
    if node.op == 'lit':
        return node.args[0]
    if node.op == 'const':
        return node.args[0].value
    return None


def logical_test(node):
    while node.op == '!':
        node = node.args[0]
    return node.op == 'select' and node.t.s in ('&&', '||') and single_flag(node) is None


def single_flag(node):
    """Identical local references or a neutral literal. Never fold two reads."""
    if node.op != 'select' or node.t.s not in ('&&', '||'):
        return None
    left, yes, no = node.args
    conjunction = node.t.s == '&&'
    right = yes if conjunction else no
    if left.op == right.op == 'name' and left.t.s == right.t.s:
        return left
    for flag, other in ((left, right), (right, left)):
        if (flag.op == 'name' and other.op == 'const'
                and other.args[0].width == 1 and other.args[0].value == conjunction):
            return flag
    return None


def compared_flag(expr, truth):
    if expr.op in ('==', '!='):
        left, right = expr.args
        for arg, const in ((left, right), (right, left)):
            if const.op == 'const' and const.args[0].width == 1:
                return pattern_origin(arg), truth ^ (expr.op == '!=') ^ (const.args[0].value == 0)
    return None


def saved_test(env, expr, truth):
    # The complete alternative list is validated again when applying the fact.
    leaf = expr
    while leaf.op == 'either':
        leaf = leaf.args[0]
    if leaf.op in ('in', '!in', 'is', '!is'):
        subject = leaf.args[0]
    elif leaf.op in CMP:
        left, right = leaf.args
        if literal(left) is not None:
            left, right = right, left
        if literal(right) is None:
            return None
        subject = left
        if left.op in ('bits', 'field'):
            subject = left.args[0]
        elif left.op == '&':
            a, b = left.args
            subject = a if literal(b) is not None else b if literal(a) is not None else left
    else:
        return None
    subject = pattern_origin(subject)
    if subject.op != 'name':
        return None
    value = env.names.get(subject.t.s)
    if value and value.w != 1 and not fm.real(value.ref.domain):
        return SavedTest(subject.t.s, value.ref, expr, env.predicates[id(expr)], truth)
    return None


def incompatible_literal(expr, truth):
    return expr.op == 'const' and expr.args[0].width == 1 and expr.args[0].value != truth


def flag_outcome(env, rhs, outcome, *, aliases_only=False):
    """Project one forced outcome. A lexical when alias is not a second read."""
    pending = [(rhs, outcome, {})]
    expanded = set()
    found = {}
    while pending:
        expr, truth, scope = pending.pop()
        inherited = ()
        if expr.op == '!':
            pending.append((expr.args[0], not truth, scope))
        elif incompatible_literal(expr, truth):
            return None
        elif pair := compared_flag(expr, truth):
            pending.append((*pair, scope))
        elif expr.op == 'choice':
            if aliases_only:
                continue
            binder, subject, _, tree = expr.args
            if binder:
                scope = {**scope, binder.s: (subject, scope)}
            pending.append((tree, truth, scope))
        elif expr.op == 'select' and expr.t.s in ('&&', '||'):
            if flag := single_flag(expr):
                pending.append((flag, truth, scope))
                continue
            left, yes, no = expr.args
            conjunction = expr.t.s == '&&'
            right = yes if conjunction else no
            if truth == conjunction:
                pending.extend(((right, truth, scope), (left, truth, scope)))
            else:
                for constant, other in ((left, right), (right, left)):
                    if incompatible_literal(constant, truth):
                        pending.append((other, truth, scope))
                        break
                else:
                    if not aliases_only:
                        inherited = common_flags(env, left, right, truth)
        elif expr.op == 'select':
            if aliases_only:
                continue
            condition, yes, no = expr.args
            # Identical local results carry their original facts. The
            # selector still executes, even if it reads a signal.
            if yes.op == no.op == 'name' and yes.t.s == no.t.s:
                pending.append((yes, truth, scope))
                continue
            # A when result can identify an arm only if the other arm cannot
            # produce this bit. Both its condition and selected result matter.
            reject_yes = incompatible_literal(yes, truth)
            reject_no = incompatible_literal(no, truth)
            if reject_yes and reject_no:
                return None
            if reject_yes or reject_no:
                pending.append((no if reject_yes else yes, truth, scope))
                pending.append((condition, not reject_yes, scope))
            elif not aliases_only:
                inherited = common_flags(env, yes, no, truth)
        elif expr.op == 'name':
            if expr.t.s in scope:
                subject, outer = scope[expr.t.s]
                key = id(subject), truth
                if key not in expanded:
                    expanded.add(key)
                    pending.append((subject, truth, outer))
                continue
            # A lexical when binder is local to the outer projection.
            if word := env.names.get(expr.t.s):
                inherited = word.evidence[truth]
        elif not aliases_only and (test := saved_test(env, expr, truth)):
            found[id(expr), truth] = test
        if inherited is None:
            return None
        for test in inherited:
            if (word := env.names.get(test.subject)) and word.ref == test.version:
                found[id(test.condition), test.truth] = test
        if len(found) > MAX_DEPTH:
            # Never present a partial projection as the complete set.
            return ()
    return tuple(found.values())


def alias_outcome(env, expr, truth):
    # One extra walk down forced operands. It cannot start another search
    # for alternatives, introduce a fresh predicate or follow a local binder.
    if expr.op == 'name':
        value = env.names.get(expr.t.s)
        return value.evidence[truth] if value else ()
    if expr.op not in ('select', '!', '==', '!='):
        return ()
    return flag_outcome(env, expr, truth, aliases_only=True)


def common_flags(env, left, right, truth):
    first = alias_outcome(env, left, truth)
    return common_outcome(first, alias_outcome(env, right, truth)) if first else ()


def flag_evidence(env, rhs):
    return flag_outcome(env, rhs, False), flag_outcome(env, rhs, True)


def contract_cells(proc, clauses):
    """Bounds from positive conjuncts about the current, not the old, snapshot."""
    if not proc.effectful:
        return {}
    types = {name.s: ty for name, ty in proc.params if ty.mode == 'edit'}
    facts = State({}, {}, set(), [])
    pending = list(reversed(clauses))
    while pending:
        clause = pending.pop()
        if clause.op == '&&':
            pending.extend(reversed(clause.args))
            continue
        if clause.op in ('in', '!in'):
            subject, low, k = clause.args
            if low < 0:
                continue
        elif clause.op in CMP:
            subject, limit = clause.args
            if literal(subject) is not None:
                subject, limit = limit, subject
            k = literal(limit)
        else:
            continue
        if k is None or subject.op not in ('index', 'member', 'row_field'):
            continue
        ty = types.get(subject.t.s)
        _, key = facts.place(subject)
        if ty is None or key is None:
            continue
        index = key[1]
        if isinstance(index, tuple):
            row, column = index
            if not 0 <= row < ty.size:
                continue
            index = row * len(ty.record.fields) + column
        if not 0 <= index < ty.cells:
            continue
        field = ty.element(index)
        if field.domain or not 0 <= k < 1 << field.width:
            continue
        facts.cells.setdefault(key, top(Ref('contract', field.width)))
        narrow(facts, clause, True)
    return facts.cells


def masked_edge(env, subject, op, k):
    """Derive known bits from a tested word. Never repeat a load or call."""
    if subject.op == '&':
        a, b = subject.args
        if literal(a) is not None:
            a, b = b, a
        mask = literal(b)
    elif subject.op in ('bits', 'field'):
        a, offset, length = subject.args
        if subject.op == 'field':
            offset, length = length.start, length.end - length.start
        mask = ((1 << length) - 1) << offset
        k <<= offset
    else:
        return
    table, key = env.place(a)
    if mask is None or key not in table:
        return
    old = table[key]
    if old.ref.domain is not None:
        return
    if k == 0 and op in ('<=', '>'):
        op = '==' if op == '<=' else '!='
    if op == '!=' and mask.bit_count() == 1 and k in (0, mask):
        op, k = '==', mask ^ k
    if op != '==':
        return
    zeros = old.zeros | (mask & ~k)
    ones = old.ones | k
    lo, hi = max(old.lo, ones), min(old.hi, ((1 << old.w) - 1) & ~zeros)
    if k & ~mask or zeros & ones or lo > hi:
        env.dead = True
        return
    table[key] = replace(old, lo=lo, hi=hi, zeros=zeros, ones=ones)


def narrow_pair(env, cond, op, left, right):
    """Intersect stable names with proven outer bounds from one evaluation."""
    if left.ref == right.ref:
        # A self-comparison gives no new numerical bounds. Check an
        # impossible arm under its original facts, in either operand order.
        env.dead |= op in ('<', '>', '!=')
        return
    for node, value, other, relation in (
        (cond.args[0], left, right, op),
        (cond.args[1], right, left, op.translate(str.maketrans('<>', '><'))),
    ):
        if node.op != 'name':
            continue
        old = env.names.get(node.t.s)
        if old is None or old.ref != value.ref:
            continue
        lo, hi = old.lo, old.hi
        if relation in ('>', '>=', '=='):
            lo = max(lo, other.lo + int(relation == '>'))
        if relation in ('<', '<=', '=='):
            hi = min(hi, other.hi - int(relation == '<'))
        if relation == '!=' and other.lo == other.hi:
            lo += int(lo == other.lo)
            hi -= int(hi == other.lo)
        if lo > hi:
            env.dead = True
        elif (lo, hi) != (old.lo, old.hi):
            origin = Note(cond.t, f'{node.t.s} limited to {lo}..{hi} by comparison with {other.interval}')
            env.names[node.t.s] = replace(old, lo=lo, hi=hi, origin=origin)


def narrow_alternatives(env, condition, truth):
    """Project a list of patterns on one integer binding, without visiting the arm."""
    pending = [condition]
    spans = []
    name = None
    while pending:
        test = pending.pop()
        if test.op == 'either':
            pending.extend(test.args)
            continue
        if test.op == 'in':
            subject, first, last = test.args
        elif test.op == '==':
            subject, item = test.args
            first = last = literal(item)
            if first is None:
                return
        else:
            return
        subject = pattern_origin(subject)
        if subject.op != 'name' or name is not None and subject.t.s != name:
            return
        name = subject.t.s
        spans.append((first, last))
    old = env.names.get(name)
    if not old or fm.real(old.ref.domain):
        return
    if not truth:
        # Walk the gaps once. Subtracting individual labels in source order
        # loses a boundary when a later label closes an earlier gap.
        gaps = []
        cursor = old.lo
        for first, last in sorted(spans):
            gaps.append((cursor, first - 1))
            cursor = max(cursor, last + 1)
        gaps.append((cursor, old.hi))
        spans = gaps
    pieces = []
    for first, last in spans:
        lo, hi = max(first, old.lo), min(last, old.hi)
        if lo <= hi:
            pieces.append(replace(old, lo=lo, hi=hi))
    if pieces:
        env.names[name] = Value.joined(pieces, old.ref, old.origin)
    else:
        env.dead = True


def narrow(env, cond, truth, uses=None):
    # Refine the value currently bound to this name on one edge. Impossible
    # edges are still type checked and retain all linear obligations.
    edge = 'true' if truth else 'false'
    env.path.append(Note(cond.t, f'{edge} branch of this condition'))
    if cond.op == '!':
        narrow(env, cond.args[0], not truth, uses)
        return
    if cond.op == 'const' and cond.args[0].width == 1:
        env.dead |= cond.args[0].value != truth
        return
    if cond.op == 'name':
        value = env.names.get(cond.t.s)
        if value and value.w == 1:
            if value.lo <= int(truth) <= value.hi:
                env.names[cond.t.s] = replace(value, lo=int(truth), hi=int(truth))
            else:
                env.dead = True
            # As with the spelled-out condition, the arm is checked under
            # each forced test, including when another test contradicts it.
            for test in value.evidence[truth] or ():
                if (source := env.names.get(test.subject)) and source.ref == test.version:
                    if uses is not None:
                        uses[test.predicate, test.version, test.truth] = None
                    narrow(env, test.condition, test.truth)
        return
    if pair := compared_flag(cond, truth):
        narrow(env, *pair, uses)
        return
    if cond.op == 'choice' or (cond.op == 'select' and cond.t.s in ('&&', '||')):
        if flag := single_flag(cond):
            narrow(env, flag, truth, uses)
            return
        # A when or a surrounding ==/!= materialized this condition as a value.
        # Project the existing tests without executing either operand again.
        for test in flag_outcome(env, cond, truth) or ():
            if uses is not None:
                uses[test.predicate, test.version, test.truth] = None
            narrow(env, test.condition, test.truth)
        return
    if cond.op == 'either':
        narrow_alternatives(env, cond, truth)
        return
    if cond.op in ('in', '!in'):
        arg, first, last = cond.args
        table, key = env.place(arg)
        if key not in table:
            return
        old = table[key]
        if not interval_fits(old.w, old.ref.domain, first, last):
            return
        lo, hi, excluded = old.lo, old.hi, old.excluded
        if truth == (cond.op == 'in'):
            lo, hi = max(lo, first), min(hi, last)
        else:
            # Keep the hull of the complement. In particular a hole in
            # the middle cannot move either endpoint.
            if first <= lo:
                lo = max(lo, last + 1)
            if last >= hi:
                hi = min(hi, first - 1)
            if sm.signed(old.ref.domain):
                if first <= 0 <= last:
                    excluded |= sm.ZERO
                if first <= -1 <= last:
                    excluded |= sm.NEG_ONE
        if lo > hi:
            env.dead = True
        else:
            table[key] = replace(old, lo=lo, hi=hi, excluded=excluded)
            env.path[-1] = Note(cond.t, f'{edge} branch gives {arg.t.s} range {lo}..{hi}')
        return
    if cond.op in ('is', '!is'):
        arg, domain = cond.args
        table, key = env.place(arg)
        if key in table:
            old = table[key]
            if old.ref.domain is None and old.w == domain.width:
                if truth == (cond.op == 'is'):
                    table[key] = replace(
                        old,
                        cast=domain,
                        origin=Note(cond.t, f'{arg.t.s} is a {domain.name.s} on this path'),
                    )
                elif old.cast == domain:
                    env.dead = True
        return
    if cond.op not in CMP:
        return
    a, b = cond.args
    op = cond.op
    if a.op in ('lit', 'const'):
        a, b = b, a
        op = {'==': '==', '!=': '!=', '<': '>', '>': '<', '<=': '>=', '>=': '<='}[op]
    k = literal(b)
    op = op if truth else {'==': '!=', '!=': '==', '<': '>=', '>': '<=', '<=': '>', '>=': '<'}[op]
    if k is None:
        env.remember_order(a, b, op)
        pair, env.comparison = env.comparison, None
        if pair is not None and pair[0] is cond:
            narrow_pair(env, cond, op, *pair[1:])
            env.remember_extent(a, b, op)
        return
    table, key = env.place(a)
    if key not in table:
        masked_edge(env, a, op, k)
        return
    old = table[key]
    if fm.real(old.ref.domain):
        return
    lo, hi = old.lo, old.hi
    if op in ('>=', '>', '=='):
        lo = max(lo, k + int(op == '>'))
    if op in ('<=', '<', '=='):
        hi = min(hi, k - int(op == '<'))
    if op == '!=':
        if lo == k:
            lo += 1
        if hi == k:
            hi -= 1
    if lo <= hi:
        excluded = old.excluded
        if op == '!=' and sm.signed(old.ref.domain):
            excluded |= sm.excluded(k)
        table[key] = replace(old, lo=lo, hi=hi, excluded=excluded)
        env.path[-1] = Note(cond.t, f'{edge} branch gives {a.t.s} {op} {k}, range {lo}..{hi}')
    else:
        env.dead = True
        env.path[-1] = Note(cond.t, f'{edge} branch contradicts {a.t.s} in {old.interval}, '
                                    'the branch is still checked')


class Checker:
    def __init__(self, p, widths, target, functions=None):
        self.p, self.widths, self.target = p, widths, target
        self.functions = functions or {}
        self.budget = (0, 0)
        self.charges = Charges()
        self.steps = 0
        self.resources = {}
        self.linear = {}
        self.order = ()
        self.effects = {}
        self.blocks = []
        self.current = 'entry'
        self.instructions = []
        self.tmp = self.label = 0
        self.value_depth = 0
        self.statement_rhs = None
        self.trace = None
        self.numbers = {}

    def fresh(self, width, domain=None):
        self.tmp += 1
        return Ref(f't{self.tmp}', width, domain)

    def operation(self, token, op, width, args, *, resource=None, spans=(), domain=None,tested=None):
        ref = self.fresh(width, domain)
        self.instructions.append(Compute(token, op, ref, tuple(args), resource, tuple(spans),tested))
        return ref

    def labels(self):
        self.label += 2
        return f'b{self.label-1}', f'b{self.label}'

    def terminate(self, end):
        self.blocks.append(Block(self.current, tuple(self.instructions), end))
        self.instructions = []

    def check_name(self, env, t):
        if t.s in env.names or t.s in self.resources or t.s in self.p.aliases:
            t.fail('E11', 'duplicate name or shadowing')

    def resource(self, t, kinds, effect=None):
        if t.s not in self.resources or self.resources[t.s].kind not in kinds:
            t.fail('E20', f'expected {", ".join(kinds)} resource')
        if effect and (effect, t.s) not in self.effects:
            t.fail('E21', f'missing effect {effect}({t.s})')
        return self.resources[t.s]

    def function(self):
        env = State({}, {}, set(), [])
        if self.p.compute and any(t.kind not in ('int', 'view') for _,t in self.p.params):
            self.p.name.fail('E18','compute cannot share an atomic or linear protocol')
        if not self.p.fp and (fm.real(self.p.returns) or any(has_fp_type(t) for _, t in self.p.params)):
            self.p.name.fail('E18', 'floating signature requires uses [fp]')
        if self.p.fp and any(t.kind in ('slot','receipt','signal') for _,t in self.p.params):
            self.p.name.fail('E18', 'fp is not allowed in an atomic or linear protocol')
        if self.p.name.s in {'memset','memcpy','memmove','memcmp','bzero','bcopy','bcmp'} or self.p.name.s.startswith('__'):
            self.p.name.fail('E06', 'reserved runtime symbol')

        for i, (name, ty) in enumerate(self.p.params):
            self.check_name(env, name)
            if self.p.internal and ty.kind != 'int' and not (
                ty.kind == 'view' and (ty.mode == 'loan' or self.p.effectful and ty.mode == 'edit')
            ):
                if self.p.effectful:
                    name.fail('E77', 'internal procedures accept words, loan and edit parameters')
                name.fail('E77','internal functions accept words and shared loans')
            if self.target == 'wasm32' and ty.kind in ('slot', 'receipt', 'signal'):
                name.fail('E07', 'no linear or atomic resources in the single-threaded wasm32 profile')
            if ty.kind == 'int':
                env.names[name.s] = top(Ref(f'p{i}', ty.width, ty.domain))
            else:
                self.resources[name.s] = ty
                if ty.kind in ('slot', 'receipt'):
                    if self.linear and self.p.order is None:
                        name.fail('E22', 'multiple linear endpoints require ordered [...] after uses',
                                  notes=[Note(next(iter(self.linear.values())), 'first linear endpoint')])
                    self.linear[name.s] = name
        self.order = tuple(self.linear)
        if self.p.order is not None:
            self.order = tuple(t.s for t in self.p.order)
            if (not self.linear or len(self.order) != len(self.linear)
                    or set(self.order) != self.linear.keys()):
                self.p.name.fail('E60', 'ordered must list each linear endpoint exactly once',
                                 notes=[Note(t, f'expected {t.s}') for t in self.linear.values()])
        for t, name, code in self.p.effects:
            ty=self.resource(name, EFFECTS[t.s])
            if t.s=='write' and not ty.writable:
                name.fail('E98','write requires own or edit memory')
            key = t.s, name.s
            if key in self.effects:
                t.fail('E23', 'duplicate effect')
            if code is not None and code >= 1 << self.p.result:
                t.fail('E10', 'success code exceeds result type')
            self.effects[key] = code
        for alias, (parent, ty) in self.p.slices.items():
            self.resources[alias] = ty
            if ('read', parent) in self.effects:
                self.effects['read', alias] = None
            if ty.writable and ('write', parent) in self.effects:
                self.effects['write', alias] = None
        for name in self.order:
            effect = 'publish' if self.resources[name].kind == 'slot' else 'consume'
            if (effect, name) not in self.effects:
                self.p.name.fail('E21', f'missing {effect}({name}) on CODE contract',
                                 notes=[Note(self.linear[name], 'linear endpoint declared here')])
        for clause in self.p.requires:
            self.assume(env,clause)
        env.cells.update(contract_cells(self.p, self.p.requires))
        self.block(env, self.p.body, self.p.name)
        return Graph(tuple(self.blocks))

    def assume(self, env, condition):
        # Refine only direct input bounds. Full predicates are checked by Z3.
        pending = [condition]
        while pending:
            cond = pending.pop()
            if cond.op == '&&':
                pending.extend(reversed(cond.args))
            elif cond.op in ('is', '!is') or cond.op in ('in', '!in') and cond.args[0].op == 'name':
                narrow(env, cond, True)
            elif cond.op in CMP and any(n.op == 'name' and n.t.s in env.names for n in cond.args):
                narrow(env, cond, True)

    def statement_value(self, env, rhs, expected):
        # An effectful call is a sequence point. Never hide a mutation in
        # another argument or inside a lazy operand of a larger expression.
        prior = self.statement_rhs
        self.statement_rhs = rhs
        try:
            return self.value(env, rhs, expected)
        finally:
            self.statement_rhs = prior

    def value(self, env, n, expected=None, *, representation=False):
        domain = expected if isinstance(expected, Domain) else None
        width = domain.width if domain else expected
        if self.value_depth >= MAX_DEPTH:
            n.t.fail('E90', 'expression nesting limit exceeded')
        if not self.value_depth and env.predicates:
            # Saved conditions already own their SSA references. Only the
            # current expression needs a temporary node-to-definition map.
            env.predicates.clear()
        self.value_depth += 1
        try:
            if n.op in ('choice', 'select'):
                v = self.choice(env, n, expected)
            else:
                v = self.compute(env, n, domain if sm.signed(domain) or fm.real(domain) else width)
        finally:
            self.value_depth -= 1
        # Each read has a fresh SSA definition. Only facts can survive
        # re-reading a stable place during the same ownership interval.
        if n.op in ('member', 'index', 'row_field'):
            table, key = env.place(n)
            if key is not None:
                v = replace(table.get(key, v), ref=v.ref)
                table[key] = v
        if v.cast and not representation:
            v = replace(v, ref=replace(v.ref, domain=v.cast), cast=None)
        if fm.real(v.ref.domain) and not self.p.fp:
            n.t.fail('E18', 'floating expression requires uses [fp]')
        if width is not None and v.w != width and 1 in (width, v.w):
            def label(w, d):
                return d.name.s if d else 'bool' if w == 1 else f'u{w}'

            code = 'E55' if domain != v.ref.domain else 'E12'
            hint = (
                'Use true or false, or compare the value explicitly.'
                if width == 1
                else 'Use when (flag) to select a result of the declared type.'
            )
            n.t.fail(code, f'expected {label(width, domain)}, got {label(v.w, v.ref.domain)}', hint=hint)
        if expected is not None and domain != v.ref.domain:
            want = domain.name.s if domain else f'u{width}'
            got = v.ref.domain.name.s if v.ref.domain else f'u{v.w}'
            notes = [
                Note(d.name, f'{d.kind} {d.name.s} declared here')
                for d in (domain, v.ref.domain)
                if d and not (fm.real(d) or sm.signed(d))
            ]
            hint = None
            if domain == F32 and n.op == 'name' and isinstance(v.origin, DefaultChoice):
                hint = (
                    f"The when literals defaulted to f64. Use 'let {n.t.s}: float = when ...' "
                    "to type the branches as f32."
                )
            elif fm.real(domain) or fm.real(v.ref.domain):
                hint = 'Match the numeric types explicitly. A floating conversion may round the value.'
            elif not notes:
                hint = 'Use an integer conversion with a proven range or a typed fit with else.'
            env.fail(n.t, 'E55', f'expected {want}, got {got}', v, notes=notes, hint=hint)
        if expected is not None and v.w != width:
            n.t.fail('E12', f'type mismatch: expected {width} bits, got {v.w}')
        self.widths[id(n)] = v.w
        if v.w == 1 and (n.op in CMP or n.op in ('in', '!in', 'is', '!is', 'either')):
            env.predicates[id(n)] = v.ref
        if sm.signed(v.ref.domain) or fm.real(v.ref.domain):
            self.numbers[id(n)] = v.ref.domain
        if self.trace is not None and n.op == 'lit' and n.loop is not None:
            self.trace.literal(n, v.ref)
        return v

    def decision(self, env, condition, at, attempt=None):
        """Return two pending labels with their facts. Consume the incoming state.

        For && only a true left operand enters the right expression. For ||
        only a false one does. Join the other two exits before checking the
        continuation, so a long condition never duplicates its body.
        """
        if not logical_test(condition):
            test = self.value(env, condition, 1)
            if attempt is not None and self.trace is not None:
                self.trace.test(self, *attempt, env, test.ref)
            yes, no = self.labels()
            negative, positive = {}, {}
            other = env.fork()
            narrow(other, condition, False, negative)
            narrow(env, condition, True, positive)
            if negative or positive:
                # Liveness is shared, but each edge must consume only its own
                # tests in source order. The CFG can infer a stronger outcome
                # than the source checker, especially on contradictory paths.
                uses = {}
                edges = tuple(
                    tuple((uses.setdefault((pred, word), len(uses)), bit) for pred, word, bit in row)
                    for row in (negative, positive)
                )
                self.terminate(Branch(at, test.ref, yes, no, tuple(uses), edges))
            else:
                self.terminate(Branch(at, test.ref, yes, no))
            return (yes, env), (no, other)

        if self.value_depth >= MAX_DEPTH:
            condition.t.fail('E90', 'expression nesting limit exceeded')
        self.value_depth += 1
        try:
            self.widths[id(condition)] = 1
            if condition.op == '!':
                no, yes = self.decision(env, condition.args[0], at)
            else:
                first, a, b = condition.args
                conjunction = condition.t.s == '&&'
                left = self.decision(env, first, condition.t)
                self.current, active = left[0 if conjunction else 1]
                right = self.decision(active, a if conjunction else b, condition.t)
                skipped = 1 if conjunction else 0
                edges = dict((left[skipped], right[skipped]))
                self.label += 1
                join = f'b{self.label}'
                for label in edges:
                    self.current = label
                    self.terminate(Jump(condition.t, join))
                shared = join, self.merge(env, edges, condition.t)
                yes, no = (right[0], shared) if conjunction else (shared, right[1])
            if attempt is not None and self.trace is not None:
                # The test already branched. A compact retry will redirect
                # the two pending blocks without re-evaluating the condition.
                self.current = no[0]
                self.trace.test(self, *attempt, env, yes[0])
            return yes, no
        finally:
            self.value_depth -= 1

    def choice(self,env,n,expected):
        if n.op=='choice':
            binder,subject,annotation,tree=n.args
            if binder:
                self.check_name(env,binder)
                v=self.value(env,subject,annotation)
                bound=self.operation(binder,'bind',v.w,[v.ref],domain=v.ref.domain)
                if v.w == 1:
                    v = replace(v, evidence=flag_evidence(env, subject))
                env.names[binder.s]=replace(v,ref=bound)
            result=self.value(env,tree,expected)
            if binder:
                del env.names[binder.s]
            return result
        condition,yes,no=n.args
        if n.t.s in ('&&', '||'):
            if flag := single_flag(n):
                value = self.value(env, flag, 1)
                for child in n.args:
                    self.widths[id(child)] = 1
                return value
            expected = 1
        edges = self.decision(env.fork(), condition, n.t)
        paths=[]
        for i, branch in enumerate((yes, no)):
            self.current, path = edges[i]
            v=self.value(path,branch,expected)
            expected=v.ref.domain or v.w
            paths.append((self.current,path,v))
            if not i:
                self.label+=1
                join=f'b{self.label}'
            self.terminate(Jump(n.t,join))
        self.current=join
        a = paths[0][2]
        env.observed=paths[0][1].observed & paths[1][1].observed
        ref=self.fresh(a.w,a.ref.domain)
        self.instructions.append(ScalarPhi(n.t,'$when',ref,tuple((p,v.ref) for p,_,v in paths)))
        live = [value for _, path, value in paths if not path.dead]
        return Value.joined(live or [value for _, _, value in paths], ref, None)

    def compute(self, env, n, expected):
        t, op, args = n.t, n.op, n.args
        if op == '!':
            x = self.value(env, args[0], 1)
            return Value(self.operation(t, op, 1, [x.ref]), 1 - x.hi, 1 - x.lo)
        if op in ('in', '!in'):
            subject, lo, hi = args
            x = self.value(env, subject)
            d = x.ref.domain
            if x.w == 1 or fm.real(d):
                t.fail('E12', 'range membership requires an integer')
            if d and not sm.signed(d):
                t.fail('E55', 'use the underlying integer for range membership')
            if not interval_fits(x.w, d, lo, hi):
                t.fail('E10', 'range endpoint outside the tested integer type')
            return top(self.operation(t, op, 1, [x.ref, Ref(lo, x.w, d), Ref(hi, x.w, d)]))
        if op == 'either':
            values=[self.value(env,arg,1).ref for arg in args]
            return top(self.operation(t,op,1,values))
        if op in ('is','!is','wrap'):
            arg,domain=args
            # A later attempt may test a word already narrowed on the previous
            # true edge. Membership always tests its original representation.
            x = self.value(env, arg, domain.width, representation=op != 'wrap')
            if op!='wrap':
                return top(self.operation(t,op,1,[x.ref],tested=domain))
            if not domain.low<=x.lo<=x.hi<=domain.high:
                env.fail(t,'E91',f'{domain.name.s} needs {domain.low}..{domain.high}, got {x.interval}',x)
            return replace(x,ref=self.operation(t,op,x.w,[x.ref],domain=domain))
        if op=='unbox':
            x=self.value(env,args[0])
            domain=x.ref.domain
            if not domain or not domain.value_class or domain.member!=t.s:
                env.fail(t,'E91',f'no value class field {t.s} on this path',x)
            return Value(self.operation(t,op,x.w,[x.ref]),domain.low,domain.high)
        if op in ('reference', 'edit_ref'):
            t.fail('E77','borrow is only valid as a call argument')
        if op == 'call':
            callee = self.functions.get(t.s)
            if callee is None:
                if t.s in ('reads', 'observed', 'before'):
                    t.fail('E70', 'acquire history is available only in ensures')
                t.fail('E78',f'unknown or unavailable function {t.s}')
            fn = callee.procedure
            if fn.effectful and (self.statement_rhs is not n or self.p.internal and not self.p.effectful):
                t.fail('E77', 'use an internal procedure as a complete binding, assignment or return in a proc')
            if fn.fp and not self.p.fp:
                t.fail('E18', 'a call to an fp helper requires uses [fp]')
            if fn.compute and not self.p.compute:
                t.fail('E21', 'a call to a compute helper requires uses [compute]')
            if len(args)!=len(fn.params):
                t.fail('E77',f'{t.s} expects {len(fn.params)} arguments, got {len(args)}',
                       notes=[Note(fn.name,'declared here')])
            actual = []
            borrows = {}
            changes = []
            for arg, (formal, ty) in zip(args, fn.params, strict=True):
                if ty.kind == 'int':
                    actual.append(self.value(env,arg,ty.domain or ty.width).ref)
                    continue
                mutable = ty.mode == 'edit'
                if arg.op != ('edit_ref' if mutable else 'reference'):
                    arg.t.fail('E77', 'pass &mut object for an edit parameter' if mutable
                               else 'pass &object for a loan parameter')
                source = arg.args[0]
                offset = span = None
                if len(arg.args) == 2:
                    offset = self.value(env, arg.args[1])
                    if offset.ref.domain:
                        source.fail('E55', 'a borrowed row needs an unsigned index')
                    if offset.w == 1:
                        source.fail('E24', 'a boolean cannot select a row')
                    span = offset.lo, offset.hi + 1
                root = env.rights.check(self.p, source, source.s, 'write' if mutable else 'loan', span)
                obj=self.resources.get(root)
                if offset is not None:
                    if (not obj or obj.kind != 'view' or not obj.block or ty.block or ty.buffer
                            or not ty.record or obj.record != ty.record):
                        source.fail('E77', 'borrow one row of a block with the declared record type')
                    if offset.hi >= obj.size:
                        env.fail(source, 'E24', f'borrow index not proven within 0..{obj.size-1}', offset)
                elif not obj or obj.kind != 'view' or replace(obj, mode=ty.mode) != ty:
                    source.fail('E77', 'borrow requires the declared object type and extent')
                if mutable and not obj.writable:
                    source.fail('E95', 'exclusive call borrow needs a writable object')
                for prior, region in borrows.get(root, ()):
                    if not mutable and not prior.mutable:
                        continue
                    if span and region and (span[1] <= region[0] or region[1] <= span[0]):
                        continue
                    source.fail('E95', 'overlapping arguments to a mutable call',
                                notes=[Note(prior.token, 'first borrow here')])
                needs = {'write'} if mutable else {'read'}
                needs.update(effect.s for effect, name, _ in fn.effects if name.s == formal.s)
                for effect in sorted(needs):
                    if (effect, root) not in self.effects:
                        source.fail('E21', f'passing {source.s} requires {effect}({root})')
                if mutable:
                    fields = fn.write_fields.get(formal.s)
                    allowed = self.p.write_fields.get(root)
                    if allowed is not None and any(
                        op.s == 'write' and name.s == formal.s for op, name, _ in fn.effects
                    ):
                        required = fields if fields is not None else set(range(ty.cells))
                        if not required <= allowed:
                            source.fail('E21', f'call to {t.s} may write outside the declared fields of {root}',
                                        notes=[Note(formal, 'callee edit parameter')])
                    changes.append((root, fields, span))
                borrow = LoanRef(source, root, mutable, offset.ref if offset is not None else None)
                borrows.setdefault(root, []).append((borrow, span))
                actual.append(borrow)
            for root, fields, span in changes:
                env.invalidate(self.p, root, members=fields, span=span)
            if fn.effectful:
                edits = {name.s: arg for (name, ty), arg in zip(fn.params, actual, strict=True)
                         if ty.mode == 'edit'}
                for (formal, index), fact in contract_cells(fn, fn.ensures).items():
                    loan = edits[formal]
                    if loan.row is not None:
                        if type(loan.row.key) is not int:
                            continue
                        index = (loan.row.key, index)
                    env.cells[loan.token.s, index] = fact
            self.charges.call(t)
            self.budget = charge_call(t, self.budget, callee.budget, self.p.call_limit,
                                      lambda: self.charges.notes(self.functions))
            self.steps = charge_steps(t, self.steps + callee.steps)
            ref=self.operation(t,op,fn.result,actual,resource=t.s,domain=fn.returns)
            return Value(
                ref,
                *callee.bounds,
                Note(fn.name, 'result range follows from the verified signature'),
                excluded=callee.result_excluded,
            )
        if op == 'const':
            c, = args
            return Value(Ref(c.value, c.width, c.domain), c.value, c.value,
                         Note(c.name, 'constant declared here'))
        if op in ('code','raw'):
            value = self.value(env, args[0])
            if sm.signed(value.ref.domain) or fm.real(value.ref.domain):
                t.fail('E55', 'numeric values are not nominal codes')
            if value.ref.domain and value.ref.domain.value_class:
                t.fail('E91',f'use .{value.ref.domain.member} to read the underlying value')
            if op == 'raw' and not (value.ref.domain and value.ref.domain.address):
                t.fail('E58','raw() expects a typed address')
            if op == 'code' and value.ref.domain and value.ref.domain.address:
                t.fail('E58','use raw() to inspect an address')
            if not value.ref.domain:
                t.fail('E55', 'code() expects an enum or error value')
            return replace(value, ref=self.operation(t, op, value.w, [value.ref]))
        if op == 'to_float':
            operand, target = args
            x = self.value(env, operand, target if operand.op == 'real' else None)
            if x.w == 1 or (x.ref.domain and not sm.signed(x.ref.domain) and not fm.real(x.ref.domain)):
                t.fail('E55', 'floating conversion requires a number')
            return top(self.operation(t, op, target.width, [x.ref], domain=target))
        if op == 'to_int':
            return self.convert(env, t, self.value(env, args[0]), args[1], checked=False)
        if op in fm.FUNCTIONS:
            x = self.value(env, args[0], expected if fm.real(expected) else None)
            if not fm.real(x.ref.domain):
                t.fail('E12', f'{op} requires a floating operand')
            if op in fm.PREDICATES:
                return top(self.operation(t, op, 1, [x.ref]))
            return top(self.operation(t, op, x.w, [x.ref], domain=x.ref.domain))
        if op == 'neg':
            x = self.value(env, args[0], expected)
            if fm.real(x.ref.domain):
                return top(self.operation(t, op, x.w, [x.ref], domain=x.ref.domain))
            if not sm.signed(x.ref.domain):
                t.fail('E12', 'unary minus requires a signed operand')
            if x.lo == x.ref.domain.low:
                env.fail(t, 'E16', 'negation may overflow at the signed minimum', x)
            return Value(self.operation(t, op, x.w, [x.ref], domain=x.ref.domain), -x.hi, -x.lo)
        if op == 'real' or op == 'lit' and isinstance(expected, Domain) and fm.real(expected):
            d = expected if isinstance(expected, Domain) and fm.real(expected) else F64
            if n.loop is not None:
                t.fail('E55', 'convert the loop index explicitly')
            try:
                bits = (fm.decimal(args[0], d.width) if op == 'real' else
                        fm.literal_integer(args[0], d.width, negative_zero=t.s == '-' and not args[0]))
            except ValueError as ex:
                t.fail('E10', str(ex))
            return top(Ref(bits, d.width, d))
        if op == 'lit':
            if expected is None and t.s == '-':
                expected = I64
            if isinstance(expected, Domain):
                k = args[0]
                if not expected.accepts(k):
                    t.fail('E10', f'literal outside {expected.name.s}')
                return Value(Ref(k, expected.width, expected), k, k)
            k, w = args[0], expected or 64
            if w == 1:
                t.fail('E10', 'expected bool, got an integer literal',
                       hint='Use true or false, or compare the value explicitly.')
            if t.s == '-' or not 0 <= k < 1 << w:
                t.fail('E10', 'literal requires a fitting unsigned type')
            return Value(Ref(k, w), k, k)
        if op == 'name':
            if t.s not in env.names:
                t.fail('E13', 'unknown scalar or attempted resource copy')
            return env.names[t.s]
        if op in ('bits', 'field'):
            if op == 'field':
                base, wire, field = args
                start, length = field.start, field.end - field.start
                x = self.value(env, base, wire.width)
            else:
                base, start, length = args
                x = self.value(env, base, expected.width if isinstance(expected, Domain) else expected)
            if x.ref.domain:
                t.fail('E55', 'use code() before extracting integer bits')
            if x.w == 1 or not length or start + length > x.w:
                t.fail('E14', 'field outside integer')
            mask = (1 << length) - 1
            r = self.operation(t, 'bits', x.w, [x.ref], spans=[(start, length)])
            return Value(r, 0, min(mask, x.hi >> start))
        if op == 'pack':
            wire, values = args
            parts, spans, lo, hi = [], [], 0, 0
            for field, rhs in values:
                v = self.value(env, rhs, wire.width)
                if v.hi > field.mask:
                    env.fail(rhs.t, 'E46', f'{wire.name.s}.{field.name.s} requires 0..{field.mask}, '
                             f'got {v.interval}', v, notes=[Note(field.name, 'field declared here')])
                start = field.start
                parts.append(v.ref)
                spans.append((start, field.end - start))
                # Disjoint fields and a proven fit make the OR a sum without carries.
                lo |= v.lo << start
                hi |= v.hi << start
            ref = self.operation(t, op, wire.width, parts, spans=spans)
            return Value(ref, lo, hi)
        if op == 'acquire':
            ty = self.resource(args[0], EFFECTS['acquire'], 'acquire')
            return top(self.operation(t, op, ty.width, [], resource=args[0].s))
        if op == 'member':
            root=env.rights.check(self.p,t,t.s,'read')
            ty = self.resource(replace(t,s=root), EFFECTS['read'], 'read')
            index, = args
            member = ty.element(index)
            if ty.kind == 'receipt':
                env.observed.add((root, index))
            return top(self.operation(t, op, member.width, [Ref(index, 32)],
                                      resource=root, domain=member.domain))
        if op in ('index', 'row_field'):
            root=env.rights.check(self.p,t,t.s,'read')
            ty = self.resource(replace(t,s=root), EFFECTS['read'], 'read')
            i = self.value(env, args[0])
            if i.ref.domain:
                t.fail('E55', 'use code() for an integer index')
            if i.w == 1 or i.hi >= ty.size:
                got = 'bool' if i.w == 1 else i.interval
                env.fail(t, 'E24', f'index not proven within 0..{ty.size-1}, got {got}', i)
            if ty.kind == 'receipt' and i.lo == i.hi:
                env.observed.add((root, i.lo))
            if op == 'row_field':
                field = ty.record.fields[args[1]]
                return top(
                    self.operation(
                        t, op, field.width, [i.ref, Ref(args[1], 32)], resource=root, domain=field.domain
                    )
                )
            return top(self.operation(t, op, ty.width, [i.ref], resource=root, domain=ty.domain))
        context = None if op in CMP else expected
        if context is None and args[0].op in ('lit','real') and args[1].op in ('lit','real') and (
                args[0].op == 'real' or args[1].op == 'real'):
            context = F64
        if context is None and args[0].op == args[1].op == 'lit' and '-' in (args[0].t.s, args[1].t.s):
            context = I64
        if args[0].op in ('lit','real') and context is None:
            b = self.value(env, args[1])
            a = self.value(env, args[0], b.ref.domain or b.w)
        else:
            a = self.value(env, args[0], context)
            b = self.value(env, args[1], a.ref.domain or a.w)
        if fm.real(a.ref.domain):
            if op in CMP:
                return top(self.operation(t, op, 1, [a.ref, b.ref]))
            if op not in fm.OPERATORS:
                t.fail('E12', f'{op} is not a floating operation')
            return top(self.operation(t, op, a.w, [a.ref, b.ref], domain=a.ref.domain))
        if a.ref.domain and not sm.signed(a.ref.domain) and op not in ('==', '!='):
            t.fail('E55', 'only equality is defined for nominal codes, use code() for integers')
        if a.w == 1 and op not in ('==', '!='):
            t.fail('E12', 'boolean operands only support equality and logical operators')
        if op in CMP:
            # Carry bounds with the branch, never re-evaluate either side.
            if (a.ref.domain is None or sm.signed(a.ref.domain)) and all(x.op not in ('lit', 'const') for x in args):
                env.comparison = (n, a, b)
            return top(self.operation(t, op, 1, [a.ref, b.ref]))
        if op == '-' and (a.ref == b.ref or (a.ref, b.ref, False) in env.ordered):
            lo, hi = max(0, a.lo - b.hi), a.hi - b.lo
            if a.ref == b.ref or (b.ref, a.ref, False) in env.ordered:
                lo = hi = 0
            elif (a.ref, b.ref, True) in env.ordered:
                lo = max(1, lo)
            maximum = a.ref.domain.high if a.ref.domain else (1 << a.w) - 1
            if not lo <= hi <= maximum:
                env.fail(t, 'E16', 'ordered difference may exceed the result type', a, b)
            return Value(self.operation(t, op, a.w, [a.ref, b.ref], domain=a.ref.domain), lo, hi)
        if sm.signed(a.ref.domain):
            if op in ('/', '%') and (a.ref, b.ref) in env.divisions:
                lo, hi = sm.division_range(op, (a.lo, a.hi), (b.lo, b.hi), a.w, b.excluded)
            else:
                lo, hi = sm.interval(op, a, b)
            if isinstance(lo, str):
                env.fail(t, lo, hi, a, b)
            return Value(self.operation(t, op, a.w, [a.ref, b.ref], domain=a.ref.domain), lo, hi)
        w, full = a.w, (1 << a.w) - 1
        lo, hi = 0, full
        if op == '+':
            lo, hi = env.sums.add(a.ref, b.ref, a.lo + b.lo, a.hi + b.hi)
        elif op == '-':
            lo, hi = a.lo - b.hi, a.hi - b.lo
        elif op == '*':
            lo, hi = a.lo * b.lo, a.hi * b.hi
        elif op in ('/', '%'):
            if not b.lo:
                env.fail(t, 'E17', f'divisor may be zero in {op}, got {b.interval}', b)
            lo, hi = quotient_bounds(op, a, b)
        elif op in ('>>', '<<'):
            if b.hi >= w:
                env.fail(t, 'E15', f'shift count requires 0..{w - 1}, got {b.interval}', b)
            if op == '>>':
                lo, hi = a.lo >> b.hi, a.hi >> b.lo
            else:
                lo, hi, zeros, ones = left_shift(a, b)
                return Value(self.operation(t, op, w, [a.ref, b.ref]), lo, hi, zeros=zeros, ones=ones)
        elif op == '&':
            hi = min(a.hi, b.hi)
            if literal(args[1]) is not None:
                lo, hi = a.ones & b.lo, min(hi, b.lo & ~a.zeros)
            elif literal(args[0]) is not None:
                lo, hi = b.ones & a.lo, min(hi, a.lo & ~b.zeros)
        if lo < 0 or hi > full:
            env.fail(t, 'E16', f'possible overflow in {op}, computed {lo}..{hi} outside u{w} '
                     f'(0..{full}). Use a guard, checked operation or {op}%', a, b)
        return Value(self.operation(t, op, w, [a.ref, b.ref]), lo, hi)

    def convert(self, env, at, operand, key, *, checked):
        source = operand.ref.domain
        if operand.w == 1 or source and not (sm.signed(source) or fm.real(source)):
            at.fail('E19', 'expected an integer or floating source')
        bounds = casts.source_bounds(operand, key, checked)
        if bounds is None:
            env.fail(at, 'E16', f'conversion to {key} may be undefined, use a typed fit with else', operand)
        width, target = INTEGER_TARGETS[key]
        result = self.operation(at, 'to_int', width, [operand.ref], domain=target)
        return Value(result, *bounds)

    def fit(self, env, st):
        name, source, key, failure = st.args
        self.check_name(env, name)
        x = self.value(env, source)
        if x.w == 1 or x.ref.domain and not (sm.signed(x.ref.domain) or fm.real(x.ref.domain)):
            st.t.fail('E19', 'expected an integer or floating source')
        # A volatile or computed operand has exactly one definition. The
        # successful conversion consumes that definition, not an AST copy.
        condition = self.operation(st.t, 'fits_' + key, 1, [x.ref])
        ok, bad = self.labels()
        self.terminate(Branch(st.t, condition, ok, bad))
        self.current = bad
        failed = env.fork()
        failed.path.append(Note(st.t, 'conversion is outside the destination type'))
        self.block(failed, failure, st.t)
        self.current = ok
        env.names[name.s] = self.convert(env, st.t, x, key, checked=True)

    def checked(self, env, st):
        name, left, right, failure, annotation = st.args
        self.check_name(env, name)
        op = st.t.s.removesuffix('_checked')
        domain = None
        if op in ('offset','distance'):
            x = self.value(env,left)
            if not x.ref.domain or not x.ref.domain.address:
                left.t.fail('E58',f'{st.t.s} expects a typed address')
            y = self.value(env,right,x.w if op == 'offset' else x.ref.domain)
            domain = x.ref.domain if op == 'offset' else None
            if annotation is not None and annotation != (domain or x.w):
                name.fail('E58','incorrect address operation result type')
        else:
            x,y = self.checked_integers(env,st,left,right,annotation)
            domain = x.ref.domain
        result = self.fresh(x.w,domain)
        bad, ok = self.labels()
        self.terminate(Checked(st.t, op, x.ref, y.ref, result, bad, ok))
        self.current = bad
        failed = env.fork()
        reason = 'division failure' if op in ('div', 'rem') else 'overflow'
        failed.path.append(Note(st.t, f'{reason} branch of {st.t.s}'))
        self.block(failed, failure, st.t)
        self.current = ok
        env.names[name.s] = top(result)
        if op in ('add', 'sub', 'mul'):
            if op == 'add':
                lo, hi = x.lo + y.lo, x.hi + y.hi
            elif op == 'sub':
                lo, hi = x.lo - y.hi, x.hi - y.lo
                if domain is None:
                    env.remember_order(left, right, '>=')
            else:
                corners = x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi
                lo, hi = min(corners), max(corners)
            limit = env.names[name.s]
            lo, hi = max(lo, limit.lo), min(hi, limit.hi)
            if lo <= hi:
                env.names[name.s] = Value(result, lo, hi)
        if op in ('div', 'rem'):
            symbol = '/' if op == 'div' else '%'
            bounds = (sm.division_range(symbol, (x.lo, x.hi), (y.lo, y.hi), x.w, y.excluded)
                      if sm.signed(domain) else quotient_bounds(symbol, x, y))
            env.names[name.s] = Value(result, *bounds)
            table, key = env.place(right)
            if key in table and sm.signed(domain):
                table[key] = replace(table[key], excluded=y.excluded | sm.ZERO)
                if all(n.op == 'name' and n.t.s not in env.mutable for n in (left, right)):
                    env.divisions |= {(x.ref, y.ref)}
            elif key in table and y.hi:
                table[key] = replace(table[key], lo=max(1, y.lo))
        env.path.append(Note(st.t, f'{st.t.s} succeeded, {name.s} has range {env.names[name.s].interval}'))

    def checked_integers(self, env, st, left, right, annotation):
        if annotation is None and left.op == right.op == 'lit' and '-' in (left.t.s, right.t.s):
            annotation = I64
        if isinstance(annotation, Domain) and not sm.signed(annotation):
            st.t.fail('E55', 'checked arithmetic requires integer operands')
        if left.op == 'lit' and annotation is None:
            y = self.value(env, right)
            x = self.value(env, left, y.ref.domain or y.w)
        else:
            x = self.value(env, left, annotation)
            y = self.value(env, right, x.ref.domain or x.w)
        if x.ref.domain and not sm.signed(x.ref.domain):
            st.t.fail('E55', 'checked arithmetic requires integer operands')
        if x.w == 1:
            st.t.fail('E12', 'integer operand required')
        return x,y

    def finish(self, env, st):
        env.rights.complete(self.p,st.t)
        if st.op == 'return':
            if self.linear:
                env.fail(st.t, 'E30', 'live linear resource on return: ' + ', '.join(self.order),
                         notes=[Note(self.linear[n], f'{n} has no disposition') for n in self.order])
            result = self.statement_value(env, st.args[0], self.p.returns or self.p.result)
            self.terminate(Finish(st.t, st.op, result.ref, None))
            return
        if st.op == 'finish':
            actions, code = st.args
            actual = tuple(self.p.aliases.get(name.s,name.s) for _, name in actions)
            if not self.order or actual != self.order:
                env.fail(st.t, 'E61', f'expected finish order {list(self.order)}, got {list(actual)}',
                         notes=[Note(self.linear[n], f'position {i}: {n}')
                                for i, n in enumerate(self.order, 1)])
        else:
            endpoint, code = st.args
            if len(self.order) > 1:
                env.fail(st.t, 'E61', 'use finish [...] to resolve every linear resource')
            actions = ((st.t, endpoint),)

        via=tuple(arg.s for _,arg in actions) if self.p.aliases else ()
        actions=tuple((cmd,replace(arg,s=env.rights.check(self.p,arg,arg.s,'finish'))) for cmd,arg in actions)
        for command, endpoint in actions:
            effect = 'publish' if command.s in ('publish', 'cancel') else 'consume'
            self.resource(endpoint, EFFECTS[effect], effect)
        # One evaluation before any visible write. A final receipt read may be
        # part of the result expression.
        result = self.value(env, code, self.p.returns or self.p.result)
        for command, endpoint in actions:
            name, op = endpoint.s, command.s
            ty = self.resources[name]
            effect = 'publish' if ty.kind == 'slot' else 'consume'
            success = self.effects[effect, name]
            if op == effect:
                if result.lo != success or result.hi != success:
                    required = self.p.returns.label(success) if self.p.returns else str(success)
                    env.fail(command, 'E31', f'{effect} requires {required}, got {result.interval}', result,
                             notes=[Note(self.linear[name], f'{name} declared here')])
                present = env.pending if op == 'publish' else env.observed
                missing = [ty.field(i) for i in range(ty.size) if (name, i) not in present]
                if missing:
                    notes = ([Note(self.linear[name], f'{name} declared here')]
                             if ty.record or len(self.linear) > 1 else [])
                    if op == 'publish':
                        env.fail(command, 'E32', f'uninitialized fields {missing}', notes=notes)
                    env.fail(command, 'E38', f'receipt fields not read on every live path {missing}', notes=notes)
            elif result.lo <= success <= result.hi:
                required = self.p.returns.label(success) if self.p.returns else str(success)
                env.fail(command, 'E33', f'{op} range {result.interval} includes '
                         f'{effect} code {required}', result,
                         notes=[Note(self.linear[name], f'{name} declared here')])
        if st.op == 'finish':
            self.terminate(Finish(st.t, 'finish', result.ref, None,
                                  tuple((op.s, endpoint.s) for op, endpoint in actions),via))
        else:
            self.terminate(Finish(st.t, st.op, result.ref, endpoint.s,via=via))

    def merge(self, base, paths, token):
        """Join only live arms. Names introduced by either arm stay local."""
        left, *others = paths.values()
        if not others:
            left.names = {k: left.names[k] for k in base.names}
            left.mutable = base.mutable.copy()
            return left
        if any(not left.rights.compatible(p.rights) for p in others):
            base.fail(token, 'E97', 'ownership differs between continuing branches')
        right = next((p for p in others if left.pending.keys() != p.pending.keys()), None)
        if right is not None:
            yes = sorted(left.pending.keys() - right.pending.keys())
            no = sorted(right.pending.keys() - left.pending.keys())

            def label(name, i):
                ty = self.resources[name]
                return f'{name}.{ty.field(i)}' if ty.record else f'{name}[{i}]'

            notes = [
                Note(path.pending[key][0], f'{label(*key)} staged on only one path')
                for path, keys in ((left, yes), (right, no))
                for key in keys
            ]
            slot = (yes or no)[0][0]

            def indices(keys):
                return [self.resources[name].field(i) for name, i in keys if name == slot]

            base.fail(
                token,
                'E37',
                f'incompatible staged fields for {slot} at join, '
                f'only in true branch {indices(yes)}, only in false branch {indices(no)}',
                notes=notes,
            )
        result = base.fork()
        result.rights = left.rights.fork()
        result.observed = set.intersection(*(p.observed for p in paths.values()))
        live = [p for p in paths.values() if not p.dead]
        result.dead = not live
        if not live:
            live = list(paths.values())
        result.divisions = frozenset.intersection(*(p.divisions for p in live))
        result.ordered = frozenset.intersection(*(p.ordered for p in live))
        result.sums = SumLimits.join([p.sums for p in live])
        common = set.intersection(*(set(p.cells) for p in live))
        result.cells = {
            k: Value.joined([p.cells[k] for p in live], live[0].cells[k].ref, None) for k in common
        }
        result.path.append(
            Note(
                token,
                'both branches reach this continuation'
                if len(paths) == 2
                else f'{len(paths)} retry exits reach this continuation',
            )
        )
        for key, old in sorted(base.names.items()):
            values = [p.names[key] for p in live]
            a = values[0]
            lo, hi = min(v.lo for v in values), max(v.hi for v in values)
            origin = old.origin
            if any((v.lo, v.hi) != (a.lo, a.hi) for v in values[1:]):
                origin = Note(
                    token,
                    f'{key} joins {a.interval} and {values[1].interval} as {lo}..{hi}'
                    if len(values) == 2
                    else f'{key} joins {len(values)} paths as {lo}..{hi}',
                )
            ref = left.names[key].ref
            if any(p.names[key].ref != ref for p in others):
                if key not in base.mutable:
                    raise ValueError('immutable binding changed at join')
                ref = self.fresh(old.w, old.ref.domain)
                incoming = tuple((label, path.names[key].ref) for label, path in paths.items())
                self.instructions.append(ScalarPhi(token, key, ref, incoming))
            joined = Value.joined(values, ref, origin)
            if old.w == 1 and ref != a.ref:
                # The CFG verifier sees every incoming definition, including
                # edges that only the source interval analysis found dead.
                negative, positive = left.names[key].evidence
                for path in others:
                    row = path.names[key].evidence
                    negative = common_outcome(negative, row[0])
                    positive = common_outcome(positive, row[1])
                    if not negative and not positive:
                        break
                if negative or positive:
                    joined = replace(joined, evidence=(negative, positive))
            result.names[key] = joined
        for i in sorted(left.pending.keys() - base.pending.keys()):
            inputs = tuple((label, path.pending[i][1]) for label, path in paths.items())
            ref = inputs[0][1]
            if any(value != ref for _, value in inputs[1:]):
                ref = self.fresh(ref.width, ref.domain)
                self.instructions.append(Phi(token, i[0], i[1], ref, inputs))
            result.pending[i] = token, ref
        return result

    def retry(self, env, st):
        attempts, exhausted, failure = st.args
        paths = {}
        self.label += 1
        join = f'b{self.label}'
        current = env.fork()
        for body, test, condition in attempts:
            if self.trace is not None:
                self.trace.attempt(self, st, len(paths), current)
            step = self.block(current, body, st.t, fallthrough=True)
            if step is None:
                test.fail('E34', 'unreachable retry condition')
            yes, no = self.decision(step, condition, test, (st, len(paths)))
            for truth, (label, edge) in ((False, no), (True, yes)):
                edge.names = {key: edge.names[key] for key in env.names}
                edge.mutable = env.mutable.copy()
                self.current = label
                if truth:
                    current = edge
                else:
                    paths[label] = edge
                    self.terminate(Jump(test, join))
        if self.trace is not None:
            self.trace.failure(self, st, current, join)
        self.block(current, failure, exhausted)
        self.current = join
        return self.merge(env, paths, st.t)

    def conditional(self, env, st, edges, can_continue):
        paths = {}
        join = None
        for (label, path), arm in zip(edges, st.args[1:], strict=True):
            self.current = label
            live = self.block(path, arm, st.t, fallthrough=can_continue)
            if live is not None:
                # The actual predecessor may be the exit of a nested branch or guard.
                if join is None:
                    self.label += 1
                    join = f'b{self.label}'
                paths[self.current] = live
                self.terminate(Jump(st.t, join))
        if not paths:
            return None
        self.current = join
        return self.merge(env, paths, st.t)

    def open_slice(self, env, st):
        source, dest, offset, failure = st.args
        root, ty = self.p.slices[dest.s]
        parent = self.resources[root]
        if ty.writable and not parent.writable:
            source.fail('E95', 'slice_mut needs an exclusive backing object')
        effect = 'write' if ty.writable else 'read'
        if (effect, root) not in self.effects:
            source.fail('E21', f'missing effect {effect}({root})')
        value = self.value(env, offset)
        if value.ref.domain or value.w not in (32,64):
            offset.t.fail('E55', 'slice offset must be u32 or u64')
        maximum = parent.size - ty.size
        start = value.ref
        if failure is not None:
            # Bind once, including acquire and mutable expressions. Test the
            # offset before constructing the pointer, without adding length.
            start = self.operation(dest, 'bind', value.w, [start])
            test = self.operation(st.t, '<=', 1, [start, Ref(maximum, value.w)])
            yes, no = self.labels()
            self.terminate(Branch(st.t, test, yes, no))
            self.current = no
            self.block(env.fork(), failure, st.t)
            self.current = yes
            if value.lo > maximum:
                env.dead = True
        elif value.hi > maximum:
            offset.t.fail('E24', 'slice offset is not proved in bounds, add an else exit')
        env.rights.region(self.p, source, source.s, dest.s, min(value.lo, maximum), min(value.hi, maximum))
        if ty.writable:
            env.invalidate(self.p, root)
        env.invalidate(self.p, dest.s)
        self.instructions.append(Slice(st.t, source.s, dest.s, start))

    @staticmethod
    def refine_invariant(env, clauses):
        # A comparison may contribute interval bounds only if it is itself
        # an invariant (or a conjunct), never from the consequent of =>.
        pending = list(reversed(clauses))
        while pending:
            clause = pending.pop()
            if clause.op == '&&':
                pending.extend(reversed(clause.args))
            elif clause.op in ('in', '!in') and clause.args[0].op == 'name':
                narrow(env, clause, True)
            elif clause.op in CMP:
                a, b = clause.args
                if all(n.op == 'name' and n.t.s in env.names for n in (a,b)):
                    x, y = env.names[a.t.s], env.names[b.t.s]
                    if x.ref.domain is None and y.ref.domain is None and x.w == y.w and x.w != 1:
                        env.comparison = clause, x, y
                        narrow(env,clause,True)
                elif any(n.op == 'name' and n.t.s in env.names for n in (a,b)) and any(
                        n.op in ('lit','const') for n in (a,b)):
                    narrow(env,clause,True)

    def walk(self, env, st):
        index, count, statements, limit, clauses = st.args
        if any(ty.kind not in ('view','int') for _,ty in self.p.params):
            st.t.fail('E80', 'counted traversals require a computational procedure')
        self.check_name(env, index)
        stop = env.names[limit.s] if limit else Value(Ref(count,32),count,count)
        if stop.w != 32 or stop.ref.domain or stop.hi > count:
            st.t.fail('E83','induction needs a u32 upper bound within its limit')
        before, steps = self.budget, self.steps
        site_start = len(self.charges.sites)
        self.label += 1
        head = f'b{self.label}'
        predecessor = self.current
        self.terminate(Jump(st.t, head))
        self.current = head
        inner = env.fork()
        # A previous iteration cannot change a record member outside this
        # procedure's declared footprint. Keep only facts on the parameter
        # itself, without extending the lifetime of a borrowed alias.
        inner.cells = {
            key: value for key, value in inner.cells.items()
            if key[0] in self.p.write_fields and key[1] not in self.p.write_fields[key[0]]
        }
        inner.comparison = None
        counter = self.fresh(32)
        inner.names[index.s] = Value(counter, 0, stop.hi if clauses else count-1)
        carried = []
        for name in sorted(env.mutable):
            old = env.names[name].ref
            ref = self.fresh(old.width, old.domain)
            carried.append((name, old, ref))
            inner.names[name] = top(ref)
        captures = tuple((name, v.ref) for name,v in sorted(env.names.items())
                         if name not in env.mutable and not name.startswith('$')) if clauses else ()
        self.instructions.append(Walk(st.t,index,counter,stop.ref,count,predecessor,tuple(carried),
                                      clauses,captures))
        if clauses:
            # The positive edge visits one arbitrary iteration. The other
            # edge exits at the header, even if the body never ran.
            test = self.operation(st.t,'<',1,[counter,stop.ref])
            active,last = self.labels()
            self.terminate(Branch(st.t,test,active,last))
            self.current = active
            exit_state = inner.fork()
            exit_state.names[index.s] = Value(counter,stop.lo,stop.hi)
            inner.names[index.s] = Value(counter,0,max(0,stop.hi-1))
            inner.dead |= stop.hi == 0
            inner.sums.copy(counter, stop.ref, below=True)
            self.refine_invariant(inner,clauses)
            self.refine_invariant(exit_state,clauses)
        after = self.block(inner, statements, st.t, fallthrough=True)
        if after is None:
            st.t.fail('E80','counted traversal needs a path to the next iteration')
        if not after.rights.compatible(env.rights):
            st.t.fail('E95','ownership must be restored on each iteration')
        self.charges.close(site_start, count)
        self.budget = charge_walk(st.t, count, before, self.budget, self.p.call_limit,
                                  lambda: self.charges.notes(self.functions))
        self.steps = charge_steps(st.t, steps + count * (1 + self.steps - steps))
        updated = tuple(after.names[name].ref for name,_,_ in carried)
        if clauses:
            self.terminate(Step(st.t,head,updated))
            after = exit_state
        else:
            self.label += 1
            last = f'b{self.label}'
            self.terminate(Repeat(st.t, last, head, updated))
        self.current = last
        after.names = {name: after.names[name] for name in env.names}
        after.mutable = env.mutable.copy()
        return after

    def block(self, env, body, origin, *, fallthrough=False):
        done = False
        opened = []
        for position, st in enumerate(body):
            if done:
                st.t.fail('E34', 'statement after terminal operation')
            op, args = st.op, st.args
            if self.trace is not None:
                self.trace.start(self, st, env)
            if op == 'slice':
                self.open_slice(env, st)
                opened.append(args[1])
            elif op in ('move','drop','borrow'):
                source=args[0]
                dest=args[1].s if op!='drop' else None
                mode=st.t.s
                root=env.rights.change(self.p,self.resources,source,mode,source.s,dest)
                if mode in ('edit', 'move', 'drop'):
                    env.invalidate(self.p, root)
                self.instructions.append(Change(st.t,mode,source.s,dest,root))
                if op=='borrow':
                    live=self.block(env.fork(),args[2],st.t,fallthrough=True)
                    if live is None:
                        done=True
                    else:
                        live.rights.change(self.p,self.resources,st.t,'end',dest,None)
                        live.invalidate(self.p, root, alias=dest)
                        self.instructions.append(Change(st.t,'end',dest,None,root))
                        live.names={key:live.names[key] for key in env.names}
                        live.mutable=env.mutable.copy()
                        env=live
            elif op == 'walk':
                env = self.walk(env, st)
            elif op == 'retry':
                env = self.retry(env, st)
            elif op=='scope':
                index,statements,discard=args
                if index:
                    self.check_name(env,index)
                if discard:
                    # Check all static rules even if no iteration can execute.
                    dry=Checker(self.p,self.widths,self.target,self.functions)
                    dry.resources,dry.effects,dry.linear,dry.order=self.resources,self.effects,self.linear,self.order
                    dry.tmp=self.tmp
                    dry.budget = self.budget
                    dry.charges.sites = self.charges.sites.copy()
                    dry.steps = self.steps
                    dry.block(env.fork(),statements,st.t,fallthrough=True)
                    continue
                live=self.block(env.fork(),statements,st.t,fallthrough=True)
                if live is None:
                    done=True
                else:
                    live.names={key:live.names[key] for key in env.names}
                    live.mutable=env.mutable.copy()
                    env=live
            elif op=='limit':
                name,stop=args
                value=env.names[name.s]
                if value.w==1 or value.ref.domain or value.hi>stop:
                    env.fail(st.t,'E83',f'loop needs an integer upper bound <= {stop}, got {value.interval}',value)
                ref=self.operation(st.t,'limit',value.w,[value.ref,Ref(min(stop,(1<<value.w)-1),value.w)])
                env.sums.copy(ref, value.ref)
                env.names[name.s]=replace(value,ref=ref)
            elif op=='assign':
                name,rhs=args
                if name.s not in env.mutable:
                    name.fail('E82',f'{name.s} is not mutable')
                old=env.names[name.s]
                if old.w == 1 and OPS.get(rhs.op, 0) > 1:
                    name.fail('E82', 'a bool cannot receive an arithmetic or bitwise update')
                val=self.statement_value(env,rhs,old.ref.domain or old.w)
                if val.w == 1:
                    val = replace(val, evidence=flag_evidence(env, rhs))
                ref=self.operation(name,'bind',val.w,[val.ref],domain=val.ref.domain)
                env.names[name.s]=replace(val,ref=ref,origin=Note(name,'assigned here'))
            elif op in ('let','var'):
                name, rhs, annotation = args
                self.check_name(env, name)
                val = self.statement_value(env, rhs, annotation)
                if val.w == 1:
                    val = replace(val, evidence=flag_evidence(env, rhs))
                if op=='var':
                    env.mutable.add(name.s)
                ref = self.operation(name, 'bind', val.w, [val.ref], domain=val.ref.domain)
                if op == 'let' and rhs.op == 'name':
                    env.sums.copy(ref, val.ref)
                if fm.real(val.ref.domain):
                    note = DefaultChoice if (
                        op == 'let' and annotation is None and val.ref.domain == F64 and decimal_arms(rhs)
                    ) else Note
                    binding = note(name, f'{name.s} has type {val.ref.domain.name.s} here')
                else:
                    binding = Note(name, f'{name.s} bound to {rhs.op} with range {val.interval}')
                env.names[name.s] = replace(val, ref=ref, origin=binding)
            elif op == 'checked':
                self.checked(env, st)
            elif op == 'fit':
                self.fit(env, st)
            elif op=='store':
                name,i,rhs=args[:3]
                root=env.rights.check(self.p,name,name.s,'write')
                ty=self.resources.get(root)
                if not ty or not ty.writable or ('write',root) not in self.effects:
                    name.fail('E98','store needs own or edit memory and write permission')
                row = None
                if len(args) == 4:
                    offset = self.value(env,args[3])
                    if offset.ref.domain:
                        name.fail('E55', 'buffer store needs an unsigned index')
                    if not ty.buffer or offset.w == 1 or offset.hi >= ty.size:
                        env.fail(name,'E24',f'store index not proven within 0..{ty.size-1}',offset)
                    row = offset.ref
                if i>=ty.cells:
                    st.t.fail('E24','store outside object')
                if root in self.p.write_fields and i not in self.p.write_fields[root]:
                    name.fail('E21', f'write to {root}.{ty.field(i)} is outside the declared fields')
                field=ty.element(i)
                val=self.value(env,rhs,field.domain or field.width)
                # Only a single, layout-checked record has member indices
                # independent of a row or a slice. Invalidate all its aliases.
                members = {i} if ty.record is not None and not ty.block and not ty.buffer else None
                env.invalidate(self.p, root, members=members)
                self.instructions.append(Store(st.t,root,i,val.ref,name.s,row))
                if self.trace is not None and st.loop is not None:
                    self.trace.store(st, self.instructions[-1])
            elif op == 'stage':
                slot, i, rhs = args
                root=env.rights.check(self.p,slot,slot.s,'stage')
                ty = self.resource(replace(slot,s=root), EFFECTS['publish'])
                if i >= ty.size:
                    env.fail(st.t, 'E24', f'field {i} outside slot range 0..{ty.size-1}')
                key = root, i
                if key in env.pending:
                    env.fail(st.t, 'E35', f'field {ty.field(i)} already staged',
                             notes=[Note(env.pending[key][0], 'first staged here')])
                element = ty.element(i)
                val = self.value(env, rhs, element.domain or element.width)
                self.instructions.append(Stage(st.t, root, i, val.ref,slot.s if self.p.aliases else None))
                env.pending[key] = st.t, val.ref
            elif op in ('guard', 'if'):
                if op == 'guard':
                    (yes, env), (no, other) = self.decision(env, args[0], st.t)
                    self.current = no
                    self.block(other, args[1], st.t)
                    self.current = yes
                else:
                    edges = self.decision(env.fork(), args[0], st.t)
                    live = self.conditional(env, st, edges, fallthrough or position + 1 < len(body))
                    if live is None:
                        done = True
                    else:
                        env = live
            else:
                self.finish(env, st)
                done = True
            if self.trace is not None:
                self.trace.end(self, st, None if done else env)
        if not done:
            if fallthrough:
                for local in reversed(opened):
                    if local.s in env.rights.regions:
                        env.rights.change(self.p, self.resources, local, 'drop', local.s, None)
                        self.instructions.append(Change(local, 'drop', local.s, None, local.s))
                        env.invalidate(self.p, local.s)
                return env
            env.fail(origin, 'E36', 'all paths must return or resolve their linear resource')
        return None


class ModuleErrors(ValueError):
    """Only independent, fully parsed procedures can contribute multiple errors."""
    def __init__(self, errors):
        self.errors = tuple(errors)
        super().__init__('\n'.join(map(str, self.errors)))


def compile_source(source: str, target: str = 'aarch64', *, fuse_guards: bool = True,
                   keep_going: bool = False,loops='expand') -> Module:
    module, _ = compile_with_proofs(source, target, fuse_guards=fuse_guards, keep_going=keep_going,loops=loops)
    return module


def compile_with_proofs(source: str, target: str = 'aarch64', *, fuse_guards: bool = True,
                        keep_going: bool = False,loops='expand'):
    """Check all procedures and return proof snapshots for exactly this pass."""
    if type(fuse_guards) is not bool:
        raise ValueError('fuse_guards must be a boolean')
    if type(keep_going) is not bool:
        raise ValueError('keep_going must be a boolean')
    if target not in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
        raise ValueError(f'unknown target {target!r}')
    layouts={}
    if type(loops) is not str or loops!='expand':
        from loopir import Trace,policy
        policy(loops)
    source = normalize_source(source)
    procs, widths, graphs, proofs, functions = {}, {}, {}, [], {}
    numbers = {}
    parser = None
    try:
        parser = Parser(source)
        procedures = parser.module()
    except RecursionError:
        where = parser.cur if parser else Token('<eof>',1,1)
        error = AidError(where,'E90','source nesting exceeds Python stack limit')
        raise ModuleErrors([error]) if keep_going else error
    except AidError as error:
        if keep_going:
            raise ModuleErrors([error]) from error
        raise
    errors = []
    for p in procedures:
        try:
            if p.name.s in procs:
                p.name.fail('E11', 'duplicate procedure',
                            notes=[Note(procs[p.name.s].name,'first declaration')])
            procs[p.name.s] = p
            checker = Checker(p, widths, target, functions)
            if loops!='expand' and (p.loops or p.retries):
                checker.trace=Trace()
            graph = checker.function()
            numbers.update(checker.numbers)
            verified = verify_graph(p, graph, target, functions)
            if fuse_guards:
                candidate = optimize_prefix(p, graph)
                if candidate is not graph:
                    verified = verify_guard_fusion(p, graph, candidate, target, functions)
            if checker.budget != verified.budget or checker.steps != verified.steps:
                raise InvalidGraph(f'{p.name.s}: source and CFG call budgets differ')
            graphs[p.name.s] = verified.graph
            if checker.trace is not None:
                layouts[p.name.s]=checker.trace.freeze(p,verified.graph)
            if p.internal:
                functions[p.name.s] = verified
            if verified.proof is not None:
                proofs.append(verified.proof)
        except AidError as error:
            if parser.package:
                parser.package.explain(error)
            if not keep_going:
                raise
            errors.append(error)
        except RecursionError:
            error = AidError(p.name,'E90','expression nesting exceeds Python stack limit')
            if not keep_going:
                raise error
            errors.append(error)
    if errors:
        raise ModuleErrors(errors)
    if type(loops) is not str:
        loops.validate(procs.values())
    module = Module(procs, widths, parser.wires, graphs, target,
                    parser.constants, parser.domains, parser.records,parser.package,numbers,parser.workspaces)
    module._input = _BuildInput.capture(module, source,loops,layouts)
    return module, tuple(proofs)
