"""Translation validation of an acyclic, independently checked AID graph.

Each SSA definition and each reachability condition is shared by name. This
keeps sequential diamonds linear in the graph even when their paths multiply.
"""

from __future__ import annotations

from dataclasses import dataclass
from contextlib import contextmanager
from contextvars import ContextVar
from hashlib import sha256
import signedmath as sm
import floatmath as fm
import floatproof
import casts
import bufferproof
from syntax import INTEGER_TARGETS, interval_fits

from flow import Branch, Checked, Compute, Finish, Jump, Phi, ScalarPhi, Stage
import solver_bridge
from flow import Store,LoanRef,Slice,Walk,Repeat,Step
from syntax import MAX_DEPTH, I64, F64, AidError, Domain, Note, OUTCOMES, WRAPPING

# No session is active during ordinary single-target compilation.
_active_session = ContextVar('aid_proof_session', default=None)
_group_size = ContextVar('aid_proof_group_size', default=1)


@contextmanager
def group_claims(size):
    """Choose one finite schedule before any proof, scoped to this compilation."""
    if type(size) is not int or not 1 <= size <= 8:
        raise ValueError('claim groups must contain 1..8 conditions')
    token = _group_size.set(size)
    try:
        yield
    finally:
        _group_size.reset(token)

OPERATORS = {
    '+': 'bvadd',
    '-': 'bvsub',
    '*': 'bvmul',
    '/': 'bvudiv',
    '%': 'bvurem',
    '<<': 'bvshl',
    '>>': 'bvlshr',
    '&': 'bvand',
    '|': 'bvor',
    '^': 'bvxor',
    '==': '=',
    '!=': 'distinct',
    '<': 'bvult',
    '<=': 'bvule',
    '>': 'bvugt',
    '>=': 'bvuge',
}
ARITH = {'add': '+', 'sub': '-', 'mul': '*', 'offset': '+', 'distance': '-', 'div': '/', 'rem': '%'}
LOGIC = {'&&': 'and', '||': 'or', '=>': '=>'}
RELATIONS = {'==', '!=', '<', '>', '<=', '>='}


def word(k, width):
    if not 0 <= k < 1 << width:
        raise ValueError('out-of-range SMT literal')
    if width == 1:
        return 'true' if k else 'false'
    return f'(_ bv{k} {width})'


def interval_term(value, width, domain, low, high, negative):
    sign = 's' if sm.signed(domain) else 'u'
    a = word(low % (1 << width), width)
    b = word(high % (1 << width), width)
    term = f'(and (bv{sign}le {a} {value}) (bv{sign}le {value} {b}))'
    return f'(not {term})' if negative else term


def sort(width):
    return 'Bool' if width == 1 else f'(_ BitVec {width})'


def both(*terms):
    needed = [t for t in terms if t != 'true']
    if not needed:
        return 'true'
    return needed[0] if len(needed) == 1 else '(and ' + ' '.join(needed) + ')'


def any_of(terms):
    terms = list(terms)
    if not terms:
        return 'false'
    return terms[0] if len(terms) == 1 else '(or ' + ' '.join(terms) + ')'


def choose(items, fallback):
    result = fallback
    for test, value in reversed(items):
        result = f'(ite {test} {value} {result})'
    return result


SIGNED_OPS = {**OPERATORS, '/': 'bvsdiv', '%': 'bvsrem', '>>': 'bvashr',
              '<': 'bvslt', '<=': 'bvsle', '>': 'bvsgt', '>=': 'bvsge'}


def binary(op, a, b, domain=None):
    operators = SIGNED_OPS if sm.signed(domain) else OPERATORS
    return f'({operators[WRAPPING.get(op, op)]} {a} {b})'


def defined(op, a, b, w, domain=None):
    if sm.signed(domain):
        if op in ('+', '-', '*'):
            extra = w if op == '*' else 1
            extend = f'(_ sign_extend {extra})'
            exact = binary(op, f'({extend} {a})', f'({extend} {b})')
            return f'(= ({extend} {binary(op, a, b)}) {exact})'
        if op in ('/', '%'):
            bad = both(f'(= {a} {word(1 << (w-1), w)})', f'(= {b} {word((1 << w)-1, w)})')
            return both(f'(distinct {b} {word(0, w)})', f'(not {bad})')
    if op in ('/', '%'):
        return f'(distinct {b} {word(0, w)})'
    if op == '+':
        return f'(bvuge (bvadd {a} {b}) {a})'
    if op == '-':
        return f'(bvuge {a} {b})'
    if op == '*':
        return (
            f'(bvule (bvmul ((_ zero_extend {w}) {a}) ((_ zero_extend {w}) {b})) '
            f'{word((1 << w) - 1, 2 * w)})'
        )
    if op in ('<<', '>>'):
        return f'(bvult {b} {word(w, w)})'
    return 'true'


def record_difference(expr):
    """Two distinct fields of one record, either both current or both at entry."""
    high, low = expr.args
    old = high.op == 'old'
    if old != (low.op == 'old'):
        return None
    if old:
        high, low = high.args[0], low.args[0]
    if high.op == low.op == 'member' and high.t.s == low.t.s and high.args != low.args:
        return (high.t.s, high.args[0], low.args[0]), old
    return None


def difference_order(op, original, left, right, width, domain):
    """Cancel one equal endpoint only for two exactly representable differences."""
    a, b = left
    c, d = right
    exact = both(defined('-', a, b, width, domain), defined('-', c, d, width, domain))
    # a-b < a-d iff d < b. A common subtrahend preserves the order.
    # Keep the original value even on overflow, in addition to the ordinary
    # validity obligations of the two operands at the call site.
    return (f'(ite {exact} (ite (= {a} {c}) {binary(op, d, b, domain)} '
            f'(ite (= {b} {d}) {binary(op, a, c, domain)} {original})) {original})')


def bits(value, w, start, length):
    return f'(bvand (bvlshr {value} {word(start, w)}) {word((1 << length) - 1, w)})'


def pack(values, spans, width):
    result = word(0, width)
    for value, (offset, _) in zip(values, spans, strict=True):
        result = f'(bvor {result} (bvshl {value} {word(offset, width)}))'
    return result


def membership(d,term):
    if d.value_class:
        return both(f'(bvuge {term} {word(d.low,d.width)})',f'(bvule {term} {word(d.high,d.width)})')
    return any_of(f'(= {term} {word(k,d.width)})' for _,k in d.variants)


def prefix_conclusion(clause):
    """A universally checked point is sound in the conclusion only."""
    while clause.op == '=>':
        clause = clause.args[1]
    return clause if clause.op == 'prefix' else None


def render_clause(expr, proc, substitutions=None):
    """Render a pure expression, retaining nominal labels and field identities."""
    subs = substitutions or {}
    params = {name.s: ty for name, ty in proc.params}

    def show(n):
        op, args = n.op, n.args
        if op == 'prefix':
            binder, bound, maximum, term = args
            return f'all {binder.s} in 0..{show(bound)} limit {maximum} {{ {show(term)} }}'
        if op == 'name':
            return subs.get(n.t.s, n.t.s)
        if op == 'const':
            (c,) = args
            return c.domain.label(c.value) if c.domain else n.t.s
        if op == 'real':
            return args[0]
        if op in fm.FUNCTIONS or op in casts.TESTS or op in ('to_float', 'to_int'):
            return f'{n.t.s}({show(args[0])})'
        if op == 'equal_or_both_nan':
            return f'equal_or_both_nan({show(args[0])}, {show(args[1])})'
        if op == 'lit' and not n.t.s[0].isdigit():
            return str(args[0])
        if op in ('lit', 'result'):
            return n.t.s
        if op == 'member':
            return f'{n.t.s}.{params[n.t.s].field(args[0])}'
        if op == 'row_field':
            return f'{n.t.s}[{show(args[0])}].{params[n.t.s].field(args[1])}'
        if op == 'index':
            return f'{n.t.s}[{show(args[0])}]'
        if op in ('outcome', 'unwritten'):
            return f'{n.t.s}({args[0].s})'
        if op == 'reads':
            return f'reads({args[0].s})'
        if op == 'observed':
            return f'observed({args[0].s}, {show(args[1])})'
        if op == 'before':
            return f'before({args[0].s}, {show(args[1])}, {args[2].s}, {show(args[3])})'
        if op=='old':
            return f'old({show(args[0])})'
        if op in ('in', '!in'):
            return f'({show(args[0])} {op} {args[1]}..={args[2]})'
        if op in ('is','!is'):
            return f'({show(args[0])} {op} {args[1].name.s})'
        if op=='wrap':
            return f'{args[1].name.s}({show(args[0])})'
        if op=='unbox':
            return f'{show(args[0])}.{n.t.s}'
        if op in ('code', 'raw'):
            return f'{op}({show(args[0])})'
        if op == 'bits':
            return f'bits({show(args[0])}, {args[1]}, {args[2]})'
        if op == 'field':
            return f'{args[1].name.s}.{args[2].name.s}({show(args[0])})'
        if op == 'pack':
            fields = ', '.join(f'{f.name.s}={show(value)}' for f, value in args[1])
            return f'{args[0].name.s}.pack({fields})'
        if op == 'neg':
            return f'-({show(args[0])})'
        if op == '!':
            return f'!({show(args[0])})'
        if op in LOGIC or WRAPPING.get(op, op) in OPERATORS:
            return f'({show(args[0])} {op} {show(args[1])})'
        n.t.fail('E70', 'postconditions cannot perform operations on memory')

    return show(expr)


@dataclass(frozen=True)
class Value:
    term: str
    width: int
    domain: Domain | None = None
    valid: str = 'true'


@dataclass(frozen=True)
class Acquisition:
    signal: str
    symbol: str
    active: str
    before: str
    after: str


# Keep the compact scan on short histories, including reviewed proof files.
MIN_PREFIX = 8


def fixed_prefix(reads, name, width):
    """A site's input counter is exactly the previous site's output, starting at zero."""
    cursor = word(0, width)
    positions = []
    for i, site in enumerate(reads):
        if site.signal == name:
            if site.before != cursor:
                break
            positions.append(i)
            cursor = site.after
    return positions


@dataclass(frozen=True)
class InvariantCheck:
    loop: Walk
    phase: str
    number: int
    value: Value
    member: str | None = None

    @property
    def token(self):
        return self.loop.invariants[self.number-1].t


@dataclass(frozen=True)
class VerifiedPostconditions:
    """Snapshot of one successful check. Never used to authorize a later lowering."""

    procedure: str
    exits: int
    conditions: int
    query: str
    entry_requirements: int = 0
    call_checks: int = 0
    group_size: int = 1
    invariant_checks: int = 0

    def summary(self):
        data = dict(
            procedure=self.procedure,
            status='proved',
            logic='QF_FPBV' if self.query.startswith('(set-logic QF_FPBV)') else 'QF_BV',
            exits=self.exits,
            conditions=self.conditions,
            query_sha256=sha256(self.query.encode('ascii')).hexdigest(),
        )
        if self.entry_requirements or self.call_checks:
            data.update(
                entry_requirements=self.entry_requirements,
                call_checks=self.call_checks,
                entry_sat=True if self.entry_requirements else None,
            )
        if self.group_size > 1:
            data.update(group_size=self.group_size, solver_queries=self.query.count('(check-sat'))
        if self.invariant_checks:
            data['invariant_checks'] = self.invariant_checks
        return data


class Obligations:
    def __init__(self, proc, graph, functions=None):
        self.proc = proc
        self.functions = functions or {}
        self.calls = []
        self.call_count = 0
        self.expression_depth = 0
        self.argument_keys = {}
        self.bindings = None
        self.loan_args={}
        self.edit_args = {}
        self.regions = {}
        self.region_events = {}
        self.buffers = bufferproof.Memory()
        self.contract_reads = {}
        self.in_call_post = False
        self.block_loans = {}
        self.params = {name.s: (i, ty) for i, (name, ty) in enumerate(proc.params)}
        self.effects = {(op.s, n.s) for op, n, _ in proc.effects}
        self.logic = 'QF_FPBV' if proc.fp else 'QF_BV'
        self.lines = [f'(set-logic {self.logic})', f'(set-option :timeout {solver_bridge.TIMEOUT_MS})']
        if any(isinstance(i,ScalarPhi) for b in graph.blocks for i in b.instructions):
            self.lines.append('; aid: scalar joins')
        self.inputs = {}
        self.signed_names = {}
        self.boolean_names = {'ret'} if proc.result == 1 else set()
        self.float_names = {'ret':proc.result} if fm.real(proc.returns) else {}
        self.exits = []
        self.walks = {}
        self.steps = []
        self.invariants = []
        self.loop_names = None
        self.loop_fields = None
        self.ordinal_name = None
        self.prefix_root = None
        self.selected_member = None
        self.members = {}
        self.footprints = bufferproof.walk_footprints(proc, graph, self.functions)
        # A mask applies only while translating a lazy RHS. The coverage and
        # definedness obligations, result and counterexample site stay global.
        self.memory_paths = None
        self.quotients = {}
        self.differences = {}
        self.conditional_fields = {}
        self.fp_equalities = []
        self.zero_cases = None
        self.points = floatproof.Pointwise() if proc.fp and proc.workspaces else None
        # A guard can precede the loop that enables the pointwise encoder.
        # Select the classifier representation before translating either.
        self.word_classes = proc.fp and any(prefix_conclusion(c) is not None for c in proc.ensures)
        self.early_finite = False
        self.store_paths = {}
        self.reads: list[Acquisition] = []
        self.cursors = {}
        self.call_reads = {}
        self.selections = {}
        self.prefixes = {}
        self.has_indexed_history = False
        self.has_order = False
        self.has_symbolic_product = False
        self.counter = 0
        self.cache = {}
        for name, (i, ty) in self.params.items():
            if ty.kind == 'int':
                self.input(f'p{i}', ty, name)
        if proc.requires:
            for predicate in proc.requires:
                v = self.expression(predicate, (1, None))
                self.lines.append(f'(assert {both(v.valid, v.term)})')
            self.lines.append(solver_bridge.PRODUCT_CHECK if self.has_symbolic_product else '(check-sat)')
        after_entry = len(self.lines)
        self.lower(graph)
        # A default in the ite chain must never stand in for an actual exit.
        # Check totality and disjointness along with the user's claims.
        seen, unique = 'false', 'true'
        for at, _, _ in self.exits:
            unique = self.share(both(unique, f'(not (and {seen} {at}))'), 1)
            seen = self.share(any_of((seen, at)), 1)
        returned = seen
        # A non-final step is a proof obligation, not a procedure return.
        # Calls made on it must still meet all of their preconditions.
        for at in self.steps:
            unique = self.share(both(unique, f'(not (and {seen} {at}))'), 1)
            seen = self.share(any_of((seen, at)), 1)
        self.flag('coverage', both(seen, unique))
        self.define(
            'ret',
            proc.result,
            choose([(at, self.ref(e.result)) for at, e, _ in self.exits], word(0, proc.result)),
        )
        self.define(
            'site', 32, choose([(at, word(i, 32)) for i, (at, _, _) in enumerate(self.exits)], word(0, 32))
        )
        for i, (_, _, _, _, (_, value)) in enumerate(self.calls):
            self.claim(i, value)
        for i, test in enumerate(self.invariants,len(self.calls)):
            self.mark_member(i,test.member)
            self.claim(i,test.value)
        self.leading = len(self.calls) + len(self.invariants)
        # A symbolic prefix was proved for an arbitrary position in a
        # loop or at an earlier call. A static family is already expanded
        # to independent, closed claims. Instantiate that proof variable
        # locally for each member. Never constrain it in the parent scope.
        has_prefix = 'ordinal' in self.inputs
        if proc.fp and has_prefix and proc.families:
            self.lines.append('; aid: fp prefix members')
        for i, clause in enumerate(proc.ensures, self.leading):
            value = self.expression(clause)
            self.mark_member(i,self.selected_member)
            if value.width != 1:
                clause.t.fail('E71', 'postcondition must have type bool')
            if self.steps:
                value = Value(f'(=> {returned} {value.term})', 1, valid=f'(=> {returned} {value.valid})')
            member = proc.families.get(i - self.leading + 1)
            if has_prefix and member is not None and prefix_conclusion(clause) is None:
                # Check both definedness and truth at the selected point.
                # Coverage remains unconditional in claim(). In a group,
                # each selector guards only its own original clause.
                selected = f'(= ordinal {word(member[1], 32)})'
                value = Value(f'(=> {selected} {value.term})', 1, valid=f'(=> {selected} {value.valid})')
            self.claim(i, value)
        self.count = len(proc.ensures) + self.leading
        if not self.count:
            if not proc.requires:
                raise ValueError('no postconditions to prove')
            self.claim(0, Value('true', 1))
            self.count = 1
        self.group_size = _group_size.get()
        if (not proc.fp and self.invariants and not (self.calls or proc.ensures or proc.requires)
                and any('(bvsdiv ' in line for line in self.lines)):
            self.lines.append('; aid: induction only')
        if proc.fp:
            floatproof.finish_points(self, after_entry)
        self.windows = (
            solver_bridge.groups(self.count, self.leading, self.group_size)
            if self.group_size > 1
            else None
        )

    def mark_member(self, i, guard):
        if guard is not None:
            name = f'member{i}'
            self.flag(name, guard)
            self.members[i] = name

    def claim(self, i, value):
        self.flag(f'd{i}', value.valid)
        self.define(f'claim{i}', 1, both('(= coverage #x00000001)', f'(= d{i} #x00000001)', value.term))

    def call(self, inst, on,fields):
        # A previous function has been proved in isolation. Its public contract
        # is the only knowledge available at this call, even if LLVM inlines it.
        fn = self.functions[inst.resource]
        self.call_count += 1
        self.call_reads[self.call_count] = len(self.reads)
        result = self.input(f'c{self.call_count}', inst.result, f'{fn.name.s}()#{self.call_count}')
        self.bindings = {
            n.s: Value(self.ref(x), ty.width, ty.domain)
            for (n, ty), x in zip(fn.params, inst.args, strict=True)
            if not isinstance(x,LoanRef)
        }
        rows = {}
        for i, ((n, ty), x) in enumerate(zip(fn.params, inst.args, strict=True)):
            if isinstance(x, LoanRef):
                if ty.buffer:
                    self.buffers.bindings[n.s] = (x.resource, self.buffers.version(x.resource),
                                                  i if fn.requires else None)
                    continue
                if x.row is not None:
                    rows[n.s] = self.region(x.resource, x.row)
                if ((x.row is not None or x.resource in self.regions)
                        and self.params[self.backing(x.resource)][1].buffer):
                    if fn.name.s not in self.contract_reads:
                        self.contract_reads[fn.name.s] = bufferproof.observes_contents(fn)
                    if not self.contract_reads[fn.name.s] and n.s not in fn.write_fields:
                        self.loan_args[n.s] = (ty, ())
                        continue
                if ty.block and x.resource in self.params and not self.params[x.resource][1].writable:
                    # The entry state suffices only for an immutable root.
                    # A loan of an edit block must see preceding stores.
                    self.block_loans[n.s] = (ty, x.resource, i if fn.requires else None)
                    continue
                cells = [self.read_cell(fields, x.resource, j, rows.get(n.s)) for j in range(ty.cells)]
                self.loan_args[n.s] = (ty, cells)
        self.bindings['result'] = Value(result, fn.result, fn.returns)
        if fn.requires:
            for i, (name, ty) in enumerate(fn.params):
                key = f'arg{self.call_count}_{i}'
                if name.s in self.block_loans or ty.buffer:
                    continue
                if name.s in self.loan_args:
                    for j,term in enumerate(self.loan_args[name.s][1]):
                        label=ty.label(name.s, j)
                        self.argument_keys[f'{key}_{j}']=(self.call_count,label)
                        if sm.signed(ty.element(j).domain):
                            self.signed_names[f'{key}_{j}'] = ty.element(j).width
                        if fm.real(ty.element(j).domain):
                            self.float_names[f'{key}_{j}'] = ty.element(j).width
                        self.define(f'{key}_{j}',ty.element(j).width,term)
                    continue
                self.argument_keys[key] = (self.call_count, name.s)
                if ty.width == 1:
                    self.boolean_names.add(key)
                if sm.signed(ty.domain):
                    self.signed_names[key] = ty.width
                if fm.real(ty.domain):
                    self.float_names[key] = ty.width
                self.define(key, ty.width, self.bindings[name.s].term)
        conditions = [on]
        for number, clause in enumerate(fn.requires, 1):
            v = self.expression(clause, (1, None))
            required = Value(f'(=> {on} {v.term})', 1, valid=f'(=> {on} {v.valid})')
            self.calls.append((inst.token, fn, clause, number, (self.call_count, required)))
            conditions.extend([v.valid, v.term])
        allowed = both(*conditions)
        # Freeze the actuals before interpreting requires. Then forget every
        # cell a callee may change. A separate write flag permits a store of
        # the old value and makes unwritten imply bitwise preservation.
        if fn.effectful:
            written = {n.s for effect, n, _ in fn.effects if effect.s == 'write'}
            for i, ((n, ty), arg) in enumerate(zip(fn.params, inst.args, strict=True)):
                if ty.mode != 'edit':
                    continue
                before = () if ty.buffer else self.loan_args[n.s][1]
                if n.s not in written:
                    self.edit_args[n.s] = ('false', before)
                    continue
                flag = f'write{self.call_count}_{i}'
                self.lines.append(f'(declare-const {flag} Bool)')
                self.store_paths.setdefault(self.backing(arg.resource), {})[both(on, flag)] = None
                if ty.buffer:
                    self.buffers.write(self,arg.resource,None,0,'',both(on,flag))
                elif not before:
                    # The verified contract refers only to the status or effect.
                    # A later load still sees an arbitrary new value in the slice.
                    base, start, _ = rows[n.s] if arg.row is not None else self.regions[arg.resource]
                    length = 1 if arg.row is not None else ty.size
                    self.buffers.write(self, base, None, 0, '', both(on,flag), (start,length))
                after = []
                changed = fn.write_fields.get(n.s)
                for j, prior in enumerate(before):
                    if changed is not None and j not in changed:
                        after.append(prior)
                        continue
                    field = ty.element(j)
                    key = f'c{self.call_count}_out{i}_{j}'
                    label = f'{fn.name.s}()#{self.call_count}.{ty.label(n.s, j)}'
                    value = self.input(key, field, label)
                    term = self.share(f'(ite {flag} {value} {prior})', field.width)
                    self.write_cell(fields, arg.resource, j, term, on, rows.get(n.s))
                    after.append(term)
                self.edit_args[n.s] = (flag, after)
        self.in_call_post = True
        for clause in fn.ensures:
            v = self.expression(clause, (1, None))
            self.lines.append(f'(assert (=> {allowed} {both(v.valid, v.term)}))')
        self.bindings = None
        self.in_call_post = False
        self.buffers.bindings.clear()
        self.loan_args.clear()
        self.edit_args.clear()
        self.block_loans.clear()
        return result

    def flag(self, name, test):
        # Protocol metadata stays word-sized even for a boolean return.
        self.define(name, 32, f'(ite {test} #x00000001 #x00000000)')

    def define(self, name, width, expr):
        self.lines.append(f'(define-fun {name} () {sort(width)} {expr})')
        return name

    def share(self, term, width):
        self.counter += 1
        return self.define(f'e{self.counter}', width, term)

    def address_expression(self, term, width):
        # Share only pure computations over the same immutable SSA words.
        # Each read still selects a memory generation and checks its guard.
        if self.points is None or not term.startswith(('(bvadd ', '(bvmul ', '(bvsub ', '(bvurem ', '(bvudiv ')):
            return self.share(term, width)
        key = width, term
        if key not in self.points.addresses:
            self.points.addresses[key] = self.share(term, width)
        return self.points.addresses[key]

    def input(self, name, ty, label):
        if name not in self.inputs:
            self.inputs[name] = label
            self.lines.append(f'(declare-const {name} {sort(ty.width)})')
            if ty.width == 1:
                self.boolean_names.add(name)
            elif sm.signed(ty.domain):
                self.signed_names[name] = ty.width
            elif fm.real(ty.domain):
                self.float_names[name] = ty.width
            elif ty.domain and not ty.domain.address:
                values = membership(ty.domain,name)
                self.lines.append(f'(assert {values})')
        return name

    def memory(self, name, index):
        i, ty = self.params[name]
        key = ty.label(name, index)
        return self.input(f'm{i}_{index}', ty.element(index), key)

    def backing(self, name):
        return self.regions[name][0] if name in self.regions else name

    def view_type(self, name):
        if name in self.proc.slices:
            return self.proc.slices[name][1]
        return self.params[name][1]

    def open_slice(self, inst):
        parent, _ = self.proc.slices[inst.name]
        self.regions[inst.name] = self.region(parent, inst.offset)

    def region(self, parent, offset):
        """One evaluated row offset, relative to its immediate borrow."""
        start = self.ref(offset)
        if offset.width == 32:
            start = f'((_ zero_extend 32) {start})'
        fixed = offset.key if type(offset.key) is int else None
        if parent in self.regions:
            parent, outer, literal_start = self.regions[parent]
            start = self.share(f'(bvadd {outer} {start})', 64)
            fixed = literal_start + fixed if None not in (literal_start, fixed) else None
        return parent, start, fixed

    def positions(self, name, index, row=None):
        root, start, fixed = row if row is not None else self.regions[name]
        ty = self.view_type(name)
        length = 1 if row is not None else ty.size
        stride = len(ty.record.fields) if ty.block else 1
        if fixed is not None:
            yield (root, fixed * stride + index), 'true'
        else:
            # Finite selection over valid *starts*. A write preserves all
            # other cells of the root, including the other fields in a row.
            choices = self.params[root][1].size - length + 1
            if row is not None:
                self.buffers.charge(self, choices)
            for i in range(choices):
                yield (root, i * stride + index), f'(= {start} {word(i,64)})'

    def buffer_cell(self, name, index, row):
        if row is not None:
            root, start, _ = row
            return self.buffers.locate(self, root, index, start)
        return self.buffers.locate(self, name, index)

    def read_cell(self, fields, name, index, row=None):
        if self.params[self.backing(name)][1].buffer:
            return self.buffers.read(self, *self.buffer_cell(name, index, row))
        if row is None and name not in self.regions:
            return fields[name,index] if (name,index) in fields else self.memory(name,index)
        width = self.view_type(name).element(index).width
        options = [(path, fields[key] if key in fields else self.memory(*key))
                   for key, path in self.positions(name, index, row)]
        return self.share(choose(options, word(0,width)),width)

    def write_cell(self, fields, name, index, value, on, row=None):
        if self.params[self.backing(name)][1].buffer:
            self.buffers.write(self, *self.buffer_cell(name, index, row), value, on)
            return
        if row is None and name not in self.regions:
            fields[name,index] = value
            return
        width = self.view_type(name).element(index).width
        for key, path in self.positions(name, index, row):
            if path == 'true':
                fields[key] = value
            else:
                old = fields[key] if key in fields else self.memory(*key)
                fields[key] = self.share(f'(ite {path} {value} {old})',width)

    def decode_word(self, name, value):
        """Translate solver words only at the boundary with the source model."""
        if name in self.boolean_names:
            if type(value) is not int or value not in (0, 1):
                raise ValueError('invalid boolean model value')
            return 'true' if value else 'false'
        if name in self.float_names:
            return f'0x{value:0{self.float_names[name]//4}x}'
        if name == 'ret' and sm.signed(self.proc.returns):
            return sm.wrap(value, self.proc.result)
        if name in self.signed_names:
            return sm.wrap(value, self.signed_names[name])
        return value

    def encode_word(self, name, value, width):
        if width == 1:
            if type(value) is not bool:
                raise ValueError('invalid boolean witness')
            return word(int(value), width)
        if name in self.float_names:
            return word(fm.pack(value,width),width)
        if name in self.signed_names or (name == 'ret' and sm.signed(self.proc.returns)):
            if type(value) is not int or value != sm.wrap(value, width):
                raise ValueError('invalid signed witness')
            value %= 1 << width
        return word(value, width)

    @staticmethod
    def ref(r):
        if type(r.key) is str:
            return r.key
        return word(r.key % (1 << r.width) if sm.signed(r.domain) else r.key, r.width)

    def acquire(self, inst, on):
        """Append one guarded site in forward CFG order, with a signal-local rank."""
        name = inst.resource
        width = inst.result.width
        number = len(self.reads) + 1
        if number >= 1 << 32:
            inst.token.fail('E74', 'acquire history exceeds its static bound')
        symbol = self.input(f'a{number}', self.params[name][1], f'acquire({name})#{number}')
        active = f'live{number}'
        self.flag(active, on)
        before, _ = self.cursors.get(name, (word(0, width), None))
        after = self.share(f'(bvadd {before} {word(1, width)})', width)
        self.cursors[name] = after, symbol
        self.reads.append(Acquisition(name, symbol, active, before, after))
        return symbol

    def merge_cursors(self, edges):
        """A counter and last value per signal, joined by actual predecessor."""
        if len(edges) == 1:
            return edges[0][1].copy()
        joined = {}
        for name in sorted(set().union(*(row.keys() for _, row in edges))):
            w = self.params[name][1].width
            zero = word(0, w)
            terms = []
            for position in (0, 1):
                choices = [(on, row.get(name, (zero, zero))[position]) for on, row in edges]
                first = choices[0][1]
                terms.append(
                    first if all(v == first for _, v in choices) else self.share(choose(choices, zero), w)
                )
            joined[name] = tuple(terms)
        return joined

    def candidates(self, name, width, sub):
        # A branch may terminate the chain. Retain the entire suffix, even
        # when it contains another site with the same ordinal as a prefix site.
        start = 0
        # A symbolic family still needs every candidate. Select the existing
        # indexed-history tactic without collapsing the symbolic subscript.
        if self.ordinal_name is not None and len(self.reads) >= MIN_PREFIX and not self.has_indexed_history:
            self.lines.append('; aid: indexed history')
            self.has_indexed_history = True
        if sub.op in ('lit', 'const') and len(self.reads) >= MIN_PREFIX:
            if name not in self.prefixes:
                self.prefixes[name] = fixed_prefix(self.reads, name, width)
            prefix = self.prefixes[name]
            if len(prefix) >= MIN_PREFIX:
                if not self.has_indexed_history:
                    self.lines.append('; aid: indexed history')
                    self.has_indexed_history = True
                index = sub.args[0] if sub.op == 'lit' else sub.args[0].value
                if index < len(prefix):
                    i = prefix[index]
                    yield i + 1, self.reads[i]
                start = prefix[-1] + 1
        for i in range(start, len(self.reads)):
            if self.reads[i].signal == name:
                yield i + 1, self.reads[i]

    def history(self, signal, sub=None, *, rank=False):
        name = signal.s
        if self.bindings is not None or name not in self.params or self.params[name][1].kind != 'signal':
            signal.fail('E70', 'expected a signal parameter for acquire history')
        width = self.params[name][1].width
        count, last = self.cursors.get(name, (word(0, width), word(0, width)))
        if sub is None:
            return Value(count, width)
        index = self.expression(sub)
        if index.domain or index.width not in (32, 64):
            sub.t.fail('E71', 'observation index requires an unsigned integer')

        # Compare indices in the wider word. Never truncate a large u64
        # subscript into an apparently valid u32 position.
        def wide(value, bits):
            if bits < max(width, index.width):
                return f'((_ zero_extend 32) {value})'
            return value

        pos = wide(index.term, index.width)
        valid = both(index.valid, f'(bvult {pos} {wide(count, width)})')
        # A direct last-position lookup uses the same predecessor selector
        # as the count. Its subtraction and bounds still have to be defined.
        is_last = (
            sub.op == '-'
            and sub.args[0].op == 'reads'
            and sub.args[0].args[0].s == name
            and sub.args[1].op == 'lit'
            and sub.args[1].args[0] == 1
        )
        if is_last and not rank:
            return Value(last, width, valid=valid)
        # A topological order of blocks, then instruction order in each
        # block, is a strict order on every executed path. The inactive
        # sites between two events can leave gaps but cannot reverse them.
        bits = 32 if rank else width
        key = name, pos, rank
        if key not in self.selections:
            term = word(0, bits)
            for ordinal, site in self.candidates(name, width, sub):
                at = f'(= {site.active} #x00000001)'
                if not is_last:
                    at = both(at, f'(= {pos} {wide(site.before, width)})')
                value = word(ordinal, bits) if rank else site.symbol
                term = self.share(f'(ite {at} {value} {term})', bits)
            self.selections[key] = term
        selected = self.selections[key]
        if rank:
            valid = both(valid, f'(distinct {selected} #x00000000)')
        return Value(selected, bits, valid=valid)

    def float_term(self, op, width, a, b=None):
        if self.points is None:
            if self.word_classes:
                if op == 'is_finite':
                    self.early_finite = True
                    return floatproof.finite_word(a, width)
                if op == 'is_nan':
                    return floatproof.nan_word(a, width)
            return floatproof.term(op, width, a, b)
        return self.points.emit(self, op, width, a, b)

    def compute(self, inst, fields, on):
        op, name = inst.op, inst.resource
        values = [self.ref(a) for a in inst.args]
        w = inst.result.width
        if op in ('in', '!in'):
            arg, lo, hi = inst.args
            return interval_term(values[0], arg.width, arg.domain, lo.key, hi.key, op == '!in')
        if op == 'either':
            return f'(or {values[0]} {values[1]})'
        if op == '!':
            return f'(not {values[0]})'
        if op in ('is','!is'):
            typed=membership(inst.tested,values[0])
            return typed if op=='is' else f'(not {typed})'
        if op in ('bind', 'code', 'raw','limit','wrap','unbox'):
            if op == 'bind' and values[0] in self.quotients:
                self.quotients[inst.result.key] = self.quotients[values[0]]
            return values[0]
        if op == 'to_int' or op in casts.TESTS:
            x = inst.args[0]
            key = casts.target(w, inst.result.domain) if op == 'to_int' else op[5:]
            check, term = casts.proof(values[0], x.width, x.domain, key)
            return term if op == 'to_int' else check
        if op == 'to_float':
            source = inst.args[0]
            return floatproof.convert(values[0],source.width,source.domain,w)
        if inst.args and fm.real(inst.args[0].domain):
            if op == '/':
                self.quotients[inst.result.key] = (w, *values)
            elif op in ('==', '!=') and self.points is None:
                floatproof.literal_case(self, *values)
            return self.float_term(op, inst.args[0].width, *values)
        if op == 'acquire':
            return self.acquire(inst, on)
        if op in ('index', 'member', 'row_field'):
            index = inst.args[0]
            ty = self.view_type(name)

            def read(i):
                if op == 'row_field':
                    i = i * len(ty.record.fields) + inst.args[1].key
                return self.read_cell(fields, name, i)

            if type(index.key) is int:
                return read(index.key)
            if self.params[self.backing(name)][1].buffer:
                dynamic = values[0] if index.width == 64 else f'((_ zero_extend 32) {values[0]})'
                column = inst.args[1].key if op=='row_field' else 0
                return self.buffers.read(self,*self.buffers.locate(self,name,column,dynamic))
            choices = [
                (f'(= {values[0]} {word(i, index.width)})', read(i))
                for i in range(ty.size)
            ]
            return choose(choices, word(0, w))
        if op == 'bits':
            return bits(values[0], w, *inst.spans[0])
        if op == 'pack':
            return pack(values, inst.spans, w)
        if op == 'bounded_pow2':
            x, limit = values
            zero, one = word(0, inst.args[0].width), word(1, inst.args[0].width)
            return both(
                f'(bvuge {x} {one})', f'(bvule {x} {limit})', f'(= (bvand {x} (bvsub {x} {one})) {zero})'
            )
        if op == 'neg':
            return f'(bvneg {values[0]})'
        return binary(op, *values, domain=inst.args[0].domain)

    def induction(self, inst, phase, on, fields, updates=()):
        # Snapshot the induction environment independently of the global
        # exit table. No assumption about a head constrains the base check.
        index = self.ref(inst.result)
        refs = dict(inst.captures)
        if phase == 'invariant_base':
            position = word(0,32)
            refs.update((name,old) for name,old,_ in inst.carried)
        elif phase == 'invariant_step':
            position = f'(bvadd {index} {word(1,32)})'
            refs.update((item[0],update) for item,update in zip(inst.carried,updates,strict=True))
        else:
            position = index
            refs.update((name,ref) for name,_,ref in inst.carried)
        self.loop_names = {k:Value(self.ref(r),r.width,r.domain) for k,r in refs.items()}
        self.loop_names[inst.index.s] = Value(position,32)
        self.loop_fields = fields
        accepted = []
        for i, clause in enumerate(inst.invariants,1):
            v = self.expression(clause)
            if v.width != 1:
                clause.t.fail('E71','loop invariant must have type bool')
            if phase == 'head':
                accepted.extend((v.valid,v.term))
            else:
                guarded = Value(f'(=> {on} {v.term})',1,valid=f'(=> {on} {v.valid})')
                self.invariants.append(InvariantCheck(inst,phase,i,guarded,self.selected_member))
        self.loop_names = self.loop_fields = None
        return both(*accepted)

    def open_walk(self, label, inst, on, fields):
        serial = inst.result.key
        index = self.input(serial, inst.result, f'{inst.index.s}@{inst.token.line}:{inst.token.col}')
        self.walks[label] = inst
        if inst.invariants:
            self.induction(inst,'invariant_base',on,fields)
        relation = 'bvule' if inst.invariants else 'bvult'
        self.lines.append(f'(assert (=> {on} ({relation} {index} {self.ref(inst.count)})))')
        previous = self.share(both(on, f'(distinct {index} {word(0,32)})'), 1)
        for n, (name, old, target) in enumerate(inst.carried):
            unknown = self.input(f'c{serial}_{n}', target, name)
            self.define(target.key, target.width, f'(ite {previous} {unknown} {self.ref(old)})')
        if inst.maximum == 0 or inst.maximum == 1 and not inst.invariants:
            return
        for name, (i, ty) in self.params.items():
            if name not in self.footprints[label]:
                continue
            flag = f'prior_{serial}_{i}'
            self.lines.append(f'(declare-const {flag} Bool)')
            guard = self.share(both(previous, flag), 1)
            self.store_paths.setdefault(name, {})[guard] = None
            if ty.buffer:
                region = self.footprints[label][name]
                span = region.span(index) if region else None
                self.buffers.write(self, name, None, 0, '', guard, span)
            else:
                columns = self.footprints[label][name]
                indices = sorted(columns) if isinstance(columns, frozenset) else range(ty.cells)
                self.buffers.charge(self, len(indices))
                for j in indices:
                    field = ty.element(j)
                    old = self.read_cell(fields, name, j)
                    fresh = self.input(f'c{serial}_{i}_{j}', field, ty.label(name, j))
                    fields[name,j] = self.share(f'(ite {guard} {fresh} {old})', field.width)

    def lower(self, graph):
        pending = {'entry': [(None, 'true', {})]}
        cursors = {None: {}}
        finished = []
        for block in graph.blocks:
            incoming = pending.pop(block.label)
            on = self.define('reach_' + block.label, 1, any_of(p for _, p, _ in incoming))
            guards = {pred: edge for pred, edge, _ in incoming}
            self.cursors = self.merge_cursors([(edge, cursors[pred]) for pred, edge, _ in incoming])
            fields = incoming[0][2].copy()
            if len(incoming)>1:
                keys=set().union(*(row.keys() for _,_,row in incoming))
                for name,i in sorted(keys):
                    ty=self.params[name][1]
                    if ty.writable:
                        choices=[(path,row[name,i] if (name,i) in row else self.memory(name,i))
                                 for _,path,row in incoming]
                        w=ty.element(i).width
                        fields[name,i]=self.share(choose(choices,word(0,w)),w)
                        if ty.record and not ty.block:
                            # A nested read-only choice materializes a fresh
                            # ite. Follow its origin, not its temporary name.
                            previous = self.conditional_fields.get(choices[0][1])
                            if previous and all(self.conditional_fields.get(term) == previous
                                                for _, term in choices):
                                self.conditional_fields[fields[name, i]] = previous
                            elif len(incoming) == 2:
                                first = (name, i) in incoming[0][2]
                                if first != ((name, i) in incoming[1][2]):
                                    self.conditional_fields[fields[name, i]] = block.label, first
            for inst in block.instructions:
                if isinstance(inst, (Compute, Store)) and inst.resource in self.regions:
                    self.region_events[id(inst)] = self.regions[inst.resource][:2]
                if isinstance(inst, Walk):
                    self.open_walk(block.label, inst, on, fields)
                    if inst.invariants:
                        ok = self.share(self.induction(inst,'head',on,fields),1)
                        self.steps.append(both(on,f'(not {ok})'))
                        on = self.share(both(on,ok),1)
                elif isinstance(inst, Compute):
                    term = self.call(inst, on, fields) if inst.op == 'call' else self.compute(inst, fields, on)
                    self.define(inst.result.key, inst.result.width, term)
                elif isinstance(inst,Slice):
                    self.open_slice(inst)
                elif isinstance(inst,Store):
                    # The verified store already carries the root of a move
                    # or edit. Reaching the block executes all of its stores.
                    self.store_paths.setdefault(self.backing(inst.resource), {})[on] = None
                    if inst.row is None:
                        self.write_cell(fields,inst.resource,inst.index,self.ref(inst.value),on)
                    else:
                        row = self.ref(inst.row)
                        if inst.row.width == 32:
                            row = f'((_ zero_extend 32) {row})'
                        addr = self.buffers.locate(self,inst.resource,inst.index,row)
                        self.buffers.write(self,*addr,self.ref(inst.value),on)
                elif isinstance(inst, Stage):
                    fields[inst.slot, inst.index] = self.ref(inst.value)
                elif isinstance(inst,ScalarPhi):
                    options=[(guards[label],self.ref(r)) for label,r in inst.incoming]
                    self.define(inst.result.key,inst.result.width,choose(options,word(0,inst.result.width)))
                elif isinstance(inst, Phi):
                    options = [(guards[label], self.ref(r)) for label, r in inst.incoming]
                    fields[inst.slot, inst.index] = self.define(
                        inst.result.key, inst.result.width, choose(options, word(0, inst.result.width))
                    )
            end = block.end
            cursors[block.label] = self.cursors
            if isinstance(end, Finish):
                self.exits.append((on, end, fields))
                finished.append((on, self.cursors))
                continue
            if isinstance(end, Step):
                head = self.walks.pop(end.header)
                self.induction(head,'invariant_step',on,fields,end.updated)
                self.steps.append(on)
                continue
            if isinstance(end, Repeat):
                head = self.walks.pop(end.header)
                index, count = self.ref(head.result),self.ref(head.count)
                last = self.share(f'(= (bvadd {index} {word(1,32)}) {count})', 1)
                self.steps.append(both(on, f'(not {last})'))
                edges = [(end.target, both(on, last))]
            elif isinstance(end, Jump):
                edges = [(end.target, on)]
            else:
                if isinstance(end, Checked):
                    a, b = self.ref(end.left), self.ref(end.right)
                    op = ARITH[end.op]
                    self.define(end.result.key, end.result.width, binary(op, a, b, end.result.domain))
                    condition = defined(op, a, b, end.result.width, end.result.domain)
                    yes, no = end.success, end.failure
                elif isinstance(end, Branch):
                    condition, yes, no = self.ref(end.condition), end.yes, end.no
                else:
                    raise ValueError('unknown postcondition edge')
                edges = [(yes, both(on, condition)), (no, both(on, f'(not {condition})'))]
            for label, guard in edges:
                pending.setdefault(label, []).append((block.label, guard, fields))
        self.cursors = self.merge_cursors(finished)

    def outcome(self, op, name):
        key = (op, name)
        if key not in self.cache:
            guard = any_of(at for at, end, _ in self.exits if key in end.decisions())
            self.cache[key] = self.share(guard, 1)
        return self.cache[key]

    def buffer_access(self, expr, old):
        name = expr.t.s
        if name in self.buffers.bindings:
            root, version, parameter = self.buffers.bindings[name]
            if self.in_call_post and not old:
                version = None
        else:
            if ('read', name) not in self.effects:
                expr.t.fail('E21', f'missing effect read({name})')
            root, version, parameter = name, 0 if old else None, None
        ty = self.params[root][1]
        sub = expr.args[0]
        column = expr.args[1] if expr.op=='row_field' else 0
        field = ty.element(column)
        if sub.op=='lit' or sub.op=='const' and sub.args[0].unsigned:
            k = sub.args[0] if sub.op=='lit' else sub.args[0].value
            if not 0 <= k < ty.size:
                expr.t.fail('E24','postcondition index outside buffer')
            address, valid = bufferproof.Address(None,k), 'true'
        else:
            index = self.expression(sub)
            if index.domain or index.width not in (32,64):
                sub.t.fail('E71', 'buffer index must be u32 or u64')
            term = index.term if index.width==64 else f'((_ zero_extend 32) {index.term})'
            address = bufferproof.Address(term)
            valid = both(index.valid, f'(bvult {index.term} {word(ty.size,index.width)})')
        value = self.buffers.read(self,root,address,column,version)
        if parameter is not None and not self.in_call_post:
            key=f'arg{self.call_count}_{parameter}_b{len(self.argument_keys)}'
            self.define(key,field.width,value)
            self.argument_keys[key] = self.call_count, key
            self.buffers.show(self,key,name,ty,address,column)
            if sm.signed(field.domain):
                self.signed_names[key] = field.width
            elif fm.real(field.domain):
                self.float_names[key] = field.width
        return Value(value,field.width,field.domain,valid)

    def access(self, expr, *, old=False):
        name = expr.t.s
        if name in self.buffers.bindings or (self.bindings is None
                and name in self.params and self.params[name][1].buffer):
            return self.buffer_access(expr,old)
        if name in self.block_loans:
            ty = self.block_loans[name][0]
        elif name in self.loan_args:
            ty = self.loan_args[name][0]
        elif name in self.params:
            ty = self.params[name][1]
        else:
            expr.t.fail('E70', f'unknown resource {name}')
        if old and ty.kind!='view':
            expr.t.fail('E70','old() requires a memory object')
        if ty.kind not in ('view', 'slot', 'receipt'):
            expr.t.fail('E70', 'expected a row or record')
        if expr.op == 'member':
            index = expr.args[0]
        else:
            sub = expr.args[0]
            if sub.op == 'lit':
                index = sub.args[0]
            elif sub.op == 'const' and sub.args[0].unsigned:
                index = sub.args[0].value
            else:
                sub.t.fail('E70', 'postcondition index must be an integer constant')
        if not 0 <= index < ty.size:
            expr.t.fail('E24', 'postcondition index outside row')
        if expr.op == 'row_field':
            index = index * len(ty.record.fields) + expr.args[1]
        element = ty.element(index)
        if name in self.block_loans:
            _, root, parameter = self.block_loans[name]
            term = self.memory(root, index)
            if parameter is not None:
                key = f'arg{self.call_count}_{parameter}_{index}'
                if key not in self.argument_keys:
                    self.argument_keys[key] = (self.call_count, ty.label(name, index))
                    if sm.signed(element.domain):
                        self.signed_names[key] = element.width
                    elif fm.real(element.domain):
                        self.float_names[key] = element.width
                    self.define(key, element.width, term)
            return Value(term, element.width, element.domain)
        if name in self.loan_args:
            if not old and name in self.edit_args:
                return Value(self.edit_args[name][1][index], element.width, element.domain)
            return Value(self.loan_args[name][1][index],element.width,element.domain)
        if ty.kind == 'slot':
            cases = [
                (at, fields[name, index])
                for at, end, fields in self.exits
                if ('publish', name) in end.decisions()
            ]
            term = self.share(choose(cases, word(0, element.width)), element.width)
            return Value(term, element.width, element.domain, self.outcome('publish', name))
        if ('read', name) not in self.effects:
            expr.t.fail('E21', f'missing effect read({name})')
        if self.loop_fields is not None and not old:
            return Value(self.read_cell(self.loop_fields, name, index),element.width,element.domain)
        if ty.writable and not old and self.exits:
            cases=[(path,row[name,index] if (name,index) in row else self.memory(name,index))
                   for path,_,row in self.exits]
            if self.memory_paths is not None:
                # Materialize all input words above, including the ones needed
                # for replay on paths where the RHS is not evaluated.
                selected = [cases[i] for i in self.memory_paths]
                if selected:
                    first = selected[0][1]
                    if all(term == first for _, term in selected):
                        return Value(first, element.width, element.domain)
                    cases = selected
            term=self.share(choose(cases,word(0,element.width)),element.width)
            return Value(term,element.width,element.domain)
        return Value(self.memory(name, index), element.width, element.domain)

    def selected_paths(self, predicate, truth):
        """Only literal integer return codes can exclude a particular exit."""
        active = self.memory_paths
        if (
            self.bindings is not None
            or fm.real(self.proc.returns)
            or predicate.op not in ('==', '!=')
        ):
            return active
        result, constant = predicate.args
        if constant.op == 'result':
            result, constant = constant, result
        if result.op != 'result' or constant.op not in ('lit', 'const'):
            return active
        value = constant.args[0] if constant.op == 'lit' else constant.args[0].value
        mask = (1 << self.proc.result) - 1
        equal = (predicate.op == '==') == truth
        paths = range(len(self.exits)) if active is None else active
        chosen = []
        for i in paths:
            key = self.exits[i][1].result.key
            if type(key) is not int or ((key & mask) == (value & mask)) == equal:
                chosen.append(i)
        return tuple(chosen)

    def expression(self, expr, expected=None):
        if not self.expression_depth:
            self.prefix_root = prefix_conclusion(expr)
            self.selected_member = None
            self.differences.clear()
        if self.expression_depth >= MAX_DEPTH:
            expr.t.fail('E90', 'contract nesting limit exceeded')
        self.expression_depth += 1
        try:
            value = self._eval(expr, expected)
        finally:
            self.expression_depth -= 1
        if fm.real(value.domain) and not self.proc.fp:
            expr.t.fail('E18', 'floating expression requires uses [fp]')
        if expected and (value.width, value.domain) != expected:
            expr.t.fail('E71', 'postcondition operands must have the same type')
        return value

    def prefix(self, expr):
        if expr is not self.prefix_root or self.ordinal_name is not None:
            expr.t.fail('E70','symbolic all must be a whole claim or the conclusion of an implication')
        binder, upper, maximum, body = expr.args
        if self.points is None and self.proc.fp and (self.loop_names is not None or self.in_call_post):
            self.points = floatproof.Pointwise()
        if self.loop_names is not None and binder.s in self.loop_names:
            binder.fail('E11','all index shadows a live loop binding')
        if type(maximum) is not int or not 0 <= maximum <= 65536:
            expr.t.fail('E80','invalid symbolic all limit')
        bound = self.expression(upper)
        if bound.width not in (32,64) or bound.domain is not None:
            upper.t.fail('E71','symbolic all upper bound must be u32 or u64')
        # This is a free proof input, shared by base, step, exit and imported
        # guarantees. An unconstrained ordinal is never a runtime parameter.
        index = self.input('ordinal', Value('ordinal',32), 'all.index')
        self.ordinal_name = binder.s
        try:
            item = self.expression(body,(1,None))
        finally:
            self.ordinal_name = None
        position = index if bound.width==32 else f'((_ zero_extend 32) {index})'
        active = self.share(f'(bvult {position} {bound.term})',1)
        within = f'(bvule {bound.term} {word(maximum,bound.width)})'
        self.selected_member = both(bound.valid, within, active)
        return Value(f'(=> {active} {item.term})',1,
                     valid=both(bound.valid,within,f'(=> {active} {item.valid})'))

    def _eval(self, expr, expected):
        t, op, args = expr.t, expr.op, expr.args
        if op == 'prefix':
            return self.prefix(expr)
        if op=='name' and self.ordinal_name==t.s:
            return Value('ordinal',32)
        if self.loop_names is not None and op in ('name','result'):
            if op == 'result' or t.s not in self.loop_names:
                t.fail('E70', 'expected a live scalar in loop invariant')
            return self.loop_names[t.s]
        if self.bindings is not None and op in ('name', 'result'):
            return self.bindings[t.s]
        if op == 'result':
            return Value('ret', self.proc.result, self.proc.returns)
        if op == 'real' or op=='lit' and expected and fm.real(expected[1]):
            domain = expected[1] if expected and fm.real(expected[1]) else F64
            width = domain.width
            try:
                encoding = (fm.decimal(args[0],width) if op=='real' else
                        fm.literal_integer(args[0],width,negative_zero=t.s=='-' and not args[0]))
            except ValueError as ex:
                t.fail('E71',str(ex))
            return Value(word(encoding,width),width,domain)
        if op == 'to_int' or op in casts.TESTS:
            x = self.expression(args[0])
            if x.width == 1 or (x.domain and not (sm.signed(x.domain) or fm.real(x.domain))):
                t.fail('E71', 'numeric source required')
            key = args[1] if op == 'to_int' else op[5:]
            valid, term = casts.proof(x.term, x.width, x.domain, key)
            if op in casts.TESTS:
                return Value(self.share(valid, 1), 1, valid=x.valid)
            w, domain = INTEGER_TARGETS[key]
            return Value(self.share(term, w), w, domain, both(x.valid, valid))
        if op == 'to_float':
            target=args[1]
            x=self.expression(args[0],(target.width,target) if args[0].op=='real' else None)
            if x.width==1 or (x.domain and not (sm.signed(x.domain) or fm.real(x.domain))):
                t.fail('E71','floating conversion requires a number')
            term=floatproof.convert(x.term,x.width,x.domain,target.width)
            return Value(self.share(term,target.width),target.width,target,x.valid)
        if op in fm.FUNCTIONS:
            x=self.expression(args[0],expected if expected and fm.real(expected[1]) else None)
            if not fm.real(x.domain):
                t.fail('E71',f'{op} requires a floating operand')
            boolean=op in fm.PREDICATES
            w=1 if boolean else x.width
            term=self.share(self.float_term(op,x.width,x.term),w)
            return Value(term,w,None if boolean else x.domain,x.valid)
        if op == 'lit':
            width = expected[0] if expected else 64
            domain = expected[1] if expected else None
            if expected is None and t.s == '-':
                domain = I64
            if sm.signed(domain):
                if not domain.accepts(args[0]):
                    t.fail('E71', 'postcondition literal is out of signed range')
                return Value(word(args[0] % (1 << width), width), width, domain)
            if width == 1 or t.s == '-' or not 0 <= args[0] < 1 << width:
                t.fail('E71', 'postcondition literal is out of range')
            return Value(word(args[0], width), width)
        if op == 'name':
            if t.s not in self.params or self.params[t.s][1].kind != 'int':
                t.fail('E70', 'expected a scalar parameter or result')
            index, ty = self.params[t.s]
            return Value(f'p{index}', ty.width, ty.domain)
        if op == 'const':
            (c,) = args
            return Value(word(c.value % (1 << c.width) if sm.signed(c.domain) else c.value, c.width), c.width, c.domain)
        if op == 'neg':
            x = self.expression(args[0], expected)
            if fm.real(x.domain):
                return Value(self.share(floatproof.term(op,x.width,x.term),x.width),x.width,x.domain,x.valid)
            if not sm.signed(x.domain):
                t.fail('E71', 'unary minus requires a signed operand')
            valid = both(x.valid, f'(distinct {x.term} {word(1 << (x.width-1), x.width)})')
            return Value(self.share(f'(bvneg {x.term})', x.width), x.width, x.domain, valid)
        if op in ('in', '!in'):
            arg, lo, hi = args
            value = self.expression(arg)
            if not interval_fits(value.width, value.domain, lo, hi):
                t.fail('E71', 'range needs an integer and representable endpoints')
            test = interval_term(value.term, value.width, value.domain, lo, hi, op == '!in')
            return Value(self.share(test, 1), 1, valid=value.valid)
        if op in ('wrap','is','!is'):
            arg,d=args
            x=self.expression(arg,(d.width,None))
            test=membership(d,x.term)
            if op=='wrap':
                return Value(x.term,d.width,d,both(x.valid,test))
            return Value(test if op=='is' else f'(not {test})',1,valid=x.valid)
        if op=='unbox':
            x=self.expression(args[0])
            if not x.domain or not x.domain.value_class or x.domain.member!=t.s:
                t.fail('E91','unknown underlying value')
            return Value(x.term,x.width,valid=x.valid)
        if op in ('code', 'raw'):
            x = self.expression(args[0])
            if sm.signed(x.domain) or fm.real(x.domain):
                t.fail('E71', 'numeric values are not nominal codes')
            if x.domain and x.domain.value_class:
                t.fail('E91','use the underlying value member')
            if (op == 'raw' and not x.domain) or (x.domain and x.domain.address != (op == 'raw')):
                t.fail('E58', 'raw() is for addresses, code() is for enums and errors')
            if not x.domain:
                t.fail('E71', 'code() expects a nominal value')
            return Value(x.term, x.width, valid=x.valid)
        if op == 'acquire':
            t.fail('E70', 'postconditions cannot perform acquire')
        if op in ('reads', 'observed'):
            return self.history(*args)
        if op == 'before':
            if not self.has_order:
                self.lines.append('; aid: event order')
                self.has_order = True
            a = self.history(args[0], args[1], rank=True)
            b = self.history(args[2], args[3], rank=True)
            return Value(self.share(f'(bvult {a.term} {b.term})', 1), 1, valid=both(a.valid, b.valid))
        if op == 'unwritten':
            name = args[0].s
            if self.bindings is not None and name in self.edit_args:
                return Value(f'(not {self.edit_args[name][0]})', 1)
            if self.bindings is not None or name not in self.params or not self.params[name][1].writable:
                args[0].fail('E70', 'unwritten requires an edit or own memory parameter')
            if self.loop_fields is not None:
                return Value(self.share(f'(not {any_of(self.store_paths.get(name,()))})',1),1)
            key = (op, name)
            if key not in self.cache:
                written = any_of(self.store_paths.get(name, ()))
                self.cache[key] = self.share(f'(not {written})', 1)
            return Value(self.cache[key], 1)
        if op == 'outcome':
            name = args[0].s
            action = OUTCOMES[t.s]
            kind = 'slot' if action in ('publish', 'cancel') else 'receipt'
            if name not in self.params or self.params[name][1].kind != kind:
                args[0].fail('E70', f'{t.s} requires a {kind}')
            return Value(self.outcome(action, name), 1)
        if op in ('member', 'index', 'row_field'):
            return self.access(expr)
        if op=='old':
            return self.access(args[0],old=True)
        if op == '!':
            cond = self.expression(args[0], (1, None))
            return Value(f'(not {cond.term})', 1, valid=cond.valid)
        if op in LOGIC:
            a = self.expression(args[0], (1, None))
            outer = self.memory_paths
            if self.proc.fp:
                self.memory_paths = self.selected_paths(args[0], op != '||')
            try:
                b = self.expression(args[1], (1, None))
            finally:
                self.memory_paths = outer
            when = f'(not {a.term})' if op == '||' else a.term
            if self.selected_member is not None:
                self.selected_member = both(a.valid,when,self.selected_member)
            valid = both(a.valid, f'(=> {when} {b.valid})')
            term = self.share(f'({LOGIC[op]} {a.term} {b.term})', 1)
            return Value(term, 1, valid=valid)
        if op in ('bits', 'field'):
            if op == 'field':
                base, layout, member = args
                x = self.expression(base, (layout.width, None))
                shift, length = member.start, member.end - member.start
            else:
                x = self.expression(args[0], expected)
                shift, length = args[1:]
            if x.domain or x.width == 1 or not length or shift + length > x.width:
                t.fail('E71', 'invalid bit range in postcondition')
            return Value(bits(x.term, x.width, shift, length), x.width, valid=x.valid)
        if op == 'pack':
            layout, items = args
            values, spans, tests = [], [], []
            for field, argument in items:
                x = self.expression(argument, (layout.width, None))
                values.append(x.term)
                spans.append((field.start, field.end - field.start))
                tests.extend([x.valid, f'(bvule {x.term} {word(field.mask, x.width)})'])
            return Value(pack(values, spans, layout.width), layout.width, valid=both(*tests))
        context = None if op in RELATIONS or op == 'equal_or_both_nan' else expected
        if context is None and args[0].op in ('lit','real') and args[1].op in ('lit','real') and (
                args[0].op == 'real' or args[1].op == 'real'):
            context = (64,F64)
        if context is None and args[0].op == args[1].op == 'lit' and '-' in (args[0].t.s, args[1].t.s):
            context = (64, I64)
        if args[0].op in ('lit','real') and context is None:
            b = self.expression(args[1])
            a = self.expression(args[0], (b.width, b.domain))
        else:
            a = self.expression(args[0], context)
            b = self.expression(args[1], (a.width, a.domain))
        if op == 'equal_or_both_nan':
            if not fm.real(a.domain):
                t.fail('E71', 'equal_or_both_nan requires floating operands of the same type')
            choices = floatproof.zero_alternatives(a.term, b.term, a.width)
            if choices:
                self.zero_cases = self.zero_cases or choices
                formula = f'(or {choices[0]} {choices[1]})'
            else:
                formula = floatproof.equal_or_both_nan(a.term, b.term, a.width)
            term = self.share(formula, 1)
            return Value(term, 1, valid=both(a.valid, b.valid))
        if fm.real(a.domain):
            if op not in RELATIONS and op not in fm.OPERATORS:
                t.fail('E71',f'{op} is not a floating operation')
            w = 1 if op in RELATIONS else a.width
            division = self.quotients.get(a.term)
            if op in ('==', '!=') and division is not None and division == self.quotients.get(b.term):
                formula = floatproof.compare_quotients(op, *division)
            else:
                formula = self.float_term(op, a.width, a.term, b.term)
            # Named pointwise operations already have an exact definition.
            term = formula if formula.startswith('rounded') else self.share(formula, w)
            if op == '/':
                self.quotients[term] = (w, a.term, b.term)
            return Value(term,w,None if w==1 else a.domain,both(a.valid,b.valid))
        if sm.signed(a.domain):
            w = 1 if op in RELATIONS else a.width
            valid = both(a.valid, b.valid, defined(op, a.term, b.term, a.width, a.domain))
            term = self.integer_term(expr, a, b, w)
            return Value(term, w, None if w == 1 else a.domain, valid)
        if (a.width == 1 or a.domain) and op not in ('==', '!='):
            t.fail('E71', 'expected integer operands or nominal equality')
        # A checked product of two expressions creates a double-width
        # definedness test. Select the solver strategy before any query.
        if op == '*' and all(operand.op not in ('lit', 'const') for operand in args):
            if not self.has_symbolic_product:
                self.lines.append('; aid: symbolic product')
                self.has_symbolic_product = True
            if 'ret' in (a.term, b.term) and self.bindings is None:
                projected = self.result_product(a, b)
                if projected is not None:
                    return projected
        w = 1 if op in RELATIONS else a.width
        valid = both(a.valid, b.valid, defined(op, a.term, b.term, a.width))
        return Value(self.integer_term(expr, a, b, w), w, valid=valid)

    def opposite_updates(self, fields):
        """Only select the rewrite for a join updating opposite endpoints.

        This is a cost filter. The formula still checks the actual values.
        A later write to either endpoint must not reuse an earlier join.
        """
        if self.bindings is not None or self.loop_fields is not None or not self.conditional_fields:
            return False
        name, high, low = fields
        found = False
        for _, _, row in self.exits:
            if (name, high) not in row or (name, low) not in row:
                continue
            a = self.conditional_fields.get(row[name, high])
            b = self.conditional_fields.get(row[name, low])
            if a is None or b is None or a[0] != b[0] or a[1] == b[1]:
                return False
            found = True
        return found

    def integer_term(self, expr, a, b, width):
        op = expr.op
        formula = binary(op, a.term, b.term, a.domain)
        if op == '-' and (fields := record_difference(expr)):
            self.differences[id(expr)] = fields, (a.term, b.term)
        elif op in ('<', '<=', '>', '>=') and self.differences:
            left, right = (self.differences.get(id(n)) for n in expr.args)
            if left and right:
                (x, x_old), lhs = left
                (y, y_old), rhs = right
                if x == y and x_old != y_old and self.opposite_updates(x):
                    formula = difference_order(op, formula, lhs, rhs, a.width, a.domain)
        return self.share(formula, width) if sm.signed(a.domain) else self.address_expression(formula, width)

    def result_product(self, a, b):
        """Pull the zero case out of a product with a single possible result word."""
        keys = {end.result.key for _, end, _ in self.exits}
        if len(keys) != 2 or 0 not in keys:
            return None
        factor, = keys - {0}
        if type(factor) is not str:
            return None
        w = a.width
        x, y = (factor if v.term == 'ret' else v.term for v in (a, b))
        zero = word(0, w)
        empty = f'(= ret {zero})'
        value = self.share(f'(ite {empty} {zero} {binary("*", x, y)})', w)
        # Prove the projection in this claim, independently of other claims.
        # Even a zero product needs both operands to be defined.
        nonzero = both(f'(= ret {factor})', defined('*', x, y, w))
        return Value(value, w, valid=both(a.valid, b.valid, f'(or {empty} {nonzero})'))

    def program(self):
        return '\n'.join(self.lines) + '\n'

    @staticmethod
    def queries(program, count):
        check = solver_bridge.check_command(program)
        checks = [f'(push 1)\n(assert (not claim{i}))\n{check}\n(pop 1)\n' for i in range(count)]
        return program + ''.join(checks)

    def smt2(self):
        if self.windows:
            return solver_bridge.grouped_queries(self.program(), self.windows)
        return self.queries(self.program(), self.count)

    def issue(self, program, names, timings=None):
        if self.windows:
            return solver_bridge.solve_grouped(
                program, self.count, names, self.group_size, self.leading, timings=timings
            )
        if timings is not None:
            return solver_bridge.solve(program, self.count, names, timings=timings)
        return solver_bridge.solve(program, self.count, names)

    def summary(self):
        # A newly assembled query is not itself evidence of a proof.
        return self.check().summary()

    def shorten(self, at, program, names, index, values, limit):
        """After a rejection only, find a shorter witness of the same failure."""
        keys = [site.active for site in self.reads[:limit]]

        def length(model):
            if any(model[site.active] not in (0, 1) for site in self.reads):
                at.fail('E74', 'invalid acquisition reachability flag')
            return sum(model[key] for key in keys)

        low, high = 0, length(values)
        if high <= 1:
            return values
        weight = f'(bvadd {" ".join(keys)})'
        cause = values[f'd{index}']
        fixed = program + f'(assert (= d{index} {word(cause, 32)}))\n'
        while low < high:
            bound = (low + high) // 2
            query = fixed + f'(assert (bvule {weight} {word(bound, 32)}))\n'
            try:
                shorter = solver_bridge.replay_claim(query, index, names)
            except solver_bridge.SolverError:
                # The original SAT witness is sufficient to reject the source.
                break
            if shorter is None:
                low = bound + 1
                continue
            failed, candidate = shorter
            if (
                failed != index
                or candidate.keys() != set(names)
                or candidate['coverage'] != 1
                or not 0 <= candidate['site'] < len(self.exits)
                or candidate[f'd{index}'] != cause
                or not low <= length(candidate) <= bound
            ):
                at.fail('E74', 'inconsistent shorter counterexample')
            values = candidate
            high = length(candidate)
        return values

    def unknown(self, program, failure, refinement=None):
        """Recover the source obligation, not just the first token of the proof."""
        i = failure.index
        proc = self.proc
        details = dict(procedure=proc.name.s, status='unknown', timeout_ms=solver_bridge.TIMEOUT_MS)
        notes = []
        prefix = None
        last = None
        if refinement is not None:
            details['refinement'] = True
            if i is not None:
                prefix = tuple((n, n + 1) for n in range(refinement[0], i + 1))
        elif self.windows and i is not None:
            prefix = self.windows[: i + 1]
            i, last = prefix[-1]
        if i is None:
            token = proc.requires[0].t
            strategy = (
                solver_bridge.PRODUCT_CHECK if solver_bridge.PRODUCT_CHECK in program else '(check-sat)'
            )
            details.update(phase='entry', query=1, requirements=len(proc.requires), strategy=strategy)
            if len(proc.requires) == 1:
                details['condition'] = 1
            notes.extend(Note(c.t, 'also part of the joint entry check') for c in proc.requires[1:])
            subject = 'entry feasibility'
        else:
            claim = i + 1
            width = 1 if refinement is not None else solver_bridge.widest(self.windows)
            details.update(
                claim=claim,
                query=(len(prefix) if prefix else claim) + int(bool(proc.requires)),
                strategy=solver_bridge.plan_command(program, width),
            )
            if last is not None and last > claim:
                first_condition = claim - self.leading
                last_condition = last - self.leading
                token = proc.ensures[first_condition - 1].t
                details.update(
                    phase='ensures_group',
                    last_claim=last,
                    first_condition=first_condition,
                    last_condition=last_condition,
                )
                subject = f'postconditions {first_condition}..{last_condition}'
                notes.append(Note(proc.ensures[last_condition - 1].t, 'last member of this proof group'))
            elif i < len(self.calls):
                token, callee, clause, number, (call_id, _) = self.calls[i]
                details.update(phase='call', callee=callee.name.s, call=call_id, condition=number)
                notes.append(Note(clause.t, f'requirement {number} declared here'))
                subject = f'call {call_id} to {callee.name.s}, requirement {number}'
            elif i < self.leading:
                test = self.invariants[i-len(self.calls)]
                token = test.token
                details.update(phase=test.phase,condition=test.number)
                subject = f'{test.phase} condition {test.number}'
            elif proc.ensures:
                number = claim - self.leading
                token = proc.ensures[number - 1].t
                details.update(phase='ensures', condition=number)
                subject = f'postcondition {number}'
                if family := proc.families.get(number):
                    details['family'] = dict(binder=family[0], index=family[1])
                    subject += f' ({family[0]}={family[1]})'
            else:
                token = proc.name
                details['phase'] = 'coverage'
                subject = 'exit coverage'
        if failure.reason:
            details['reason_unknown'] = failure.reason
        reason = f' ({failure.reason})' if failure.reason else ''
        message = (
            f'solver returned unknown{reason} in {proc.name.s}, {subject}, query {details["query"]}, '
            f'{details["strategy"]}, budget {details["timeout_ms"]} ms'
        )
        error = AidError(token, 'E74', message, notes)
        error.proof = details
        # Retain exactly the original definitions on UNKNOWN. A CLI export
        # reconstructs only the solver command prefix, without a second solve.
        error.unproved_program = program
        if prefix:
            # A leading singleton prefix need not identify the original plan.
            error.unproved_queries = solver_bridge.grouped_queries(program, prefix, command=details['strategy'])
        return error

    def validate_witness(self, at, names, failure):
        if type(failure) is not tuple or len(failure) != 2:
            at.fail('E74', 'invalid counterexample')
        index, values = failure
        if (
            type(index) is not int or not 0 <= index < self.count
            or not isinstance(values, dict) or values.keys() != set(names)
            or type(values['site']) is not int or not 0 <= values['site'] < len(self.exits)
            or values[f'd{index}'] not in (0, 1)
        ):
            at.fail('E74', 'invalid counterexample')
        if values['coverage'] != 1:
            at.fail('E74', 'expected exactly one reachable exit per input')
        if index in self.members and (
            values[self.members[index]] not in (0, 1)
            or type(values.get('ordinal')) is not int or not 0 <= values['ordinal'] < 2**32
        ):
            at.fail('E74', 'invalid symbolic family witness')

    def check(self) -> VerifiedPostconditions:
        count = self.count
        at = (
            self.proc.requires[0].t
            if self.proc.requires
            else self.calls[0][0]
            if self.calls
            else self.invariants[0].token
            if self.invariants
            else self.proc.ensures[0].t
        )
        program = self.program()
        names = [
            *self.inputs,
            *self.buffers.offsets,
            *(site.active for site in self.reads),
            *self.argument_keys,
            *self.members.values(),
            'ret',
            'site',
            'coverage',
            *(f'd{i}' for i in range(count)),
        ]
        refinement = None
        isolated = False
        try:
            session = _active_session.get()
            if session is None:
                failure = self.issue(program, names)
            else:
                failure = session.check(self, program, count, names)
            if self.windows and failure is not None:
                if type(failure) is not tuple or len(failure) != 2:
                    raise solver_bridge.SolverError('invalid failed group')
                group, values = failure
                if type(group) is not int or not 0 <= group < len(self.windows):
                    raise solver_bridge.SolverError('invalid failed group')
                start, stop = self.windows[group]
                if start + 1 == stop:
                    if values is None:
                        raise solver_bridge.SolverError('missing singleton witness')
                    failure = start, values
                else:
                    if values is not None:
                        raise solver_bridge.SolverError('unexpected model for a composite group')
                    # A SAT conjunction identifies no particular false member.
                    # Check just this range in a new context, in source order.
                    refinement = start, stop
                    failure = solver_bridge.solve_span(program, start, stop, names)
                    if (
                        type(failure) is not tuple or len(failure) != 2
                        or type(failure[0]) is not int or not start <= failure[0] < stop
                    ):
                        raise solver_bridge.SolverError(
                            'group failure not confirmed by an individual claim'
                        )
            if failure is not None:
                self.validate_witness(at, names, failure)
                index = failure[0]
                # An ordinal is chosen by the solver, unlike a statically
                # expanded index. Earlier queries can bias that choice. Obtain
                # the model of the already rejected member in a fresh context
                # unless it was the first ungrouped check in that context.
                first = refinement[0] if refinement else 0
                grouped = self.windows and refinement is None
                if index in self.members and (grouped or index != first):
                    isolated = True
                    refinement = index, index + 1
                    witness = solver_bridge.replay_claim(program, index, names)
                    if witness is None:
                        raise solver_bridge.SolverError('symbolic violation not confirmed')
                    self.validate_witness(at, names, witness)
                    if witness[0] != index:
                        raise solver_bridge.SolverError('different failed claim during witness replay')
                    failure = witness
        except solver_bridge.Infeasible:
            if isolated:
                at.fail('E74', 'entry became infeasible during witness replay')
            if refinement:
                at.fail('E74', 'entry became infeasible during group diagnosis')
            at.fail('E75', 'no input satisfies the function requirements')
        except solver_bridge.Unknown as exc:
            lo, hi = refinement or (0, len(self.windows) if self.windows else count)
            if (exc.index is None and not self.proc.requires) or (
                exc.index is not None and (type(exc.index) is not int or not lo <= exc.index < hi)
            ):
                at.fail('E74', 'unknown result for an invalid proof position')
            raise self.unknown(program, exc, refinement) from exc
        except solver_bridge.SolverError as exc:
            at.fail('E74', str(exc))
        if failure is None:
            return VerifiedPostconditions(
                self.proc.name.s,
                len(self.exits),
                count,
                solver_bridge.grouped_queries(program, self.windows)
                if self.windows
                else self.queries(program, count),
                len(self.proc.requires),
                len(self.calls),
                self.group_size,
                len(self.invariants),
            )
        index, values = failure
        limit = len(self.reads)
        if index < len(self.calls):
            limit = self.call_reads[self.calls[index][4][0]]
        values = self.shorten(at, program, names, index, values, limit)
        if self.boolean_names or self.float_names or self.signed_names or sm.signed(self.proc.returns):
            values = {key: self.decode_word(key, value) for key, value in values.items()}
        _, end, _ = self.exits[values['site']]
        example = {}
        for key, label in self.inputs.items():
            if key != 'ordinal' and not key.startswith(('c','a')):
                actual_label = self.buffers.label(key,label,values)
                if actual_label is not None:
                    example[actual_label] = str(values[key])
        observations = {name: [] for name, (_, ty) in self.params.items() if ty.kind == 'signal'}
        order = []
        for site in self.reads[:limit]:
            if values[site.active]:
                value = str(values[site.symbol])
                observations[site.signal].append(value)
                order.append(site.signal)
                example[f'acquire({site.signal})#{len(order)}'] = value
        history = dict(observations=observations, acquire_order=order) if observations else {}
        result = values['ret']
        name = (self.proc.returns.label(result) if self.proc.returns else None) or str(result)
        context = 'for a reachable input'
        heading = 'counterexample: '
        if self.steps:
            context, heading = 'in the induction model', 'induction model: '
        elif self.call_count and index >= self.leading:
            # A callee result is constrained by its contract only. Do not
            # imply that executing the body reproduces an arbitrary model.
            context, heading = 'in the modular call model', 'modular call model: '
        note = heading + (
            ', '.join(f'{k}={v}' for k, v in example.items()) or 'no inputs')
        if observations:
            note += '\nobservations: ' + ', '.join(
                f'{name}=[{", ".join(words)}]' for name, words in observations.items()
            )
        cause = 'false' if values[f'd{index}'] else 'undefined'
        if index < len(self.calls):
            token, callee, clause, number, (call_id, _) = self.calls[index]
            arguments = {}
            for key, (i,label) in self.argument_keys.items():
                if i == call_id:
                    actual_label = self.buffers.label(key,label,values)
                    if actual_label is not None:
                        arguments[actual_label] = str(values[key])
            actual = ', '.join(f'{k}={v}' for k, v in arguments.items())
            error = AidError(
                token,
                'E76',
                f'{callee.name.s} requirement {number} is {cause} ' +
                ('in the induction model' if self.steps else 'on a reachable call'),
                [
                    Note(clause.t, f'required here for {callee.name.s}({actual})'),
                    Note(self.proc.name, note),
                ],
            )
            error.counterexample = dict(
                condition=number,
                cause=cause,
                inputs=example,
                arguments=arguments,
                callee=callee.name.s,
                requirement_line=clause.t.line,
                **history,
            )
            raise error
        elif index < self.leading:
            check = self.invariants[index - len(self.calls)]
            base = check.phase == 'invariant_base'
            k = 0 if base else values[check.loop.result.key]
            where = 'initialization' if base else 'preservation'
            label = self.inputs[check.loop.result.key]
            example[label] = str(k)
            error = AidError(check.token, 'E88', f'invariant {check.number} is {cause} during {where}',
                             [Note(check.loop.token, f'{check.loop.index.s}={k}'),
                              Note(self.proc.name, 'induction model: '+', '.join(f'{n}={v}' for n,v in example.items()))])
            error.counterexample = dict(phase=check.phase, condition=check.number, cause=cause,
                                        inputs=example, iteration=str(k), modular=True)
            clause = check.loop.invariants[check.number-1]
            if values.get(self.members.get(index)) == 1 and (prefix:=prefix_conclusion(clause)):
                error.counterexample['family']=dict(binder=prefix.args[0].s,index=values['ordinal'])
                error.notes=(*error.notes,Note(prefix.t,f'{prefix.args[0].s}={values["ordinal"]}'))
            raise error
        else:
            number = index - self.leading + 1
            if number > len(self.proc.ensures):
                at.fail('E74', 'invalid coverage counterexample')
            clause = self.proc.ensures[number - 1]
            family = self.proc.families.get(number)
            if values.get(self.members.get(index)) == 1 and (prefix:=prefix_conclusion(clause)):
                family = prefix.args[0].s, values['ordinal']
            element = f' ({family[0]}={family[1]})' if family else ''
            error = AidError(
                clause.t,
                'E72',
                f'postcondition {number}{element} is {cause} {context}',
                [Note(end.token, f'exit with result {name}'), Note(self.proc.name, note)],
            )
        error.counterexample = dict(
            condition=number,
            cause=cause,
            inputs=example,
            result=str(result),
            exit_line=end.token.line,
            actions=[dict(action=op, resource=r) for op, r in end.decisions()],
            **history,
        )
        if family:
            error.counterexample['family'] = dict(binder=family[0], index=family[1])
        if self.call_count or self.steps:
            error.counterexample['modular'] = True
        raise error
