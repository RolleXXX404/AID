"""Build typed control flow and check source-level resource and integer rules."""
from __future__ import annotations
from dataclasses import dataclass, replace

from flow import Block, Branch, Checked, Compute, Finish, Graph, Jump, Phi, Ref, Stage
from aidopt import fuse_guards as optimize_prefix
from flowcheck import verify_graph, verify_guard_fusion
from lower import emit_ir
from syntax import Note, Parser, Procedure, Token, Wire


@dataclass(frozen=True)
class Value:
    ref: Ref
    lo: int
    hi: int
    origin: Note | None = None

    @property
    def w(self):
        return self.ref.width

    @property
    def interval(self):
        return f'{self.lo}..{self.hi}'


def top(ref):
    return Value(ref, 0, (1 << ref.width) - 1)


@dataclass
class State:
    names: dict[str, Value]
    pending: dict[int, tuple[Token, Ref]]
    observed: set[int]
    path: list[Note]

    def fork(self):
        return State(self.names.copy(), self.pending.copy(), self.observed.copy(), self.path.copy())

    def fail(self, token, code, message, *values, notes=()):
        origins = [v.origin for v in values if v.origin is not None]
        token.fail(code, message, notes=dict.fromkeys([*self.path, *origins, *notes]))


@dataclass
class Module:
    procs: dict[str, Procedure]
    widths: dict[int, int]
    wires: dict[str, Wire]
    graphs: dict[str, Graph]
    target: str

    @property
    def ir(self):
        return emit_ir(self.procs, self.graphs, self.target)


CMP = {'==', '!=', '<', '>', '<=', '>='}
EFFECTS = {'read': ('view', 'receipt'), 'acquire': ('signal',),
           'publish': ('slot',), 'consume': ('receipt',)}


def narrow(env, cond, truth):
    # Only refine immutable 'identifier CMP literal' on the relevant edge.
    # Contradictory guards yield no extra precision. Dead paths still type-check.
    edge = 'true' if truth else 'false'
    env.path.append(Note(cond.t, f'{edge} branch of this condition'))
    if cond.op not in CMP:
        return
    a, b = cond.args
    op = cond.op
    if a.op == 'lit' and b.op == 'name':
        a, b = b, a
        op = {'==': '==', '!=': '!=', '<': '>', '>': '<', '<=': '>=', '>=': '<='}[op]
    if a.op != 'name' or b.op != 'lit':
        return
    old = env.names[a.t.s]
    op = op if truth else {
        '==': '!=', '!=': '==', '<': '>=', '>': '<=', '<=': '>', '>=': '<'
    }[op]
    k = b.args[0]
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
        env.names[a.t.s] = replace(old, lo=lo, hi=hi)
        env.path[-1] = Note(cond.t, f'{edge} branch gives {a.t.s} {op} {k}, range {lo}..{hi}')
    else:
        env.path[-1] = Note(cond.t, f'{edge} branch contradicts {a.t.s} in {old.interval}, '
                                    'the branch is still checked')


class Checker:
    def __init__(self, p, widths, target):
        self.p, self.widths, self.target = p, widths, target
        self.resources = {}
        self.linear = None
        self.effects = {}
        self.blocks = []
        self.current = 'entry'
        self.instructions = []
        self.tmp = self.label = 0

    def fresh(self, width):
        self.tmp += 1
        return Ref(f't{self.tmp}', width)

    def operation(self, token, op, width, args, *, resource=None, spans=()):
        ref = self.fresh(width)
        self.instructions.append(Compute(token, op, ref, tuple(args), resource, tuple(spans)))
        return ref

    def labels(self):
        self.label += 2
        return f'b{self.label-1}', f'b{self.label}'

    def terminate(self, end):
        self.blocks.append(Block(self.current, tuple(self.instructions), end))
        self.instructions = []

    def check_name(self, env, t):
        if t.s in env.names or t.s in self.resources:
            t.fail('E11', 'duplicate name or shadowing')

    def resource(self, t, kinds, effect=None):
        if t.s not in self.resources or self.resources[t.s].kind not in kinds:
            t.fail('E20', f'expected {", ".join(kinds)} resource')
        if effect and (effect, t.s) not in self.effects:
            t.fail('E21', f'missing effect {effect}({t.s})')
        return self.resources[t.s]

    def function(self):
        env = State({}, {}, set(), [])
        if self.p.name.s in {'memset','memcpy','memmove','memcmp','bzero','bcopy','bcmp'} or self.p.name.s.startswith('__'):
            self.p.name.fail('E06', 'reserved runtime symbol')

        for i, (name, ty) in enumerate(self.p.params):
            self.check_name(env, name)
            if self.target == 'wasm32' and ty.kind in ('slot', 'receipt', 'signal'):
                name.fail('E07', 'no linear or atomic resources in the single-threaded wasm32 profile')
            if ty.kind == 'int':
                env.names[name.s] = top(Ref(f'p{i}', ty.width))
            else:
                self.resources[name.s] = ty
                if ty.kind in ('slot', 'receipt'):
                    if self.linear is not None:
                        name.fail('E22', 'only one linear endpoint per procedure')
                    self.linear = name.s
        for t, name, code in self.p.effects:
            self.resource(name, EFFECTS[t.s])
            key = t.s, name.s
            if key in self.effects:
                t.fail('E23', 'duplicate effect')
            if code is not None and code >= 1 << self.p.result:
                t.fail('E10', 'success code exceeds result type')
            self.effects[key] = code
        if self.linear:
            effect = 'publish' if self.resources[self.linear].kind == 'slot' else 'consume'
            if (effect, self.linear) not in self.effects:
                self.p.name.fail('E21', f'missing {effect}({self.linear}) on CODE contract')
        self.block(env, self.p.body, self.p.name)
        return Graph(tuple(self.blocks))

    def value(self, env, n, expected=None):
        v = self.compute(env, n, expected)
        if expected is not None and v.w != expected:
            n.t.fail('E12', f'type mismatch: expected {expected} bits, got {v.w}')
        self.widths[id(n)] = v.w
        return v

    def compute(self, env, n, expected):
        t, op, args = n.t, n.op, n.args
        if op == 'lit':
            k, w = args[0], expected or 64
            if w == 1 or k >= 1 << w:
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
                x = self.value(env, base, expected)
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
        if op == 'index':
            ty = self.resource(t, EFFECTS['read'], 'read')
            i = self.value(env, args[0])
            if i.w == 1 or i.hi >= ty.size:
                got = 'bool' if i.w == 1 else i.interval
                env.fail(t, 'E24', f'index not proven within 0..{ty.size-1}, got {got}', i)
            if ty.kind == 'receipt' and i.lo == i.hi:
                env.observed.add(i.lo)
            return top(self.operation(t, op, ty.width, [i.ref], resource=t.s))
        context = None if op in CMP else expected
        if args[0].op == 'lit' and context is None:
            b = self.value(env, args[1])
            a = self.value(env, args[0], b.w)
        else:
            a = self.value(env, args[0], context)
            b = self.value(env, args[1], a.w)
        if a.w == 1:
            t.fail('E12', 'integer operand required')
        if op in CMP:
            return top(self.operation(t, op, 1, [a.ref, b.ref]))
        w, full = a.w, (1 << a.w) - 1
        lo, hi = 0, full
        if op == '+':
            lo, hi = a.lo + b.lo, a.hi + b.hi
        elif op == '-':
            lo, hi = a.lo - b.hi, a.hi - b.lo
        elif op == '*':
            lo, hi = a.lo * b.lo, a.hi * b.hi
        elif op in ('>>', '<<'):
            if b.hi >= w:
                env.fail(t, 'E15', f'shift count requires 0..{w - 1}, got {b.interval}', b)
            if op == '>>':
                lo, hi = a.lo >> b.hi, a.hi >> b.lo
        elif op == '&':
            hi = min(a.hi, b.hi)
        if lo < 0 or hi > full:
            env.fail(t, 'E16', f'possible overflow in {op}, computed {lo}..{hi} outside u{w} '
                     f'(0..{full}). Use a guard, checked operation or {op}%', a, b)
        return Value(self.operation(t, op, w, [a.ref, b.ref]), lo, hi)

    def checked(self, env, st):
        name, left, right, failure, annotation = st.args
        self.check_name(env, name)
        if left.op == 'lit' and annotation is None:
            y = self.value(env, right)
            x = self.value(env, left, y.w)
        else:
            x = self.value(env, left, annotation)
            y = self.value(env, right, x.w)
        if x.w == 1:
            st.t.fail('E12', 'integer operand required')
        result = self.fresh(x.w)
        bad, ok = self.labels()
        op = st.t.s.removesuffix('_checked')
        self.terminate(Checked(st.t, op, x.ref, y.ref, result, bad, ok))
        self.current = bad
        failed = env.fork()
        failed.path.append(Note(st.t, f'overflow branch of {st.t.s}'))
        self.block(failed, failure, st.t)
        self.current = ok
        env.names[name.s] = top(result)
        env.path.append(Note(st.t, f'{st.t.s} succeeded, {name.s} has range {env.names[name.s].interval}'))

    def finish(self, env, st):
        if st.op == 'return':
            if self.linear:
                env.fail(st.t, 'E30', f'live linear resource {self.linear} on return')
            result = self.value(env, st.args[0], self.p.result)
        else:
            endpoint, code = st.args
            action = 'publish' if st.op in ('publish', 'cancel') else 'consume'
            ty = self.resource(endpoint, EFFECTS[action], action)
            result = self.value(env, code, self.p.result)
            success = self.effects[action, endpoint.s]
            if st.op == action:
                if result.lo != success or result.hi != success:
                    env.fail(st.t, 'E31', f'{action} requires {success}, got {result.interval}', result)
                if action == 'publish':
                    missing = sorted(set(range(ty.size)) - env.pending.keys())
                    if missing:
                        env.fail(st.t, 'E32', f'uninitialized fields {missing}')
                else:
                    missing = sorted(set(range(ty.size)) - env.observed)
                    if missing:
                        env.fail(st.t, 'E38', f'receipt fields not read on every live path {missing}')
            elif result.lo <= success <= result.hi:
                env.fail(st.t, 'E33', f'{st.op} range {result.interval} includes '
                         f'{action} code {success}', result)
        self.terminate(Finish(st.t, st.op, result.ref, self.linear))

    def merge(self, base, paths, token):
        """Join only live arms. Names introduced by either arm stay local."""
        left, *others = paths.values()
        if not others:
            left.names = {k: left.names[k] for k in base.names}
            return left
        right, = others
        if left.pending.keys() != right.pending.keys():
            yes = sorted(left.pending.keys() - right.pending.keys())
            no = sorted(right.pending.keys() - left.pending.keys())
            notes = [Note(path.pending[i][0], f'{self.linear}[{i}] staged on only one path')
                     for path, indices in ((left, yes), (right, no)) for i in indices]
            base.fail(token, 'E37', f'incompatible staged fields for {self.linear} at join, '
                      f'only in true branch {yes}, only in false branch {no}', notes=notes)
        result = base.fork()
        result.observed = left.observed & right.observed
        result.path.append(Note(token, 'both branches reach this continuation'))
        for key, old in base.names.items():
            a, b = left.names[key], right.names[key]
            lo, hi = min(a.lo, b.lo), max(a.hi, b.hi)
            origin = old.origin
            if (a.lo, a.hi) != (b.lo, b.hi):
                origin = Note(token, f'{key} joins {a.interval} and {b.interval} as {lo}..{hi}')
            result.names[key] = replace(old, lo=lo, hi=hi, origin=origin)
        for i in sorted(left.pending.keys() - base.pending.keys()):
            inputs = tuple((label, path.pending[i][1]) for label, path in paths.items())
            ref = inputs[0][1]
            if ref != inputs[1][1]:
                ref = self.fresh(ref.width)
                self.instructions.append(Phi(token, self.linear, i, ref, inputs))
            result.pending[i] = token, ref
        return result

    def conditional(self, env, st, labels, can_continue):
        paths = {}
        join = None
        for truth, label, arm in zip((True, False), labels, st.args[1:], strict=True):
            path = env.fork()
            narrow(path, st.args[0], truth)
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

    def block(self, env, body, origin, *, fallthrough=False):
        done = False
        for position, st in enumerate(body):
            if done:
                st.t.fail('E34', 'statement after terminal operation')
            op, args = st.op, st.args
            if op == 'let':
                name, rhs, annotation = args
                self.check_name(env, name)
                val = self.value(env, rhs, annotation)
                ref = self.operation(name, 'bind', val.w, [val.ref])
                binding = Note(name, f'{name.s} bound to {rhs.op} with range {val.interval}')
                env.names[name.s] = replace(val, ref=ref, origin=binding)
            elif op == 'checked':
                self.checked(env, st)
            elif op == 'stage':
                slot, i, rhs = args
                ty = self.resource(slot, EFFECTS['publish'])
                if i >= ty.size:
                    env.fail(st.t, 'E24', f'field {i} outside slot range 0..{ty.size-1}')
                if i in env.pending:
                    env.fail(st.t, 'E35', f'field {i} already staged',
                             notes=[Note(env.pending[i][0], 'first staged here')])
                val = self.value(env, rhs, ty.width)
                self.instructions.append(Stage(st.t, slot.s, i, val.ref))
                env.pending[i] = st.t, val.ref
            elif op in ('guard', 'if'):
                cond = self.value(env, args[0], 1)
                yes, no = self.labels()
                self.terminate(Branch(st.t, cond.ref, yes, no))
                if op == 'guard':
                    other = env.fork()
                    narrow(other, args[0], False)
                    narrow(env, args[0], True)
                    self.current = no
                    self.block(other, args[1], st.t)
                    self.current = yes
                else:
                    live = self.conditional(env, st, (yes, no), fallthrough or position + 1 < len(body))
                    if live is None:
                        done = True
                    else:
                        env = live
            else:
                self.finish(env, st)
                done = True
        if not done:
            if fallthrough:
                return env
            env.fail(origin, 'E36', 'all paths must return or resolve their linear resource')
        return None


def compile_source(source: str, target: str = 'aarch64', *, fuse_guards: bool = True) -> Module:
    if type(fuse_guards) is not bool:
        raise ValueError('fuse_guards must be a boolean')
    if target not in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
        raise ValueError(f'unknown target {target!r}')
    procs, widths, graphs = {}, {}, {}
    parser = Parser(source)
    for p in parser.module():
        if p.name.s in procs:
            p.name.fail('E11', 'duplicate procedure')
        procs[p.name.s] = p
        graph = Checker(p, widths, target).function()
        verify_graph(p, graph, target)
        if fuse_guards:
            candidate = optimize_prefix(p, graph)
            if candidate is not graph:
                verify_guard_fusion(p, graph, candidate, target)
                graph = candidate
        graphs[p.name.s] = graph
    return Module(procs, widths, parser.wires, graphs, target)
