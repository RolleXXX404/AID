"""Static checking and SSA lowering for the closed, acyclic Core 0.1 subset."""
from __future__ import annotations
from dataclasses import dataclass, replace
from syntax import Parser, Procedure, Wire


@dataclass(frozen=True)
class Value:
    ref: str
    w: int
    lo: int
    hi: int

    @property
    def typed(self):
        return f'i{self.w} {self.ref}'


def top(ref, w):
    return Value(ref, w, 0, (1 << w) - 1)


@dataclass
class State:
    names: dict[str, Value]
    pending: dict[int, Value]

    def fork(self):
        return State(self.names.copy(), self.pending.copy())


@dataclass
class Module:
    procs: dict[str, Procedure]
    widths: dict[int, int]
    ir: str
    wires: dict[str, Wire]


CMP = {'==': 'eq', '!=': 'ne', '<': 'ult', '>': 'ugt', '<=': 'ule', '>=': 'uge'}
BIN = {'+': 'add', '-': 'sub', '*': 'mul', '&': 'and', '|': 'or', '^': 'xor',
       '<<': 'shl', '>>': 'lshr'}
EFFECTS = {'read': 'view', 'acquire': 'signal', 'publish': 'slot'}


def narrow(env, cond, truth):
    # Only refine immutable 'identifier CMP literal' on the relevant edge.
    # Contradictory guards yield no extra precision. Dead paths still type-check.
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


class Lower:
    def __init__(self, p, widths, decls, target):
        self.p, self.widths, self.decls, self.target = p, widths, decls, target
        self.resources = {}
        self.slot = None
        self.effects = {}
        self.lines = []
        self.tmp = self.label = 0

    def ins(self, text):
        self.lines.append('  ' + text)

    def fresh(self, rhs):
        self.tmp += 1
        name = f'%v{self.tmp}'
        self.ins(f'{name} = {rhs}')
        return name

    def branch(self, cond):
        self.label += 2
        y, n = f'b{self.label-1}', f'b{self.label}'
        self.ins(f'br i1 {cond}, label %{y}, label %{n}')
        return y, n

    def mark(self, label):
        self.lines.append(label + ':')

    def check_name(self, env, t):
        if t.s in env.names or t.s in self.resources:
            t.fail('E11', 'duplicate name or shadowing')

    def resource(self, t, kind, effect=None):
        if t.s not in self.resources or self.resources[t.s][0].kind != kind:
            t.fail('E20', f'expected {kind} resource')
        if effect and (effect, t.s) not in self.effects:
            t.fail('E21', f'missing effect {effect}({t.s})')
        return self.resources[t.s]

    def function(self):
        env = State({}, {})
        signature = []
        if self.p.name.s in {'memset','memcpy','memmove','memcmp','bzero','bcopy','bcmp'} or self.p.name.s.startswith('__'):
            self.p.name.fail('E06', 'reserved runtime symbol')

        for i, (name, ty) in enumerate(self.p.params):
            self.check_name(env, name)
            if self.target == 'wasm32' and ty.kind in ('slot','signal'):
                name.fail('E07', 'no slots or signals in the single-threaded wasm32 profile')
            ref = f'%p{i}'
            if ty.kind == 'int':
                env.names[name.s] = top(ref, ty.width)
                ext = ' signext' if self.target == 'riscv64' and ty.width == 32 else ''
                signature.append(f'i{ty.width}{ext} {ref}')
            else:
                self.resources[name.s] = (ty, ref)
                signature.append(f'ptr {ref}')
                if ty.kind == 'slot':
                    if self.slot is not None:
                        name.fail('E22', 'Core permits only one slot per procedure')
                    self.slot = name.s
                    extra = ' signext' if self.target == 'riscv64' else ''
                    signature.extend([f'ptr {ref}tail', f'i32{extra} {ref}next'])
        for t, name, code in self.p.effects:
            self.resource(name, EFFECTS[t.s])
            key = t.s, name.s
            if key in self.effects:
                t.fail('E23', 'duplicate effect')
            if code is not None and code >= 1 << self.p.result:
                t.fail('E10', 'publication code exceeds result type')
            self.effects[key] = code
        if self.slot and ('publish', self.slot) not in self.effects:
            self.p.name.fail('E21', 'slot requires publish(slot) on CODE contract')
        ext = 'signext ' if self.target == 'riscv64' and self.p.result == 32 else ''
        attr = ' "no-builtins"' if self.slot else ''
        self.lines.append(f'define {ext}i{self.p.result} @{self.p.name.s}({", ".join(signature)}){attr} {{')
        self.mark('entry')
        self.block(env, self.p.body, self.p.name)
        self.lines.append('}')
        return '\n'.join(self.lines)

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
            return Value(str(k), w, k, k)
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
            shifted = self.fresh(f'lshr {x.typed}, {start}')
            mask = (1 << length) - 1
            r = self.fresh(f'and i{x.w} {shifted}, {mask}')
            return Value(r, x.w, 0, min(mask, x.hi >> start))
        if op == 'pack':
            wire, values = args
            ref, lo, hi = None, 0, 0
            for field, rhs in values:
                v = self.value(env, rhs, wire.width)
                if v.hi > field.mask:
                    rhs.t.fail('E46', f'{wire.name.s}.{field.name.s} requires 0..{field.mask}, '
                               f'got {v.lo}..{v.hi}')
                start = field.start
                part = self.fresh(f'shl {v.typed}, {start}') if start else v.ref
                ref = part if ref is None else self.fresh(f'or i{wire.width} {ref}, {part}')
                # Disjoint fields and a proven fit make the OR a sum without carries.
                lo |= v.lo << start
                hi |= v.hi << start
            return Value(ref or '0', wire.width, lo, hi)
        if op == 'acquire':
            ty, ptr = self.resource(args[0], 'signal', 'acquire')
            return top(self.fresh(f'load atomic i{ty.width}, ptr {ptr} acquire, align {ty.width // 8}'), ty.width)
        if op == 'index':
            ty, ptr = self.resource(t, 'view', 'read')
            i = self.value(env, args[0])
            if i.w == 1 or i.hi >= ty.size:
                t.fail('E24', f'index not proven within 0..{ty.size-1}')
            ref = self.fresh(f'getelementptr i{ty.width}, ptr {ptr}, {i.typed}')
            return top(self.fresh(f'load i{ty.width}, ptr {ref}, align {ty.width // 8}'), ty.width)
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
            return top(self.fresh(f'icmp {CMP[op]} {a.typed}, {b.ref}'), 1)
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
                t.fail('E15', f'shift count not proven below {w}')
            if op == '>>':
                lo, hi = a.lo >> b.hi, a.hi >> b.lo
        elif op == '&':
            hi = min(a.hi, b.hi)
        if lo < 0 or hi > full:
            t.fail('E16', f'possible overflow in {op}; use a guard, checked operation or {op}%')
        op_ir = BIN[op.rstrip('%')]
        return Value(self.fresh(f'{op_ir} {a.typed}, {b.ref}'), w, lo, hi)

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
        it = f'i{x.w}'
        pair = f'{{ {it}, i1 }}'
        intrinsic = f'@llvm.u{st.t.s.split("_")[0]}.with.overflow.{it}'
        self.decls.add(f'declare {pair} {intrinsic}({it}, {it})')
        r = self.fresh(f'call {pair} {intrinsic}({x.typed}, {y.typed})')
        flag = self.fresh(f'extractvalue {pair} {r}, 1')
        bad, ok = self.branch(flag)
        self.mark(bad)
        self.block(env.fork(), failure, st.t)
        self.mark(ok)
        env.names[name.s] = top(self.fresh(f'extractvalue {pair} {r}, 0'), x.w)

    def finish(self, env, st):
        if st.op == 'return':
            if self.slot:
                st.t.fail('E30', 'live slot on return; publish or cancel it')
            result = self.value(env, st.args[0], self.p.result)
        else:
            slot, code = st.args
            ty, ptr = self.resource(slot, 'slot', 'publish')
            result = self.value(env, code, self.p.result)
            success = self.effects['publish', slot.s]
            if st.op == 'publish':
                if result.lo != success or result.hi != success:
                    st.t.fail('E31', 'publication result must equal the declared success code')
                missing = sorted(set(range(ty.size)) - env.pending.keys())
                if missing:
                    st.t.fail('E32', f'uninitialized fields {missing}')
                for i in range(ty.size):
                    cell = self.fresh(f'getelementptr i{ty.width}, ptr {ptr}, i32 {i}')
                    self.ins(f'store {env.pending[i].typed}, ptr {cell}, align {ty.width // 8}')
                self.ins(f'store atomic i32 {ptr}next, ptr {ptr}tail release, align 4')
            elif result.lo <= success <= result.hi:
                st.t.fail('E33', 'cancellation result may equal the publication code')
        self.ins(f'ret {result.typed}')

    def block(self, env, body, origin):
        done = False
        for st in body:
            if done:
                st.t.fail('E34', 'statement after terminal operation')
            op, args = st.op, st.args
            if op == 'let':
                name, rhs, annotation = args
                self.check_name(env, name)
                env.names[name.s] = self.value(env, rhs, annotation)
            elif op == 'checked':
                self.checked(env, st)
            elif op == 'stage':
                slot, i, rhs = args
                ty, _ = self.resource(slot, 'slot')
                if i >= ty.size:
                    st.t.fail('E24', 'field outside slot')
                if i in env.pending:
                    st.t.fail('E35', f'field {i} already staged')
                env.pending[i] = self.value(env, rhs, ty.width)
            elif op in ('guard', 'if'):
                cond = self.value(env, args[0], 1)
                yes, no = self.branch(cond.ref)
                other = env.fork()
                narrow(other, args[0], False)
                narrow(env, args[0], True)
                if op == 'guard':
                    self.mark(no)
                    self.block(other, args[1], st.t)
                    self.mark(yes)
                else:
                    self.mark(yes)
                    self.block(env, args[1], st.t)
                    self.mark(no)
                    self.block(other, args[2], st.t)
                    done = True
            else:
                self.finish(env, st)
                done = True
        if not done:
            origin.fail('E36', 'all paths must end in return, publish or cancel')


def compile_source(source: str, target: str = 'aarch64') -> Module:
    if target not in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
        raise ValueError(f'unknown target {target!r}')
    procs, decls, widths, body = {}, set(), {}, []
    parser = Parser(source)
    for p in parser.module():
        if p.name.s in procs:
            p.name.fail('E11', 'duplicate procedure')
        procs[p.name.s] = p
        body.append(Lower(p, widths, decls, target).function())
    return Module(procs, widths, '\n\n'.join(sorted(decls) + body) + '\n', parser.wires)
