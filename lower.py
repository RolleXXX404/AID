"""Translate verified Core flow graphs into deterministic textual LLVM IR."""
from __future__ import annotations

from abi import arguments, extension
from signedmath import signed
from floatmath import real
import floatlower as fp
import casts
from flow import Store,Change,LoanRef,Slice,Walk,Repeat,Step
from flow import Branch, Checked, Compute, Finish, Graph, Jump, Phi, ScalarPhi, Ref, Stage
from flowcheck import verify_graph, require
from syntax import Procedure, WRAPPING

CMP = {'==': 'eq', '!=': 'ne', '<': 'ult', '>': 'ugt', '<=': 'ule', '>=': 'uge'}
BIN = {'+': 'add', '-': 'sub', '*': 'mul', '&': 'and', '|': 'or', '^': 'xor',
       '<<': 'shl', '>>': 'lshr', '/': 'udiv', '%': 'urem'}


class Emitter:
    def __init__(self, proc, decls, target, *, simd=False, protected=False, report=None):
        self.proc, self.decls, self.target = proc, decls, target
        self.simd, self.protected = simd, protected
        self.resources = {}
        self.values = {}
        self.buffer_address = None
        self.walks = {}
        self.report = report
        self.lines = []
        self.tmp = 0

    def ins(self, line):
        self.lines.append('  ' + line)

    def fresh(self, rhs):
        self.tmp += 1
        name = f'%v{self.tmp}'
        self.ins(f'{name} = {rhs}')
        return name

    def ref(self, value: Ref):
        if type(value.key) is int and real(value.domain):
            return fp.literal(value.width, value.key)
        return str(value.key) if type(value.key) is int else self.values[value.key]

    def typed(self, value: Ref):
        return f'{fp.llvm_type(value)} {self.ref(value)}'

    def header(self, graph):
        params = [arg.llvm(self.target, exclusive_views=self.simd and not self.protected)
                  for arg in arguments(self.proc)]
        has_slot = False
        for i, (name, ty) in enumerate(self.proc.params):
            key = f'p{i}'
            if ty.kind == 'int':
                self.values[key] = '%' + key
            else:
                self.resources[name.s] = (ty, '%' + key)
                has_slot |= ty.kind == 'slot'
        extend = extension(self.proc.result, self.target)
        ext = f'{extend} ' if extend else ''
        attr = ' "no-builtins"' if has_slot else ''
        if self.protected:
            attr = ' noimplicitfloat' + attr
        # Bound code padding to the compact u32 capacity predicates on A64.
        if self.target == 'aarch64' and any(
                isinstance(i, Compute) and i.op == 'bounded_pow2' and i.args[0].width == 32
                for i in graph.blocks[0].instructions):
            attr = ' align 16' + attr
        if self.proc.fp:
            attr += fp.attributes(self.target, simd=self.simd and not self.protected)
        result = fp.name(self.proc.result) if real(self.proc.returns) else f'{ext}i{self.proc.result}'
        linkage = 'internal ' if self.proc.internal else ''
        self.lines.append(f'define {linkage}{result} @{self.proc.symbol}({", ".join(params)}){attr} {{')

    def project_workspace(self):
        if self.proc.internal:
            return
        for group in self.proc.workspaces:
            for i, member in enumerate(group.layout.fields[1:], group.first+1):
                self.ins(f'%p{i} = getelementptr i8, ptr %p{group.first}, i32 {member.offset}')

    def address(self, expr, offset=None):
        # A pointer is reusable for the identical SSA operands in this basic
        # block. The contents at that address are never cached.
        key = self.current, expr, offset
        if self.buffer_address and self.buffer_address[0] == key:
            return self.buffer_address[1]
        result = self.fresh(expr)
        if offset is not None:
            result = self.fresh(f'getelementptr i8, ptr {result}, i32 {offset}')
        self.buffer_address = key, result
        return result

    def compute(self, inst: Compute):
        op, args, w = inst.op, inst.args, inst.result.width
        if op == '!':
            return self.fresh(f'xor i1 {self.ref(args[0])}, true')
        if op in ('in', '!in'):
            arg, lo, hi = args
            if lo.key == hi.key:
                pred = 'eq' if op == 'in' else 'ne'
                return self.fresh(f'icmp {pred} {self.typed(arg)}, {lo.key}')
            # The modular displacement is unsigned, even on a signed
            # interval spanning zero. No nsw/nuw or host-width arithmetic.
            value = self.typed(arg)
            if lo.key:
                shifted = self.fresh(f'sub {value}, {lo.key}')
                value = f'i{arg.width} {shifted}'
            pred = 'ule' if op == 'in' else 'ugt'
            return self.fresh(f'icmp {pred} {value}, {hi.key - lo.key}')
        if op == 'either':
            return self.fresh(f'or i1 {self.ref(args[0])}, {self.ref(args[1])}')
        if op=='call':
            def value_type(arg,ret=False):
                if real(arg.domain):
                    return fp.name(arg.width)
                ext = extension(arg.width, self.target)
                ty = f'i{arg.width}'
                if not ext:
                    return ty
                return f'{ext} {ty}' if ret else f'{ty} {ext}'
            def argument(a):
                if not isinstance(a, LoanRef):
                    return f'{value_type(a)} {self.ref(a)}'
                ty, ptr = self.resources[a.resource]
                if a.row is not None:
                    ptr = self.fresh(f'getelementptr [{ty.record.size} x i8], ptr {ptr}, {self.typed(a.row)}')
                return f'ptr {ptr}'
            actual=', '.join(argument(a) for a in args)
            return self.fresh(f'call {value_type(inst.result,True)} @aid.fn.{inst.resource}({actual})')
        if op in ('bind', 'code', 'raw','limit','wrap','unbox'):
            return self.ref(args[0])
        if op in casts.TESTS:
            return casts.llvm_test(self, args[0], op[5:])
        if op == 'to_int':
            return casts.llvm_cast(self, args[0], inst.result)
        if op == 'to_float' or (args and real(args[0].domain)):
            return fp.emit(self, inst)
        if op == 'neg':
            return self.fresh(f'sub i{w} 0, {self.ref(args[0])}')
        if op in ('is','!is'):
            d=inst.tested
            v=self.typed(args[0])
            if d.value_class:
                if d.low:
                    base=self.fresh(f'sub {v}, {d.low}')
                    v=f'i{d.width} {base}'
                test=self.fresh(f'icmp ule {v}, {d.high-d.low}')
            else:
                test=None
                for code in sorted(k for _,k in d.variants):
                    hit=self.fresh(f'icmp eq {v}, {code}')
                    test=hit if test is None else self.fresh(f'or i1 {test}, {hit}')
            return test if op=='is' else self.fresh(f'xor i1 {test}, true')
        if op == 'bounded_pow2':
            # Unsigned wrap at zero is intentional. Both masks must vanish:
            # the input has one set bit and its predecessor fits below K.
            n, limit = args
            word = f'i{n.width}'
            pred = self.fresh(f'sub {self.typed(n)}, 1')
            extra = self.fresh(f'and {self.typed(n)}, {pred}')
            high = self.fresh(f'and {word} {pred}, {(1 << n.width) - limit.key}')
            bad = self.fresh(f'or {word} {extra}, {high}')
            return self.fresh(f'icmp eq {word} {bad}, 0')
        if op == 'bits':
            start, length = inst.spans[0]
            shifted = self.fresh(f'lshr {self.typed(args[0])}, {start}')
            return self.fresh(f'and i{w} {shifted}, {(1 << length) - 1}')
        if op == 'pack':
            result = None
            for value, (start, _) in zip(args, inst.spans, strict=True):
                part = self.fresh(f'shl {self.typed(value)}, {start}') if start else self.ref(value)
                result = part if result is None else self.fresh(f'or i{w} {result}, {part}')
            return result or '0'
        if op == 'acquire':
            _, ptr = self.resources[inst.resource]
            return self.fresh(f'load atomic i{w}, ptr {ptr} acquire, align {w // 8}')
        if op in ('index', 'member', 'row_field'):
            ty, ptr = self.resources[inst.resource]
            if op == 'row_field':
                record = ty.record
                offset = record.fields[args[1].key].offset
                expr = f'getelementptr [{record.size} x i8], ptr {ptr}, {self.typed(args[0])}'
                addr = self.address(expr,offset) if ty.buffer and ty.writable else self.fresh(f'{expr}, i32 {offset}')
            elif op == 'member':
                offset = ty.element(args[0].key).offset
                addr = self.fresh(f'getelementptr i8, ptr {ptr}, i32 {offset}')
            else:
                expr = f'getelementptr {fp.llvm_type(inst.result)}, ptr {ptr}, {self.typed(args[0])}'
                addr = self.address(expr) if ty.buffer and ty.writable else self.fresh(expr)
            access = 'volatile ' if ty.kind == 'receipt' else ''
            return self.fresh(f'load {access}{fp.llvm_type(inst.result)}, ptr {addr}, align {w // 8}')
        code = 'icmp ' + CMP[op] if op in CMP else BIN[WRAPPING.get(op, op)]
        if signed(args[0].domain):
            if op in CMP:
                code = 'icmp ' + CMP[op].replace('u', 's')
            elif op in ('/', '%', '>>'):
                code = {'/': 'sdiv', '%': 'srem', '>>': 'ashr'}[op]
        return self.fresh(f'{code} {self.typed(args[0])}, {self.ref(args[1])}')

    def branch(self, condition, yes, no):
        self.ins(f'br i1 {condition}, label %{yes}, label %{no}')

    def wasm_product(self, end, is_signed):
        """Recover the exact upper word without lowering i128 to __multi3."""
        shift = 'ashr' if is_signed else 'lshr'
        def part(op, a, b):
            return self.fresh(f'{op} i64 {a}, {b}')
        x, y = self.ref(end.left), self.ref(end.right)
        a, b = part('and', x, 4294967295), part(shift, x, 32)
        c, d = part('and', y, 4294967295), part(shift, y, 32)
        ac = part('mul', a, c)
        first = part('add', part('mul', b, c), part('lshr', ac, 32))
        second = part('add', part('mul', a, d), part('and', first, 4294967295))
        high = part('add', part('mul', b, d), part(shift, first, 32))
        high = part('add', high, part(shift, second, 32))
        upper = part('shl', second, 32)
        lower = part('and', ac, 4294967295)
        expected = part('ashr', upper, 63) if is_signed else '0'
        self.branch(self.fresh(f'icmp ne i64 {high}, {expected}'), end.failure, end.success)
        return end.result.key, f'or i64 {upper}, {lower}'

    def checked(self, end: Checked):
        it = f'i{end.result.width}'
        prefix = 's' if signed(end.result.domain) else 'u'
        if self.target == 'wasm32' and end.op == 'mul' and end.result.width == 64:
            return self.wasm_product(end, prefix == 's')
        if end.op in ('div', 'rem'):
            # Never evaluate an undefined division and mask its result later.
            bad = self.fresh(f'icmp eq {self.typed(end.right)}, 0')
            if prefix == 's':
                minimum = self.fresh(f'icmp eq {self.typed(end.left)}, {-(1 << (end.result.width - 1))}')
                negative = self.fresh(f'icmp eq {self.typed(end.right)}, -1')
                overflow = self.fresh(f'and i1 {minimum}, {negative}')
                bad = self.fresh(f'or i1 {bad}, {overflow}')
            self.branch(bad, end.failure, end.success)
            return end.result.key, f'{prefix}{end.op} {self.typed(end.left)}, {self.ref(end.right)}'
        pair = f'{{ {it}, i1 }}'
        op = {'offset':'add','distance':'sub'}.get(end.op,end.op)
        intrinsic = f'@llvm.{prefix}{op}.with.overflow.{it}'
        self.decls.add(f'declare {pair} {intrinsic}({it}, {it})')
        args = f'{self.typed(end.left)}, {self.typed(end.right)}'
        ref = self.fresh(f'call {pair} {intrinsic}({args})')
        flag = self.fresh(f'extractvalue {pair} {ref}, 1')
        self.branch(flag, end.failure, end.success)
        return end.result.key, f'extractvalue {pair} {ref}, 0'

    def finish(self, end: Finish, pending):
        for op, name in end.decisions():
            if op == 'publish':
                ty, ptr = self.resources[name]
                for i in range(ty.size):
                    member = ty.element(i)
                    base, offset = (8, member.offset) if ty.record else (ty.width, i)
                    cell = self.fresh(f'getelementptr i{base}, ptr {ptr}, i32 {offset}')
                    self.ins(f'store {self.typed(pending[name, i])}, ptr {cell}, align {member.width // 8}')
                if ty.record:
                    for offset in ty.record.padding:
                        cell = self.fresh(f'getelementptr i8, ptr {ptr}, i32 {offset}')
                        self.ins(f'store i32 0, ptr {cell}, align 4')
                self.ins(f'store atomic i32 {ptr}next, ptr {ptr}tail release, align 4')
            elif op == 'consume':
                _, ptr = self.resources[name]
                self.ins(f'store atomic i32 {ptr}next, ptr {ptr}head release, align 4')
        self.ins(f'ret {self.typed(end.result)}')

    def phi(self, inst: Phi):
        values = [(label, self.ref(value)) for label, value in inst.incoming]
        if all(value == values[0][1] for _, value in values):
            return values[0][1]  # distinct source bindings can lower to the same constant
        args = ', '.join(f'[ {value}, %{label} ]' for label, value in values)
        return self.fresh(f'phi {fp.llvm_type(inst.result)} {args}')

    def store_index(self, inst):
        ty, _ = self.resources[inst.resource]
        return inst.index // len(ty.record.fields) if ty.block else inst.index

    def open_walk(self, inst, pre):
        if self.report is not None:
            self.report.append(dict(symbol=self.proc.symbol, line=inst.token.line, column=inst.token.col,
                                    kind='induction' if inst.invariants else 'chunks',
                                    policy='keep', start=0, maximum=inst.maximum,
                                    strategy='kept', reason='induction', factor=1, tail=0, cleanup=False))
        header = self.current
        prefix = '%w' + header
        self.values[inst.result.key] = prefix + '.i'
        self.walks[header] = inst, pre, len(self.lines)
        self.lines += [''] * (1 + len(inst.carried))
        for i, (_, _, ref) in enumerate(inst.carried):
            self.values[ref.key] = f'{prefix}.m{i}'

    def close_walk(self, end, header, target):
        from loopir import BACKEDGE
        inst, pre, line = self.walks.pop(header)
        index = self.ref(inst.result)
        nxt = f'%w{header}.next'
        latch = self.current
        self.lines[line] = f'  {index} = phi i32 [ 0, %{pre} ], [ {nxt}, %{latch} ]'
        for i, ((_, old, ref), update) in enumerate(zip(inst.carried, end.updated, strict=True)):
            self.lines[line+i+1] = (f'  {self.ref(ref)} = phi {fp.llvm_type(ref)} '
                                    f'[ {self.ref(old)}, %{pre} ], [ {self.ref(update)}, %{latch} ]')
        self.ins(f'{nxt} = add nuw i32 {index}, 1')
        if isinstance(end,Step):
            self.ins(f'br label %{header}{BACKEDGE}')
            return
        again = self.fresh(f'icmp ult i32 {nxt}, {self.ref(inst.count)}')
        self.ins(f'br i1 {again}, label %{header}, label %{target}{BACKEDGE}')

    def instruction(self, inst, pending):
        if isinstance(inst, Walk):
            self.open_walk(inst, inst.predecessor)
            return
        if isinstance(inst,Change):
            return
        if isinstance(inst, Slice):
            root, ty = self.proc.slices[inst.name]
            _, ptr = self.resources[root]
            unit = f'[{ty.record.size} x i8]' if ty.block else fp.llvm_type(ty)
            addr = self.fresh(f'getelementptr {unit}, ptr {ptr}, {self.typed(inst.offset)}')
            self.resources[inst.name] = ty, addr
            return
        if isinstance(inst,Store):
            ty,ptr=self.resources[inst.resource]
            member=ty.element(inst.index)
            at = self.typed(inst.row) if inst.row is not None else None
            if ty.block:
                row = at or f'i32 {self.store_index(inst)}'
                expr = f'getelementptr [{ty.record.size} x i8], ptr {ptr}, {row}'
                cell = self.address(expr, member.offset) if at else self.fresh(f'{expr}, i32 {member.offset}')
            else:
                offset=at or f'i32 {member.offset if ty.record else self.store_index(inst)}'
                unit = 'i8' if ty.record else fp.llvm_type(inst.value)
                expr=f'getelementptr {unit}, ptr {ptr}, {offset}'
                cell=self.address(expr) if at else self.fresh(expr)
            self.ins(f'store {self.typed(inst.value)}, ptr {cell}, align {member.width//8}')
        elif isinstance(inst, ScalarPhi):
            self.values[inst.result.key]=self.phi(inst)
        elif isinstance(inst, Phi):
            self.values[inst.result.key] = self.phi(inst)
            pending[inst.slot, inst.index] = inst.result
        elif isinstance(inst, Stage):
            pending[inst.slot, inst.index] = inst.value
        else:
            self.values[inst.result.key] = self.compute(inst)

    def function(self, graph: Graph):
        self.header(graph)
        staged = {'entry': {}}
        extracts = {}
        for block in graph.blocks:
            self.current = block.label
            self.lines.append(block.label + ':')
            if self.proc.workspaces and block.label == 'entry':
                self.project_workspace()
            pending = staged.pop(block.label)
            if block.label in extracts:
                key, value = extracts.pop(block.label)
                self.values[key] = self.fresh(value)
            for inst in block.instructions:
                self.instruction(inst,pending)
            end = block.end
            if isinstance(end, Step):
                self.close_walk(end,end.header,None)
            elif isinstance(end, Repeat):
                staged[end.target] = pending
                self.close_walk(end, end.header, end.target)
            elif isinstance(end, Jump):
                # The verifier requires an explicit Phi for each differing field.
                # All other staged values are identical on every predecessor.
                staged.setdefault(end.target, pending)
                self.ins(f'br label %{end.target}')
            elif isinstance(end, Branch):
                self.branch(self.ref(end.condition), end.yes, end.no)
                staged[end.yes], staged[end.no] = pending, pending.copy()
            elif isinstance(end, Checked):
                extracts[end.success] = self.checked(end)
                staged[end.failure], staged[end.success] = pending.copy(), pending
            else:
                self.finish(end, pending)
        self.lines.append('}')
        return '\n'.join(self.lines)


def emit_ir(procs: dict[str, Procedure], graphs: dict[str, Graph], target: str, *,
            simd=False,loops='expand',layouts=None) -> str:
    ir, _ = emit_with_proofs(procs, graphs, target, simd=simd,loops=loops,layouts=layouts)
    return ir


def protected_closure(units, roots):
    # Each call refers only to an earlier declaration. Protect the entire
    # transitive call graph of endpoints, even if a helper has other callers.
    protected = set(roots)
    for name, graph in reversed(units):
        if name in protected:
            protected.update(inst.resource for block in graph.blocks for inst in block.instructions
                             if isinstance(inst, Compute) and inst.op == 'call')
    return protected


def emit_with_proofs(procs: dict[str, Procedure], graphs: dict[str, Graph], target: str, *,
                     simd=False, loops='expand', loop_report=None,layouts=None):
    """Recheck the complete module before constructing any LLVM functions."""
    if type(simd) is not bool:
        raise ValueError('simd must be boolean when lowering to raw IR')
    if loops!='expand' or type(loops) is not str:
        from loopir import policy
        policy(loops)
    require(type(procs) is dict and type(graphs) is dict and procs and procs.keys() == graphs.keys(),
            'expected a graph for each procedure and no other graphs')
    units = tuple((name, p, graphs[name]) for name, p in procs.items())
    checked = []
    functions = {}
    for name, p, graph in units:
        require(type(name) is str and type(p) is Procedure and name == getattr(p.name, 's', None),
                'inconsistent procedure identity')
        verified = verify_graph(p, graph, target, functions)
        checked.append(verified)
        if p.internal:
            functions[name] = verified
    decls = set()
    if type(loops) is not str:
        loops = loops.validate(procs.values())
    protected = set()
    if simd:
        roots = [u.procedure.name.s for u in checked if any(
            ty.kind in ('signal', 'slot', 'receipt') for _, ty in u.procedure.params)]
        protected = protected_closure([(u.procedure.name.s, u.graph) for u in checked], roots)
    body = []
    for unit in checked:
        p=unit.procedure
        if loops!='expand' and (p.loops or p.retries):
            from loopir import lower_loops
            text=lower_loops(unit,functions,decls,simd,p.name.s in protected,loops,loop_report,
                             layouts.get(p.name.s) if layouts else None)
        else:
            text=Emitter(p,decls,unit.target,simd=simd,protected=p.name.s in protected,
                         report=loop_report).function(unit.graph)
        body.append(text)
    proofs = tuple(unit.proof for unit in checked if unit.proof is not None)
    ir='\n\n'.join(sorted(decls) + body) + '\n'
    if loops!='expand' or '!llvm.loop !AID' in ir:
        from loopir import metadata
        ir=metadata(ir,simd)
    if target=='riscv64' and any(p.fp for p in procs.values()):
        ir=fp.rv_abi(ir)
    return ir, proofs
