"""Translate verified Core flow graphs into deterministic textual LLVM IR."""
from __future__ import annotations

from flow import Branch, Checked, Compute, Finish, Graph, Ref, Stage
from flowcheck import verify_graph
from syntax import Procedure

CMP = {'==': 'eq', '!=': 'ne', '<': 'ult', '>': 'ugt', '<=': 'ule', '>=': 'uge'}
BIN = {'+': 'add', '-': 'sub', '*': 'mul', '&': 'and', '|': 'or', '^': 'xor',
       '<<': 'shl', '>>': 'lshr'}


class Emitter:
    def __init__(self, proc, decls, target):
        self.proc, self.decls, self.target = proc, decls, target
        self.resources = {}
        self.values = {}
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
        return str(value.key) if type(value.key) is int else self.values[value.key]

    def typed(self, value: Ref):
        return f'i{value.width} {self.ref(value)}'

    def header(self):
        params = []
        has_slot = False
        for i, (name, ty) in enumerate(self.proc.params):
            key = f'p{i}'
            ptr = '%' + key
            if ty.kind == 'int':
                self.values[key] = ptr
                ext = ' signext' if self.target == 'riscv64' and ty.width == 32 else ''
                params.append(f'i{ty.width}{ext} {ptr}')
            else:
                self.resources[name.s] = (ty, ptr)
                params.append(f'ptr {ptr}')
                if ty.kind == 'slot':
                    has_slot = True
                    extra = ' signext' if self.target == 'riscv64' else ''
                    params.extend([f'ptr {ptr}tail', f'i32{extra} {ptr}next'])
        ext = 'signext ' if self.target == 'riscv64' and self.proc.result == 32 else ''
        attr = ' "no-builtins"' if has_slot else ''
        result = f'{ext}i{self.proc.result}'
        self.lines.append(f'define {result} @{self.proc.name.s}({", ".join(params)}){attr} {{')

    def compute(self, inst: Compute):
        op, args, w = inst.op, inst.args, inst.result.width
        if op == 'bind':
            return self.ref(args[0])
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
        if op == 'index':
            _, ptr = self.resources[inst.resource]
            addr = self.fresh(f'getelementptr i{w}, ptr {ptr}, {self.typed(args[0])}')
            return self.fresh(f'load i{w}, ptr {addr}, align {w // 8}')
        code = 'icmp ' + CMP[op] if op in CMP else BIN[op.rstrip('%')]
        return self.fresh(f'{code} {self.typed(args[0])}, {self.ref(args[1])}')

    def branch(self, condition, yes, no):
        self.ins(f'br i1 {condition}, label %{yes}, label %{no}')

    def checked(self, end: Checked):
        it = f'i{end.result.width}'
        pair = f'{{ {it}, i1 }}'
        intrinsic = f'@llvm.u{end.op}.with.overflow.{it}'
        self.decls.add(f'declare {pair} {intrinsic}({it}, {it})')
        args = f'{self.typed(end.left)}, {self.typed(end.right)}'
        ref = self.fresh(f'call {pair} {intrinsic}({args})')
        flag = self.fresh(f'extractvalue {pair} {ref}, 1')
        self.branch(flag, end.failure, end.success)
        return end.result.key, f'extractvalue {pair} {ref}, 0'

    def finish(self, end: Finish, pending):
        if end.op == 'publish':
            ty, ptr = self.resources[end.slot]
            for i in range(ty.size):
                cell = self.fresh(f'getelementptr i{ty.width}, ptr {ptr}, i32 {i}')
                self.ins(f'store {self.typed(pending[i])}, ptr {cell}, align {ty.width // 8}')
            self.ins(f'store atomic i32 {ptr}next, ptr {ptr}tail release, align 4')
        self.ins(f'ret {self.typed(end.result)}')

    def function(self, graph: Graph):
        self.header()
        staged = {'entry': {}}
        extracts = {}
        for block in graph.blocks:
            self.lines.append(block.label + ':')
            pending = staged.pop(block.label)
            if block.label in extracts:
                key, value = extracts.pop(block.label)
                self.values[key] = self.fresh(value)
            for inst in block.instructions:
                if isinstance(inst, Stage):
                    pending[inst.index] = inst.value
                else:
                    self.values[inst.result.key] = self.compute(inst)
            end = block.end
            if isinstance(end, Branch):
                self.branch(self.ref(end.condition), end.yes, end.no)
                staged[end.yes], staged[end.no] = pending, pending.copy()
            elif isinstance(end, Checked):
                extracts[end.success] = self.checked(end)
                staged[end.failure], staged[end.success] = pending.copy(), pending
            else:
                self.finish(end, pending)
        self.lines.append('}')
        return '\n'.join(self.lines)


def emit_ir(procs: dict[str, Procedure], graphs: dict[str, Graph], target: str) -> str:
    decls = set()
    body = []
    for name, p in procs.items():
        graph = graphs[name]
        verify_graph(p, graph, target)
        body.append(Emitter(p, decls, target).function(graph))
    return '\n\n'.join(sorted(decls) + body) + '\n'
