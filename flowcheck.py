"""Recompute the Core graph invariants without importing the checker or LLVM.

Every non-entry block has exactly one predecessor. A future graph transformation
that creates joins or cycles must supply a new rule before those become legal.
"""
from __future__ import annotations

from dataclasses import dataclass
import re

from flow import Branch, Checked, Compute, Finish, Graph, Ref, Stage
from syntax import Procedure

INTEGERS = (32, 64)
COMPARISONS = {'==', '!=', '<', '>', '<=', '>='}


class InvalidGraph(RuntimeError):
    """The compiler produced a graph that fails independent verification."""


def require(condition, message):
    if not condition:
        raise InvalidGraph(message)


def full(width):
    return 0, (1 << width) - 1


@dataclass
class Frame:
    scalars: dict[Ref, tuple[int, int]]
    fields: set[int]

    def fork(self):
        return Frame(self.scalars.copy(), self.fields.copy())

    def bounds(self, ref):
        require(isinstance(ref, Ref), 'scalar reference required')
        if type(ref.key) is int:
            require(ref.width in INTEGERS and 0 <= ref.key < 1 << ref.width, 'invalid constant')
            return ref.key, ref.key
        require(ref in self.scalars, f'undefined or incorrectly typed value {ref}')
        return self.scalars[ref]


def refine(frame, comparison, truth):
    """Apply a comparison to its edge using independent interval intersection."""
    if comparison is None or comparison.op not in COMPARISONS:
        return
    var, bound = comparison.args
    op = comparison.op
    if type(var.key) is int:
        var, bound = bound, var
        op = op.translate(str.maketrans('<>', '><'))
    if type(var.key) is int or type(bound.key) is not int:
        return
    if not truth:
        op = {'==': '!=', '!=': '==', '>': '<=', '<=': '>', '>=': '<', '<': '>='}[op]
    old = frame.bounds(var)
    k = bound.key
    candidates = {
        '==': (k, k),
        '!=': (old[0] + (old[0] == k), old[1] - (old[1] == k)),
        '<': (0, k - 1),
        '<=': (0, k),
        '>': (k + 1, old[1]),
        '>=': (k, old[1]),
    }
    low, high = candidates[op]
    clipped = max(low, old[0]), min(high, old[1])
    if clipped[0] <= clipped[1]:
        frame.scalars[var] = clipped


class Verifier:
    def __init__(self, proc: Procedure, target: str):
        require(target in ('aarch64', 'riscv64', 'x86_64', 'wasm32'), 'unknown target')
        self.proc = proc
        self.resources = {}
        self.slot = None
        self.effects = {}
        self.keys = set()
        self.producers = {}
        entry = Frame({}, set())
        self.incoming = {'entry': entry}
        self.labels = {'entry'}
        require(proc.result in INTEGERS, 'invalid procedure result')
        names = set()
        for i, (name, ty) in enumerate(proc.params):
            require(name.s not in names and ty.width in INTEGERS, 'invalid parameter')
            names.add(name.s)
            if ty.kind == 'int':
                key = f'p{i}'
                entry.scalars[Ref(key, ty.width)] = full(ty.width)
                self.keys.add(key)
            else:
                require(ty.kind in ('slot', 'view', 'signal') and 1 <= ty.size <= 64,
                        'invalid resource parameter')
                require(target != 'wasm32' or ty.kind == 'view', 'atomic resource on wasm32')
                self.resources[name.s] = ty
                if ty.kind == 'slot':
                    require(self.slot is None, 'more than one slot')
                    self.slot = name.s
        kinds = {'read': 'view', 'acquire': 'signal', 'publish': 'slot'}
        for effect, name, code in proc.effects:
            require(name.s in self.resources and kinds.get(effect.s) == self.resources[name.s].kind,
                    'effect does not match resource')
            require(name.s not in self.effects, 'duplicate effect')
            if effect.s == 'publish':
                require(type(code) is int and 0 <= code < 1 << proc.result, 'invalid publication code')
            else:
                require(code is None, 'unexpected status for read effect')
            self.effects[name.s] = code
        if self.slot is not None:
            require(self.slot in self.effects, 'slot without publication contract')

    def define(self, frame, ref, bounds):
        require(type(ref.key) is str and re.fullmatch('t[1-9][0-9]*', ref.key)
                and ref.key not in self.keys, 'duplicate or invalid scalar definition')
        require(ref.width in (1, 32, 64) and 0 <= bounds[0] <= bounds[1] < 1 << ref.width,
                f'result {bounds} outside {ref.width} bits')
        self.keys.add(ref.key)
        frame.scalars[ref] = bounds

    def edge(self, label, frame):
        require(type(label) is str and re.fullmatch('b[1-9][0-9]*', label)
                and label not in self.labels, 'invalid label, join or cycle')
        self.labels.add(label)
        self.incoming[label] = frame

    def operation(self, frame, inst: Compute):
        op, args, w = inst.op, inst.args, inst.result.width
        require(w in (1, 32, 64), 'invalid output type')
        bounds = [frame.bounds(a) for a in args]
        require(not inst.spans or op in ('bits', 'pack'), 'unexpected field information')
        if op in ('acquire', 'index'):
            name = inst.resource
            require(name in self.effects, 'access without declared effect')
            ty = self.resources[name]
            require(ty.width == w, 'resource width mismatch')
            if op == 'acquire':
                require(ty.kind == 'signal' and not args, 'invalid atomic read')
            else:
                require(ty.kind == 'view' and len(args) == 1 and args[0].width in INTEGERS
                        and bounds[0][1] < ty.size, 'unproven index')
            return full(w)
        require(inst.resource is None, 'unexpected resource')
        if op == 'bind':
            require(len(args) == 1 and w == args[0].width, 'invalid scalar binding')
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
            return a + c, b + d
        if op == '-':
            return a - d, b - c
        if op == '*':
            return a * c, b * d
        if op == '&':
            return 0, min(b, d)
        if op in ('<<', '>>'):
            require(d < w, 'unproven shift')
            return (a // (1 << d), b // (1 << c)) if op == '>>' else full(w)
        require(op in ('+%', '-%', '*%', '|', '^'), f'unrecognized operation {op}')
        return full(w)

    def verify_end(self, frame, end):
        if isinstance(end, Branch):
            frame.bounds(end.condition)
            require(end.condition.width == 1, 'branch requires bool')
            producer = self.producers.get(end.condition)
            for label, truth in ((end.yes, True), (end.no, False)):
                path = frame.fork()
                refine(path, producer, truth)
                self.edge(label, path)
        elif isinstance(end, Checked):
            frame.bounds(end.left)
            frame.bounds(end.right)
            w = end.result.width
            require(end.op in ('add', 'sub', 'mul') and w in INTEGERS
                    and end.left.width == end.right.width == w, 'invalid checked arithmetic')
            self.edge(end.failure, frame.fork())
            self.define(frame, end.result, full(w))
            self.edge(end.success, frame)
        else:
            require(isinstance(end, Finish), 'missing terminator')
            bounds = frame.bounds(end.result)
            require(end.result.width == self.proc.result, 'result width mismatch')
            require(end.slot == self.slot, 'wrong or missing slot on exit')
            if self.slot is None:
                require(end.op == 'return', 'resource exit without slot')
            else:
                code = self.effects[self.slot]
                if end.op == 'publish':
                    require(frame.fields == set(range(self.resources[self.slot].size)),
                            'incomplete publication')
                    require(bounds == (code, code), 'incorrect publication code')
                else:
                    require(end.op == 'cancel', 'live slot on exit')
                    require(not bounds[0] <= code <= bounds[1], 'ambiguous cancellation')

    def verify(self, graph: Graph):
        for block in graph.blocks:
            require(block.label in self.incoming, 'duplicate, unreachable or out-of-order block')
            frame = self.incoming.pop(block.label)
            for inst in block.instructions:
                if isinstance(inst, Compute):
                    self.define(frame, inst.result, self.operation(frame, inst))
                    self.producers[inst.result] = inst
                elif isinstance(inst, Stage):
                    require(self.slot is not None and inst.slot == self.slot, 'wrong staged slot')
                    ty = self.resources[self.slot]
                    frame.bounds(inst.value)
                    require(type(inst.index) is int and 0 <= inst.index < ty.size
                            and inst.value.width == ty.width, 'invalid staged field')
                    require(inst.index not in frame.fields, 'duplicate staged field')
                    frame.fields.add(inst.index)
                else:
                    raise InvalidGraph('unexpected instruction')
            self.verify_end(frame, block.end)
        require(not self.incoming, 'missing successor block')


def verify_graph(proc: Procedure, graph: Graph, target: str):
    try:
        Verifier(proc, target).verify(graph)
    except InvalidGraph as exc:
        raise InvalidGraph(f'{proc.name.s}: {exc}') from exc
