"""Finite address observations, immutable snapshots and guarded stores for buffers.

The solver sees bit-vectors only. The number of initial words follows actual
source and contract accesses. No pass ranges over the declared capacity.
"""

from dataclasses import dataclass, field

MAX_RELATIONS = 262_144


def observes_contents(proc):
    """Unwritten is about the write flag, not about any particular cell."""
    from syntax import Node

    pending = [proc.requires, proc.ensures]
    while pending:
        item = pending.pop()
        if isinstance(item, Node):
            if item.op in ('index', 'member', 'row_field', 'old'):
                return True
            pending.extend(item.args)
        elif isinstance(item, (list, tuple)):
            pending.extend(item)
    return False


def word(value):
    return f'(_ bv{value} 64)'


@dataclass(frozen=True, slots=True)
class Address:
    base: str | None
    delta: int = 0

    def term(self):
        if self.base is None:
            return word(self.delta)
        return self.base if not self.delta else f'(bvadd {self.base} {word(self.delta)})'

    def equals(self, other):
        if self.base == other.base:
            return 'true' if self.delta == other.delta else 'false'
        return f'(= {self.term()} {other.term()})'


@dataclass(frozen=True, slots=True)
class Store:
    at: Address | None  # None introduces an unspecified version on the selected span.
    column: int
    value: str
    guard: str
    span: tuple[str, int | str] | None = None


@dataclass
class Memory:
    changes: dict = field(default_factory=dict)
    words: dict = field(default_factory=dict)
    offsets: dict = field(default_factory=dict)
    bindings: dict = field(default_factory=dict)
    work: int = 0
    serial: int = 0

    def charge(self, ctx, amount):
        self.work += amount
        if self.work > MAX_RELATIONS:
            ctx.proc.name.fail('E81', 'buffer proof exceeds 262144 memory relations')

    def version(self, root):
        return len(self.changes.get(root, ()))

    def locate(self, ctx, name, index, dynamic=None):
        root = ctx.backing(name)
        ty = ctx.params[root][1]
        stride = len(ty.record.fields) if ty.block else 1
        row, column = divmod(index, stride)
        start = None
        if name in ctx.regions:
            _, origin, fixed = ctx.regions[name]
            if fixed is not None:
                row += fixed
            else:
                start = origin
        if dynamic is not None:
            start = dynamic if start is None else f'(bvadd {start} {dynamic})'
        return root, Address(start, row), column

    def show(self, ctx, key, name, ty, at, column):
        # Keep the concrete offset in the model. Never invent a row for
        # an invalid or unevaluated symbolic index.
        address = 'addr_' + key
        ctx.define(address, 64, at.term())
        self.offsets[address] = (name, ty, column)

    def label(self, key, fallback, model):
        address = 'addr_' + key
        if address not in self.offsets:
            return fallback
        name, ty, column = self.offsets[address]
        row = model[address]
        if row >= ty.size:
            return None
        stride = len(ty.record.fields) if ty.block else 1
        return ty.label(name, row * stride + column)

    def fresh(self, ctx, root, column, at, generation):
        group = self.words.setdefault((root, column, generation), {})
        if at in group:
            return group[at]
        self.charge(ctx, len(group) + 1)
        self.serial += 1
        ty = ctx.params[root][1]
        key = ('cbuf' if generation else 'buf') + str(self.serial)
        symbol = ctx.input(key, ty.element(column), key)
        if not generation:
            self.show(ctx, key, root, ty, at, column)
        # One initial memory value per physical address, even when two
        # indices have different SSA names or reach it via different slices.
        for other, value in group.items():
            same = at.equals(other)
            if same != 'false':
                ctx.lines.append(f'(assert (=> {same} (= {symbol} {value})))')
        group[at] = symbol
        return symbol

    def read(self, ctx, root, at, column, version=None):
        history = self.changes.get(root, ())
        end = len(history) if version is None else version
        self.charge(ctx, end + 1)
        width = ctx.params[root][1].element(column).width
        current = self.fresh(ctx, root, column, at, 0)
        for i in range(end):
            change = history[i]
            if change.at is None:
                value = self.fresh(ctx, root, column, at, i + 1)
                test = change.guard
                if change.span:
                    start, length = change.span
                    size = word(length) if type(length) is int else length
                    end = f'(bvadd {start} {size})'
                    test = f'(and {test} (bvule {start} {at.term()}) (bvult {at.term()} {end}))'
            elif change.column == column:
                same = at.equals(change.at)
                if same == 'false':
                    continue
                test = change.guard if same == 'true' else f'(and {change.guard} {same})'
                value = change.value
            else:
                continue
            current = ctx.share(f'(ite {test} {value} {current})', width)
        return current

    def write(self, ctx, root, at, column, value, guard, span=None):
        self.charge(ctx, 1)
        self.changes.setdefault(root, []).append(Store(at, column, value, guard, span))


def walk_footprints(proc, graph):
    """Prove the prefix frame from actual stores and exclusive arguments.

    An arbitrary previous iteration may have written anywhere in a root.
    Narrow that to [0, k * width) only for the unique binding constructed
    at the header from precisely this counter. Check the SSA operands too.
    """
    from flow import Walk, Repeat, Step, Slice, Compute, LoanRef, Store as Write, Ref

    if not any(isinstance(block.end, (Repeat, Step)) for block in graph.blocks):
        return {}
    roots = {name.s: name.s for name, _ in proc.params}
    for key, (parent, _) in proc.slices.items():
        roots[key] = roots[parent]
    opened, result = {}, {}
    for block in graph.blocks:
        for inst in block.instructions:
            if isinstance(inst, Walk):
                binding = None
                if len(block.instructions) >= 3:
                    mul, part = block.instructions[1:3]
                    if isinstance(part, Slice) and isinstance(mul, Compute):
                        root, view = proc.slices[part.name]
                        if (
                            root == roots[root]
                            and view.writable
                            and mul.op == '*'
                            and mul.args == (inst.result, Ref(view.size, 32))
                            and part.offset == mul.result
                        ):
                            binding = part
                opened[block.label] = binding, inst.result, set()
            elif opened:
                if isinstance(inst, Slice):
                    for label, (candidate, index, edits) in opened.items():
                        if candidate and candidate.name == inst.name and candidate is not inst:
                            opened[label] = None, index, edits
                elif isinstance(inst, Write):
                    for _, _, edits in opened.values():
                        edits.add((inst.resource, inst.row))
                elif isinstance(inst, Compute) and inst.op == 'call':
                    for arg in inst.args:
                        if isinstance(arg, LoanRef) and arg.mutable:
                            for _, _, edits in opened.values():
                                edits.add((arg.resource, None))
        if isinstance(block.end, (Repeat, Step)):
            candidate, index, edits = opened.pop(block.end.header)
            affected = {}
            for name, row in edits:
                root = roots[name]
                if name == root and row == index:
                    affected.setdefault(root, 1)
                else:
                    affected[root] = None
            if candidate and (candidate.name, None) in edits:
                root = roots[candidate.name]
                if all(key == candidate.name or roots[key] != root for key, _ in edits):
                    affected[root] = proc.slices[candidate.name][1].size
            result[block.end.header] = affected
    return result
