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
    span: tuple[str, int] | None = None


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
                    end = f'(bvadd {start} {word(length)})'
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
