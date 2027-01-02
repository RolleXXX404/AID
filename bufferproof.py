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


@dataclass(frozen=True, slots=True)
class Prefix:
    """Only [origin, origin + stride * completed) can have been written."""

    origin: str | int = 0
    stride: int = 1

    def span(self, index):
        start = word(self.origin) if type(self.origin) is int else f'((_ zero_extend 32) {self.origin})'
        return start, f'(bvmul ((_ zero_extend 32) {index}) {word(self.stride)})'


def fixed_bindings(proc):
    """Restrict the source profile to immutable let. The SSA check below
    must independently establish the address, even for a forged graph.
    """
    from syntax import Node

    names = set()
    pending = [proc.body]
    while pending:
        node = pending.pop()
        if isinstance(node, Node):
            if node.op == 'let':
                names.add(node.args[0])
            pending.extend(node.args)
        elif isinstance(node, (tuple, list)):
            pending.extend(node)
    return names


def walk_footprints(proc, graph, functions=None):
    """Prove the prefix frame from actual stores and exclusive arguments.

    An arbitrary previous iteration may have written anywhere in a root.
    Use a prefix only for a direct store at this counter, a checked addition
    of one fixed base to it, or the unique iterator slice at the header.
    Every write to a given buffer must agree. For standalone records take
    the union of direct stores and verified callee write sets. Any unknown
    effect loses the frame, even when it occurs on just one incoming path.
    """
    from flow import Walk, Repeat, Step, Slice, Compute, LoanRef, Store as Write, Ref

    if not any(isinstance(block.end, (Repeat, Step)) for block in graph.blocks):
        return {}
    roots = {name.s: name.s for name, _ in proc.params}
    records = {name.s for name, ty in proc.params if ty.record and not ty.block and not ty.buffer}
    for key, (parent, _) in proc.slices.items():
        roots[key] = roots[parent]
    params = {
        Ref(f'p{i}', 32)
        for i, (_, ty) in enumerate(proc.params)
        if ty.kind == 'int' and ty.width == 32 and ty.domain is None
    }
    fixed = fixed_bindings(proc)
    definitions = {}

    def frame(row, index, fixed_origins):
        if row == index:
            return Prefix()
        binding = definitions.get(row)
        if not binding or binding.op != 'bind' or binding.token not in fixed:
            return None
        expr = definitions.get(binding.args[0])
        if not expr or expr.op != '+' or index not in expr.args:
            return None
        base = expr.args[1] if expr.args[0] == index else expr.args[0]
        # A checked loop limit is an identity on the bound.
        while (definition := definitions.get(base)) and definition.op == 'limit':
            base = definition.args[0]
        if base.width == 32 and base.domain is None and (type(base.key) is int or base in fixed_origins):
            return Prefix(base.key)
        return None

    opened, result = {}, {}
    for block in graph.blocks:
        for inst in block.instructions:
            if isinstance(inst, Compute) and inst.op in ('bind', '+', 'limit'):
                definitions[inst.result] = inst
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
                # The verified header may capture a u32 computed before the
                # loop. Match its SSA identity, never an expression evaluated
                # in the body or a mutable value carried across the backedge.
                origins = params.union(ref for _, ref in inst.captures)
                opened[block.label] = binding, inst.result, origins, set()
            elif opened:
                if isinstance(inst, Slice):
                    for label, (candidate, index, origins, edits) in opened.items():
                        if candidate and candidate.name == inst.name and candidate is not inst:
                            opened[label] = None, index, origins, edits
                elif isinstance(inst, Write):
                    columns = frozenset((inst.index,)) if inst.resource in records else None
                    for _, _, _, edits in opened.values():
                        edits.add((inst.resource, inst.row, columns))
                elif isinstance(inst, Compute) and inst.op == 'call':
                    fn = functions.get(inst.resource) if functions else None
                    for j, arg in enumerate(inst.args):
                        if isinstance(arg, LoanRef) and arg.mutable:
                            columns = None
                            if fn and arg.resource in records:
                                columns = fn.write_fields.get(fn.params[j][0].s)
                            for _, _, _, edits in opened.values():
                                # A call can modify just the projected row.
                                # Slices stay relative to their own binding.
                                row = arg.row if arg.resource == roots[arg.resource] else None
                                edits.add((arg.resource, row, columns))
        if isinstance(block.end, (Repeat, Step)):
            candidate, index, origins, edits = opened.pop(block.end.header)
            affected = {}
            for name, row, columns in edits:
                root = roots[name]
                if root in records:
                    prior = affected.get(root, frozenset())
                    affected[root] = None if prior is None or columns is None else prior | columns
                    continue
                region = frame(row, index, origins) if name == root else None
                if affected.setdefault(root, region) != region:
                    affected[root] = None
            if candidate and (candidate.name, None, None) in edits:
                root = roots[candidate.name]
                if all(key == candidate.name or roots[key] != root for key, _, _ in edits):
                    affected[root] = Prefix(stride=proc.slices[candidate.name][1].size)
            result[block.end.header] = affected
    return result
