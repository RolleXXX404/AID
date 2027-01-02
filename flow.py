"""Typed, acyclic control flow between source checking and LLVM emission.

Scalar references are separate from resources. Parameter pN counts all source
parameters (including resources), and an integer key denotes a literal.
"""
from __future__ import annotations

from dataclasses import dataclass

from syntax import Domain, Node, Token


@dataclass(frozen=True, slots=True)
class Ref:
    key: str | int
    width: int
    domain: Domain | None = None

    def __hash__(self):
        # An SSA key has a unique definition. Equality still compares width
        # and domain, including the raw word and its proven nominal view.
        return hash(self.key)


@dataclass(frozen=True, slots=True)
class LoanRef:
    token:Token
    resource:str
    mutable: bool = False
    row: Ref | None = None


class SumLimits:
    """Upper bounds on sums of immutable SSA words. Rows are copy-on-write.

    A checked comparison establishes x+y <= M. A new copy of x inherits
    the row, while an iteration i<x inherits i+y <= M-1. No relation is
    transferred from an old memory cell to a later load of that cell.
    """
    __slots__ = ('rows',)

    def __init__(self):
        self.rows: dict[Ref, dict[Ref, int]] = {}

    def fork(self):
        other = SumLimits()
        other.rows = self.rows.copy()
        return other

    def learn(self, x, y, upper):
        if upper < 0:
            return
        for a, b in ((x, y), (y, x)):
            row = self.rows.get(a, {})
            if upper < row.get(b, upper + 1):
                self.rows[a] = row | {b: upper}

    def copy(self, new, old, *, below=False):
        # The target is a fresh SSA definition. Nonpositive limits have
        # no valid index; do not manufacture a wrapped upper bound.
        if self.rows and (row := self.rows.get(old)):
            self.rows[new] = {k: v - 1 for k, v in row.items() if v > 0} if below else row

    def add(self, x, y, low, high):
        if not self.rows:
            return low, high
        for a, b in ((x, y), (y, x)):
            if (row := self.rows.get(a)) and low <= row.get(b, high) < high:
                high = row[b]
        return low, high

    @classmethod
    def join(cls, inputs):
        result = cls()
        if not inputs or not all(f.rows for f in inputs):
            return result
        for x in set.intersection(*(set(f.rows) for f in inputs)):
            rows = [f.rows[x] for f in inputs]
            row = {y: max(r[y] for r in rows) for y in set.intersection(*(set(r) for r in rows))}
            if row:
                result.rows[x] = row
        return result


@dataclass(frozen=True, slots=True)
class Compute:
    token: Token
    op: str
    result: Ref
    args: tuple[Ref | LoanRef, ...]
    resource: str | None = None
    # (offset, length) of the field for bits, or one per pack argument.
    spans: tuple[tuple[int, int], ...] = ()
    tested: Domain | None = None


@dataclass(frozen=True, slots=True)
class Stage:
    token: Token
    slot: str
    index: int
    value: Ref
    via: str | None = None


@dataclass(frozen=True, slots=True)
class Store:
    token:Token
    resource:str
    index:int
    value:Ref
    via:str
    # For a computed buffer row the static index selects a column only.
    row: Ref | None = None


@dataclass(frozen=True, slots=True)
class Change:
    token:Token
    op:str
    source:str
    name:str|None
    resource:str


@dataclass(frozen=True, slots=True)
class Slice:
    token: Token
    source: str
    name: str
    offset: Ref


@dataclass(frozen=True, slots=True)
class ScalarPhi:
    token: Token
    name: str
    result: Ref
    incoming: tuple[tuple[str,Ref],...]


@dataclass(frozen=True, slots=True)
class Phi:
    """Choose one staged scalar on entry. The slot itself is never an SSA value."""
    token: Token
    slot: str
    index: int
    result: Ref
    incoming: tuple[tuple[str, Ref], ...]


@dataclass(frozen=True, slots=True)
class Jump:
    token: Token
    target: str


@dataclass(frozen=True, slots=True)
class Walk:
    """Entry of a counted region. The verifier visits its body once."""
    token: Token
    index: Token
    result: Ref
    count: Ref
    maximum: int
    predecessor: str
    carried: tuple[tuple[str, Ref, Ref], ...]
    invariants: tuple[Node, ...] = ()
    captures: tuple[tuple[str, Ref], ...] = ()


@dataclass(frozen=True, slots=True)
class Repeat(Jump):
    """The unique latch of a Walk. Only the exit is a forward CFG edge."""
    header: str
    updated: tuple[Ref, ...]


@dataclass(frozen=True, slots=True)
class Step:
    """Backedge of a pre-tested loop, after proving preservation."""
    token: Token
    header: str
    updated: tuple[Ref, ...]


@dataclass(frozen=True, slots=True)
class Branch:
    token: Token
    condition: Ref
    yes: str
    no: str
    # Optional proof consumers (predicate definition, scalar definition).
    # They request liveness and projection, never assert a truth value or bound.
    proof_uses: tuple[tuple[Ref, Ref], ...] = ()
    # Ordered requests on the false and true edges: (index in proof_uses,
    # polarity of the predicate). The verifier must derive each polarity.
    proof_edges: tuple[tuple[tuple[int, bool], ...], ...] = ()


@dataclass(frozen=True, slots=True)
class Checked:
    token: Token
    op: str
    left: Ref
    right: Ref
    result: Ref  # available exclusively on the success edge
    failure: str
    success: str


@dataclass(frozen=True, slots=True)
class Finish:
    token: Token
    op: str
    result: Ref
    slot: str | None  # single-endpoint shorthand
    actions: tuple[tuple[str, str], ...] = ()
    via: tuple[str,...] = ()

    def decisions(self):
        if self.op == 'finish':
            return self.actions
        return ((self.op, self.slot),) if self.slot else ()


@dataclass(frozen=True, slots=True)
class Block:
    label: str
    instructions: tuple[Phi | ScalarPhi | Compute | Stage | Store | Change | Slice | Walk, ...]
    end: Branch | Checked | Jump | Step | Finish


@dataclass(frozen=True, slots=True)
class Graph:
    blocks: tuple[Block, ...]


def render(proc, graph: Graph) -> str:
    """Human-readable typed flow. Keep source parameter names and source locations."""
    def scalar(width):
        return 'bool' if width == 1 else f'u{width}'

    def value(ref):
        if isinstance(ref,LoanRef):
            row = f'[{value(ref.row)}]' if ref.row is not None else ''
            return ('&mut ' if ref.mutable else '&') + ref.token.s + row
        key = ref.key
        if type(key) is str:
            key = proc.params[int(key[1:])][0].s if key.startswith('p') else '%' + key
        if ref.domain and type(key) is int:
            return ref.domain.label(key) or f'{key}:{ref.domain.name.s}'
        if ref.width == 1 and type(key) is int:
            return 'true' if key else 'false'
        ty = ref.domain.name.s if ref.domain else scalar(ref.width)
        return f'{key}:{ty}'

    def param(name, ty):
        return f'{name.s}:{ty.text()}'

    resources = {name.s: ty for name, ty in proc.params}
    resources.update((name, ty) for name, (_, ty) in proc.slices.items())

    def field(name, index):
        ty = resources[name]
        return ty.label(name, index)

    def operation(inst):
        if isinstance(inst, Walk):
            carry = ''.join(f', {name} {value(old)} -> {value(out)}' for name, old, out in inst.carried)
            clauses = ''
            if inst.invariants:
                from postcheck import render_clause
                clauses = ' invariant [' + ', '.join(render_clause(c,proc) for c in inst.invariants) + ']'
            return f'{value(inst.result)} = walk {inst.index.s} until {value(inst.count)} limit {inst.maximum}{carry}{clauses}'
        if isinstance(inst, Step):
            return f'step {inst.header} ({", ".join(map(value,inst.updated))})'
        if isinstance(inst, Repeat):
            updates = ', '.join(map(value, inst.updated))
            return f'repeat {inst.header} ({updates}) exit={inst.target}'
        if isinstance(inst, Slice):
            parent, ty = proc.slices[inst.name]
            return f'{inst.name} = {inst.token.s}({parent}, {value(inst.offset)}, {ty.size})'
        if isinstance(inst,Change):
            dest=f' as {inst.name}' if inst.name else ''
            return f'{inst.op} {inst.source}{dest} (root {inst.resource})'
        if isinstance(inst,Store):
            if inst.row is not None:
                ty = resources[inst.resource]
                member = '.' + ty.field(inst.index) if ty.block else ''
                return f'store {inst.resource}[{value(inst.row)}]{member} = {value(inst.value)}'
            return f'store {field(inst.resource,inst.index)} = {value(inst.value)}'
        if isinstance(inst,ScalarPhi):
            inputs=', '.join(f'{label}: {value(v)}' for label,v in inst.incoming)
            return f'{value(inst.result)} = phi {inst.name} ({inputs})'
        if isinstance(inst, Phi):
            inputs = ', '.join(f'{label}: {value(v)}' for label, v in inst.incoming)
            return f'{value(inst.result)} = phi {field(inst.slot, inst.index)} ({inputs})'
        if isinstance(inst, Jump):
            return f'jump {inst.target}'
        if isinstance(inst, Stage):
            return f'stage {field(inst.slot, inst.index)} = {value(inst.value)}'
        if isinstance(inst, Compute):
            if inst.op in ('in', '!in'):
                arg, lo, hi = inst.args
                return f'{value(inst.result)} = {value(arg)} {inst.op} {lo.key}..={hi.key}'
            if inst.op in ('is','!is'):
                return f'{value(inst.result)} = {value(inst.args[0])} {inst.op} {inst.tested.name.s}'
            if inst.op=='call':
                params=', '.join(value(v) for v in inst.args)
                return f'{value(inst.result)} = call {inst.resource}({params})'
            if inst.op == 'member':
                return f'{value(inst.result)} = read {field(inst.resource, inst.args[0].key)}'
            if inst.op == 'row_field':
                index, column = inst.args
                record = resources[inst.resource].record
                member = record.fields[column.key].name.s
                return f'{value(inst.result)} = read {inst.resource}[{value(index)}].{member}'
            args = [value(a) for a in inst.args]
            if inst.resource:
                args.insert(0, inst.resource)
            for i, (start, size) in enumerate(inst.spans):
                args[i] += f' [{start}..{start + size}]'
            return f'{value(inst.result)} = {inst.op}({", ".join(args)})'
        if isinstance(inst, Branch):
            return f'branch {value(inst.condition)} true={inst.yes} false={inst.no}'
        if isinstance(inst, Checked):
            failure = 'failure' if inst.op in ('div', 'rem') else 'overflow'
            return (f'{value(inst.result)} = {inst.op}_checked({value(inst.left)}, '
                    f'{value(inst.right)}) success={inst.success} {failure}={inst.failure}')
        if isinstance(inst, Finish):
            if inst.op == 'finish':
                actions = ', '.join(f'{op} {name}' for op, name in inst.actions)
                return f'finish [{actions}] -> {value(inst.result)}'
            slot = f' {inst.slot} ->' if inst.slot else ''
            return f'{inst.op}{slot} {value(inst.result)}'
        raise TypeError('unknown instruction')

    params = ', '.join(param(t, ty) for t, ty in proc.params)
    def effect(op, name, code):
        subject = name.s
        if op.s == 'write' and name.s in proc.write_fields:
            subject = ', '.join(f'{name.s}.{key}' for key in proc.field_names(name.s))
        text = f'{op.s}({subject})'
        if code is None:
            return text
        label = proc.returns.label(code) if proc.returns else code
        if proc.result == 1:
            label = 'true' if code else 'false'
        return f'{text} on {label}'

    effects = ', '.join(effect(*row) for row in proc.effects)
    result = proc.returns.name.s if proc.returns else scalar(proc.result)
    kind='internal proc' if proc.effectful else 'fn' if proc.internal else 'proc'
    if proc.fp:
        effects = 'fp' + (', ' + effects if effects else '')
    if proc.compute:
        effects = 'compute' + (', ' + effects if effects else '')
    lines = [f'{kind} {proc.name.s}({params}) -> {result} uses [{effects}]']
    if proc.order:
        lines[0] += ' ordered [' + ', '.join(t.s for t in proc.order) + ']'
    if proc.requires:
        from postcheck import render_clause
        lines.extend('  requires ' + render_clause(x, proc) for x in proc.requires)
    if proc.ensures:
        from postcheck import render_clause

        lines.extend('  ensures ' + render_clause(x, proc) for x in proc.ensures)
    for label, t in proc.loop_labels.items():
        lines.append(f'  loop label {label} at {t.line}:{t.col} ({t.s})')
    counted = {(i.token.line,i.index.s) for b in graph.blocks for i in b.instructions if isinstance(i,Walk)}
    for line, index, start, stop, dynamic in proc.loops:
        form='dynamic limit' if dynamic else 'static end'
        method = 'one inductive step' if (line,index) in counted else f'unrolled {stop-start}'
        lines.append(f'  loop {line}: {index} from {start}, {form} {stop}, {method}')
    for line,limit in proc.retries:
        lines.append(f'  do {line}: when true retries, exhausted after {limit} attempts')
    for block in graph.blocks:
        lines.append(block.label + ':')
        for inst in (*block.instructions, block.end):
            lines.append(f'  {inst.token.line}:{inst.token.col}  {operation(inst)}')
    return '\n'.join(lines)
