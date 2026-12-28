"""Typed, acyclic control flow between source checking and LLVM emission.

Scalar references are separate from resources. Parameter pN counts all source
parameters (including resources), and an integer key denotes a literal.
"""
from __future__ import annotations

from dataclasses import dataclass

from syntax import Token


@dataclass(frozen=True)
class Ref:
    key: str | int
    width: int


@dataclass(frozen=True)
class Compute:
    token: Token
    op: str
    result: Ref
    args: tuple[Ref, ...]
    resource: str | None = None
    # (offset, length) of the field for bits, or one per pack argument.
    spans: tuple[tuple[int, int], ...] = ()


@dataclass(frozen=True)
class Stage:
    token: Token
    slot: str
    index: int
    value: Ref


@dataclass(frozen=True)
class Phi:
    """Choose one staged scalar on entry. The slot itself is never an SSA value."""
    token: Token
    slot: str
    index: int
    result: Ref
    incoming: tuple[tuple[str, Ref], ...]


@dataclass(frozen=True)
class Jump:
    token: Token
    target: str


@dataclass(frozen=True)
class Branch:
    token: Token
    condition: Ref
    yes: str
    no: str


@dataclass(frozen=True)
class Checked:
    token: Token
    op: str
    left: Ref
    right: Ref
    result: Ref  # available exclusively on the success edge
    failure: str
    success: str


@dataclass(frozen=True)
class Finish:
    token: Token
    op: str
    result: Ref
    slot: str | None  # single-endpoint shorthand
    actions: tuple[tuple[str, str], ...] = ()

    def decisions(self):
        if self.op == 'finish':
            return self.actions
        return ((self.op, self.slot),) if self.slot else ()


@dataclass(frozen=True)
class Block:
    label: str
    instructions: tuple[Phi | Compute | Stage, ...]
    end: Branch | Checked | Jump | Finish


@dataclass(frozen=True)
class Graph:
    blocks: tuple[Block, ...]


def render(proc, graph: Graph) -> str:
    """Human-readable typed flow. Keep source parameter names and source locations."""
    def scalar(width):
        return 'bool' if width == 1 else f'u{width}'

    def value(ref):
        key = ref.key
        if type(key) is str:
            key = proc.params[int(key[1:])][0].s if key.startswith('p') else '%' + key
        return f'{key}:{scalar(ref.width)}'

    def param(name, ty):
        base = scalar(ty.width)
        if ty.kind != 'int':
            count = '' if ty.kind == 'signal' else f',{ty.size}'
            base = f'{ty.kind}<{base}{count}>'
        return f'{name.s}:{base}'

    def operation(inst):
        if isinstance(inst, Phi):
            inputs = ', '.join(f'{label}: {value(v)}' for label, v in inst.incoming)
            return f'{value(inst.result)} = phi {inst.slot}[{inst.index}] ({inputs})'
        if isinstance(inst, Jump):
            return f'jump {inst.target}'
        if isinstance(inst, Stage):
            return f'stage {inst.slot}[{inst.index}] = {value(inst.value)}'
        if isinstance(inst, Compute):
            args = [value(a) for a in inst.args]
            if inst.resource:
                args.insert(0, inst.resource)
            for i, (start, size) in enumerate(inst.spans):
                args[i] += f' [{start}..{start + size}]'
            return f'{value(inst.result)} = {inst.op}({", ".join(args)})'
        if isinstance(inst, Branch):
            return f'branch {value(inst.condition)} true={inst.yes} false={inst.no}'
        if isinstance(inst, Checked):
            return (f'{value(inst.result)} = {inst.op}_checked({value(inst.left)}, '
                    f'{value(inst.right)}) success={inst.success} overflow={inst.failure}')
        if isinstance(inst, Finish):
            if inst.op == 'finish':
                actions = ', '.join(f'{op} {name}' for op, name in inst.actions)
                return f'finish [{actions}] -> {value(inst.result)}'
            slot = f' {inst.slot} ->' if inst.slot else ''
            return f'{inst.op}{slot} {value(inst.result)}'
        raise TypeError('unknown instruction')

    params = ', '.join(param(t, ty) for t, ty in proc.params)
    effects = ', '.join(f'{op.s}({name.s})' + (f' on {code}' if code is not None else '')
                        for op, name, code in proc.effects)
    lines = [f'proc {proc.name.s}({params}) -> u{proc.result} uses [{effects}]']
    if proc.order:
        lines[0] += ' ordered [' + ', '.join(t.s for t in proc.order) + ']'
    for block in graph.blocks:
        lines.append(block.label + ':')
        for inst in (*block.instructions, block.end):
            lines.append(f'  {inst.token.line}:{inst.token.col}  {operation(inst)}')
    return '\n'.join(lines)
