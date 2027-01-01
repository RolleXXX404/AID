"""Static word selections for the opt-in two-execution observer."""

from __future__ import annotations

from dataclasses import dataclass
import operator
import re

from mutation_model import Inconclusive
from postcheck import word
from signedmath import signed

VIEW = re.compile(r'([A-Za-z_][A-Za-z0-9_]*)(?:\[([0-9]+(?:,[0-9]+)*)\])?')
BOUND = re.compile(r'([^<!= >]+)\s*(==|!=|<=|>=|<|>)\s*(true|false|-?(?:0[xX][0-9a-fA-F]+|[0-9]+))')
TESTS = {
    '==': ('=', operator.eq),
    '!=': ('distinct', operator.ne),
    '<': ('bvult', operator.lt),
    '<=': ('bvule', operator.le),
    '>': ('bvugt', operator.gt),
    '>=': ('bvuge', operator.ge),
}


def select(text, params):
    match = VIEW.fullmatch(text)
    if not match or match[1] not in params:
        raise ValueError(f'unknown parameter or invalid word selection {text!r}')
    key = match[1]
    _, ty = params[key]
    if ty.buffer:
        raise Inconclusive('buffer projection is unavailable in this observer')
    if match[2] is None:
        return key, tuple(range(ty.cells))
    if ty.kind != 'view' or ty.record:
        raise ValueError('only a fixed array view accepts word selections')
    indices = tuple(int(s) for s in match[2].split(','))
    if len(set(indices)) != len(indices) or max(indices) >= ty.size:
        raise ValueError(f'duplicate or out-of-range word in {text!r}')
    return key, indices


@dataclass(frozen=True)
class Bound:
    name: str
    parameter: int
    index: int | None
    width: int
    op: str
    value: int
    signed: bool = False

    def symbol(self, p):
        return f'p{self.parameter}' if self.index is None else p.memory(self.name, self.index)

    def predicate(self, symbol):
        op = TESTS[self.op][0]
        if self.signed:
            op = op.replace('bvu', 'bvs')
        return f'({op} {symbol} {word(self.value % (1 << self.width), self.width)})'

    def satisfied(self, args):
        v = args[self.parameter]
        actual = v if self.index is None else v[self.index]
        return TESTS[self.op][1](actual, self.value)


@dataclass(frozen=True)
class Policy:
    private: frozenset
    local: frozenset
    hidden: frozenset
    bounds: tuple[Bound, ...]

    def validate(self, proc, inputs):
        if len(inputs) != 2:
            raise Inconclusive('expected two inputs')
        changed = set()
        for (t, ty), left, right in zip(proc.params, *inputs, strict=True):
            if left == right:
                continue
            if ty.kind not in ('int', 'view'):
                raise Inconclusive('different public signal or endpoint')
            for i in range(ty.cells):
                if ty.kind == 'view' and ty.cell_value(left, i) == ty.cell_value(right, i):
                    continue
                if (t.s, i) not in self.private:
                    raise Inconclusive('different public input word')
                changed.add(t.s)
        if not changed:
            raise Inconclusive('the declared secrets do not differ')
        if any(not bound.satisfied(args) for bound in self.bounds for args in inputs):
            raise Inconclusive('replayed input violates an explicit assumption')
        return sorted(changed)


def policy(proc, secret, local=(), public=(), assume=()):
    params = {t.s: (i, ty) for i, (t, ty) in enumerate(proc.params)}
    private = set()
    for spec in secret:
        name, indices = select(spec, params)
        if params[name][1].kind not in ('int', 'view'):
            raise ValueError('--secret expects a scalar or a view')
        private.update((name, i) for i in indices)
    if not private:
        raise ValueError('select at least one secret input')
    hidden = set()
    omitted = set()
    seen = set()
    for visible, items in ((False, local), (True, public)):
        for spec in items:
            key, indices = select(spec, params)
            _, ty = params[key]
            if not ty.writable or key in seen:
                raise ValueError('select each writable view once, using --local or --public')
            seen.add(key)
            cells = set(range(ty.cells)) - set(indices) if visible else set(indices)
            if len(cells) == ty.cells:
                omitted.add(key)
            else:
                hidden.update((key, i) for i in cells)
    bounds = []
    for item in assume:
        m = BOUND.fullmatch(item.strip())
        if not m:
            raise ValueError('--assume needs an input selection, comparison and integer constant')
        key, indices = select(m[1], params)
        pos, ty = params[key]
        if ty.kind not in ('int', 'view') or ty.writable or ty.record or (ty.domain and not signed(ty.domain)):
            raise ValueError('--assume expects an integer scalar or read-only word view')
        if ty.width == 1:
            if m[2] not in ('==', '!=') or m[3] not in ('true', 'false'):
                raise ValueError('a bool assumption requires == or != and true or false')
            value = m[3] == 'true'
        else:
            value = int(m[3], 16 if m[3].lstrip('-').lower().startswith('0x') else 10)
        if not (ty.domain.accepts(value) if signed(ty.domain) else 0 <= value < 1 << ty.width):
            raise ValueError('assumption constant exceeds the input width')
        bounds.extend(
            Bound(key, pos, i if ty.kind == 'view' else None, ty.width, m[2], value, signed(ty.domain)) for i in indices
        )
        if len(bounds) > 4096:
            raise ValueError('too many expanded input assumptions')
    return Policy(frozenset(private), frozenset(omitted), frozenset(hidden), tuple(bounds))
