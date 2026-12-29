"""Finite specialization of the source law. Never infer a postcondition from its implementation."""

from dataclasses import dataclass
from itertools import product
from math import prod
from operator import add, sub, mul

from .source import Law, MAX_WORK, Parser, limit


@dataclass(frozen=True)
class Term:
    op: str
    args: tuple['Term', ...]
    data: object
    low: int
    high: int

    def postfix(self):
        if self.op == 'load':
            return f'{self.data[0]}@{self.data[1]}'
        if self.op == 'word':
            return str(self.data)
        tag = f'{self.op}:{len(self.args)}' if self.op in ('min', 'max', 'sum') else self.op
        return ' '.join([*(v.postfix() for v in self.args), tag])

    def display(self):
        if self.op == 'load':
            return f'{self.data[0]}[{self.data[1]}]'
        if self.op == 'word':
            return str(self.data)
        items = [t.display() for t in self.args]
        if self.op in ('min', 'max', 'sum'):
            return f'{self.op}({", ".join(items)})'
        return f'({items[0]} {self.op} {items[1]})'

    def evaluate(self, arrays):
        if self.op == 'load':
            return arrays[self.data[0]][self.data[1]]
        if self.op == 'word':
            return self.data
        items = [v.evaluate(arrays) for v in self.args]
        if self.op in ('min', 'max', 'sum'):
            return {'min': min, 'max': max, 'sum': sum}[self.op](items)
        return {'+': add, '-': sub, '*': mul}[self.op](*items)


@dataclass(frozen=True)
class Cell:
    name: str
    index: int
    value: Term


@dataclass(frozen=True)
class Specification:
    law: Law
    cells: tuple[Cell, ...]
    work: int

    def canonical(self):
        """Stable, fully indexed interchange with the independent Rust expander."""
        law = self.law
        lines = [f'matrix {law.name} {law.status}']
        lines.extend(f'axis {name} {n}' for name, n in law.axes.items())
        lines.extend(f'view {v.name} {v.mode} {v.width} {" ".join(v.axes)}' for v in law.views.values())
        for guard in law.guards:
            tests = ' '.join(f'{name} {op} {n}' for name, op, n in guard.checks)
            lines.append(f'guard {guard.code} {tests}')
        for cell in self.cells:
            term = cell.value
            lines.append(f'cell {cell.name} {cell.index} {term.low} {term.high} {term.postfix()}')
        return '\n'.join([*lines, f'work {self.work}', ''])

    def conditions(self):
        """Human-readable clauses. The IR validator emits executable QF_BV for each one."""
        conditions = []
        prior = []
        for guard in self.law.guards:
            tests = ' && '.join(
                f'{"max" if op == "<=" else "min"}({name}) {op} {k}' for name, op, k in guard.checks
            )
            path = ' && '.join([*prior, f'!({tests})'])
            conditions.append(f'{path} => result == {guard.code}')
            prior.append(f'({tests})')
        success = ' && '.join(prior) or 'true'
        conditions.append(success + ' => result == 0')
        for c in self.cells:
            at = f'{c.name}[{c.index}]'
            conditions.append(f'result == 0 => writes({at}) == 1 && {at} == {c.value.display()}')
            conditions.append(f'result != 0 => writes({at}) == 0 && {at} == old({at})')
        return conditions

    def evaluate(self, arrays):
        outputs = {v.name: list(arrays[v.name]) for v in self.law.views.values() if v.mode == 'edit'}
        for guard in self.law.guards:
            for name, op, k in guard.checks:
                ok = max(arrays[name]) <= k if op == '<=' else min(arrays[name]) >= k
                if not ok:
                    return guard.code, outputs
        for c in self.cells:
            outputs[c.name][c.index] = c.value.evaluate(arrays)
        return 0, outputs


class Expand:
    def __init__(self, law):
        self.law = law
        self.work = 0

    def instantiate(self, expr, env, width):
        self.work += 1
        if self.work > MAX_WORK:
            expr.token.fail('M09', 'more than 4096 expanded formula nodes')
        op = expr.op
        if op == 'word':
            return Term(op, (), expr.data, expr.data, expr.data)
        if op == 'load':
            name, indices = expr.data
            view = self.law.views[name]
            offset = sum(env[idx] * prod(view.shape[i + 1 :]) for i, idx in enumerate(indices))
            if not 0 <= offset < view.size:
                expr.token.fail('M03', 'address outside declared shape')
            return Term(op, (), (name, offset), *self.law.bounds[name])
        if expr.data:
            name, axis = expr.data
            args = tuple(
                self.instantiate(expr.args[0], {**env, name: i}, width) for i in range(self.law.axes[axis])
            )
        else:
            args = tuple(self.instantiate(arg, env, width) for arg in expr.args)
        if op == '-':
            lo, hi = args[0].low - args[1].high, args[0].high - args[1].low
        else:
            fn = {'+': sum, '*': prod, 'sum': sum, 'min': min, 'max': max}[op]
            lo, hi = fn(v.low for v in args), fn(v.high for v in args)
        if lo < 0 or hi > limit(width):
            expr.token.fail('M07', f'{op} interval {lo}..{hi} is outside u{width}')
        return Term(op, args, None, lo, hi)

    def specification(self):
        cells = []
        for equation in self.law.equations:
            view = self.law.views[equation.dest]
            for i, values in enumerate(product(*(range(n) for n in view.shape))):
                env = dict(zip(equation.indices, values, strict=True))
                cells.append(Cell(view.name, i, self.instantiate(equation.expr, env, view.width)))
        return Specification(self.law, tuple(cells), self.work)


def specialize(source):
    return Expand(Parser(source).parse()).specification()
