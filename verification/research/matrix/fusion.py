"""Propose a capture-avoiding composition, then prove it against both original laws."""

from __future__ import annotations

from dataclasses import dataclass

from syntax import AidError

from .agreement import Rejected, agree
from .comparison import fingerprint, rust_comparison
from .law import Specification
from .proof import Obligations, Proof, joint
from .source import MAX_WORK, View


@dataclass(frozen=True)
class Pipeline:
    producer: str
    consumer: str
    first: Specification
    second: Specification
    intermediate: View
    source: str
    spec: Specification
    python: Proof
    rust: Proof

    def summary(self):
        temp = self.intermediate
        return dict(
            producer=self.first.law.name,
            consumer=self.second.law.name,
            producer_sha256=fingerprint(self.producer),
            consumer_sha256=fingerprint(self.consumer),
            private_view=temp.name,
            axes=temp.axes,
            words=temp.size,
            bytes=temp.size * temp.width // 8,
            expanded_nodes=[self.first.work, self.second.work, self.spec.work],
            python=self.python.summary(),
            rust=self.rust.summary(),
        )

    def evaluate(self, arrays):
        temp = self.intermediate
        status, written = self.first.evaluate({**arrays, temp.name: [0] * temp.size})
        if status:
            return status, {
                v.name: arrays[v.name] for v in self.second.law.views.values() if v.mode == 'edit'
            }
        return self.second.evaluate({**arrays, **written})


def interface(first, second):
    edits = [v for v in first.views.values() if v.mode == 'edit']
    if len(edits) != 1:
        raise Rejected('M16', 'the producer must have exactly one private output')
    temp = edits[0]
    if first.status != second.status:
        raise Rejected('M16', 'different status widths')
    if any(first.axes[k] != second.axes[k] for k in first.axes.keys() & second.axes.keys()):
        raise Rejected('M16', 'different extents for the same axis')
    if second.views.get(temp.name) != View(temp.name, 'loan', temp.width, temp.axes, temp.shape):
        raise Rejected('M16', 'the private output needs a matching loan in the consumer')
    views = {v.name: v for v in first.views.values() if v.mode == 'loan'}
    for key, v in second.views.items():
        if key == temp.name:
            continue
        if key in views and views[key] != v:
            raise Rejected('M16', 'a shared input requires identical read-only views')
        views[key] = v
    return temp, first.axes | second.axes, views


class Inline:
    """Only the proposal uses named indices. Both proofs use indexed cells."""

    def __init__(self, producer, temp, names):
        self.producer = producer
        self.temp = temp
        self.names = set(names)
        self.next = 0
        self.work = 0
        self.used = False

    def fresh(self):
        while True:
            self.next += 1
            name = f'ix{self.next}'
            if name not in self.names:
                return name

    def expression(self, node, env):
        self.work += 1
        if self.work > MAX_WORK:
            raise Rejected('M09', 'fusion proposal exceeds the matrix work budget')
        if node.op == 'word':
            return str(node.data)
        if node.op == 'load':
            key, indices = node.data
            coords = [env[i] for i in indices]
            if key == self.temp:
                self.used = True
                nested = dict(zip(self.producer.indices, coords, strict=True))
                return self.expression(self.producer.expr, nested)
            return f'{key}[{", ".join(coords)}]'
        if node.data:
            binder, axis = node.data
            name = self.fresh()
            rhs = self.expression(node.args[0], {**env, binder: name})
            return f'{node.op}({name}:{axis}, {rhs})'
        a, b = [self.expression(arg, env) for arg in node.args]
        if node.op in ('min', 'max'):
            return f'{node.op}({a}, {b})'
        return f'({a} {node.op} {b})'


def propose(a, b, temp, axes, views):
    name = f'{a.law.name}_then_{b.law.name}'
    dims = ', '.join(f'{k}={n}' for k, n in axes.items())
    params = ', '.join(f'{v.name}: {v.mode} view<u{v.width}, {", ".join(v.axes)}>' for v in views.values())
    effects = ', '.join(f'{"read" if v.mode == "loan" else "write"}({v.name})' for v in views.values())
    lines = [f'matrix {name}<{dims}>({params}) -> u{a.law.status} uses [{effects}] {{']
    for guard in (*a.law.guards, *b.law.guards):
        checks = []
        for key, op, value in guard.checks:
            if key == temp.name:
                redundant = all(
                    c.value.high <= value if op == '<=' else c.value.low >= value for c in a.cells
                )
                if not redundant:
                    raise Rejected('M16', 'the consumer may refuse based on an intermediate value')
                continue
            checks.append(f'{"max" if op == "<=" else "min"}({key}) {op} {value}')
        if checks:
            lines.append(f'    guard {" && ".join(checks)} else return {guard.code};')
    lines.append('    Math {')
    inline = Inline(a.law.equations[0], temp.name, set(views) | set(axes) | {name, temp.name})
    for eq in b.law.equations:
        env = {k: inline.fresh() for k in eq.indices}
        indices = ', '.join(
            f'{n}:{axis}' for n, axis in zip(env.values(), views[eq.dest].axes, strict=True)
        )
        lines.append(f'        {eq.dest}[{indices}] = {inline.expression(eq.expr, env)};')
    if not inline.used:
        raise Rejected('M16', 'the consumer does not use the intermediate in Math')
    return '\n'.join([*lines, '    }', '    return 0;', '}', ''])


def prove(a, b, fused):
    # The producer has a separate logical output. The consumer sees exactly
    # those cells, not the expression inserted by the proposed substitution.
    checks = Obligations(fused)
    ok, first = checks.status(a.law)
    for cell in a.cells:
        checks.inputs[cell.name, cell.index] = checks.value(cell.value, a.law.views[cell.name].width)
    next_ok, second = checks.status(b.law)
    checks.returns.extend([(f'(not {ok})', first), (ok, second)])
    for cell in b.cells:
        value = checks.value(cell.value, b.law.views[cell.name].width)
        checks.writes[cell.name, cell.index].append((joint(ok, next_ok), value))
    return checks.prove()


def fuse(producer, consumer):
    a = agree(producer)
    try:
        b = agree(consumer)
    except AidError as ex:
        raise Rejected(
            ex.code, ex.message, side='consumer', line=ex.token.line, column=ex.token.col
        ) from ex
    temp, axes, views = interface(a.law, b.law)
    text = propose(a, b, temp, axes, views)
    try:
        fused = agree(text)
    except AidError as ex:
        raise Rejected(
            ex.code, ex.message, side='generated', line=ex.token.line, column=ex.token.col
        ) from ex
    if (
        fused.law.axes != axes
        or fused.law.status != a.law.status
        or tuple(fused.law.views.values()) != tuple(views.values())
    ):
        raise Rejected('M16', 'the proposed fused interface changed')
    rust, model = rust_comparison(text, producer, consumer)
    try:
        python = prove(a, b, fused)
    except Rejected as ex:
        if ex.code == 'M12' and model is None:
            raise Rejected('M10', 'encoders disagree on the chain') from ex
        raise
    if rust is None:
        raise Rejected('M10', 'Rust rejected the fused mathematics')
    return Pipeline(producer, consumer, a, b, temp, text, fused, python, rust)
