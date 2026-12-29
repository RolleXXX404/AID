"""Generate ordinary checked AID from typed equations, not from the flattened oracle."""

from itertools import product


def pairs(values, merge):
    # Preserve the order of the leaves, changing only the parenthesization.
    while len(values) > 1:
        layer = [merge(values[i], values[i + 1]) for i in range(0, len(values) - 1, 2)]
        if len(values) % 2:
            layer.append(values[-1])
        values = layer
    return values[0]


def conjunction(checks):
    return pairs(checks, lambda a, b: f'({a} && {b})')


def clamp_input(eq, view):
    """First, independent bound of a two-sided constant clamp on a word."""
    root = eq.expr
    if view.width != 32 or view.size < 4 or root.op not in ('min', 'max') or root.data is not None:
        return None
    first, second = root.args
    if first.op == 'word':
        first, second = second, first
    if (
        second.op == 'word'
        and first.op in ('min', 'max')
        and first.op != root.op
        and first.data is None
        and {arg.op for arg in first.args} == {'word', 'load'}
    ):
        return first
    return None


class Emitter:
    def __init__(self, law, tiled, first_group, group_clamps=False):
        self.law = law
        self.tiled = tiled
        self.first_group = first_group
        self.group_clamps = group_clamps
        self.lines = []
        self.loaded = {}
        self.serial = 0
        self.cache = {}

    def fresh(self, expr, width, mutable=False):
        while True:
            self.serial += 1
            name = f'mx_{self.serial}'
            if name not in self.law.views and name != self.law.name:
                break
        prefix = 'let mut' if mutable else 'let'
        self.lines.append(f'{prefix} {name}:u{width} = {expr};')
        return name

    def tests(self, guard):
        for name, relation, n in guard.checks:
            view = self.law.views[name]
            # Group immutable reads within one max/min. Never advance to
            # another conjunct on failure. A split changes only grouping.
            groups = [range(view.size)] if self.tiled else [range(i, i + 1) for i in range(view.size)]
            if self.first_group:
                groups = [range(self.first_group), range(self.first_group, view.size)]
                self.first_group = 0
            for group in groups:
                for i in group:
                    key = f'{name}[{i}]'
                    if key not in self.loaded:
                        self.loaded[key] = self.fresh(key, view.width)
                for i in group:
                    key = f'{name}[{i}]'
                    self.lines.append(f'guard {self.loaded[key]} {relation} {n} else return {guard.code};')
                    yield f'({key} {relation} {n})'

    def expression(self, node, env, width):
        if node.op == 'word':
            return str(node.data)
        if node.op == 'load':
            name, indices = node.data
            shape = self.law.views[name].shape
            slot = 0
            for index, size in zip(indices, shape, strict=True):
                slot = slot * size + env[index]
            text = f'{name}[{slot}]'
            return self.loaded.get(text, text)
        if node.data:
            name, axis = node.data
            values = [
                self.expression(node.args[0], {**env, name: k}, width) for k in range(self.law.axes[axis])
            ]
        else:
            values = [self.expression(child, env, width) for child in node.args]
        op = '+' if node.op == 'sum' else node.op

        def merge(a, b):
            key = (op, a, b, width)
            if self.tiled and key in self.cache:
                return self.cache[key]
            if op in ('min', 'max'):
                dst = self.fresh(a, width, True)
                rhs = self.fresh(b, width)
                pred = '<' if op == 'min' else '>'
                self.lines.append(f'if {rhs} {pred} {dst} {{ {dst} = {rhs}; }}')
            else:
                dst = self.fresh(f'{a} {op} {b}', width)
            if self.tiled:
                self.cache[key] = dst
            return dst

        # A long min/max chain already maps to a scalar intrinsic. Preserve
        # the tie and fold order. Only regroup an exact nonnegative sum.
        if self.tiled and op == '+':
            return pairs(values, merge)
        result = values[0]
        for rhs in values[1:]:
            result = merge(result, rhs)
        return result

    def code(self):
        params = []
        effects = []
        for v in self.law.views.values():
            params.append(f'{v.name}: {v.mode} view<u{v.width},{v.size}>')
            effects.append(f'{"read" if v.mode == "loan" else "write"}({v.name})')

        # The existing language can check the status using only the actual
        # input permissions. The separate IR proof checks each write and its
        # exact value without granting read access to any output.
        status = []
        tests = [test for guard in self.law.guards for test in self.tests(guard)]
        if tests:
            success = conjunction(tests)
            allowed = [
                'result == 0',
                *(f'result == {v}' for v in sorted({g.code for g in self.law.guards})),
            ]
            status = [
                f'{success} => result == 0',
                f'result == 0 => {success}',
                pairs(allowed, lambda a, b: f'({a} || {b})'),
            ]
        else:
            status = ['result == 0']
        for eq in self.law.equations:
            view = self.law.views[eq.dest]
            indices = list(product(*(range(k) for k in view.shape)))
            tile = 128 // view.width if self.tiled else 1
            inner = clamp_input(eq, view) if self.group_clamps else None
            for base in range(0, len(indices), tile):
                stores = []
                self.cache.clear()
                group = range(base, min(base + tile, len(indices)))
                if inner is not None:
                    # Interleave four independent compare/select chains.
                    # The cache is scoped to this group of read-only inputs.
                    for lane in group:
                        env = dict(zip(eq.indices, indices[lane], strict=True))
                        self.expression(inner, env, view.width)
                for pos in group:
                    env = dict(zip(eq.indices, indices[pos], strict=True))
                    value = self.expression(eq.expr, env, view.width)
                    stores.append(f'store {view.name}[{pos}] = {value};')
                self.lines.extend(stores)
        self.lines.append('return 0;')
        return '\n'.join(
            [
                f'proc {self.law.name}({", ".join(params)}) -> u{self.law.status}',
                f'    uses [{", ".join(effects)}]',
                '    ensures [',
                '        ' + ',\n        '.join(status),
                '    ] {',
                *('    ' + s for s in self.lines),
                '}',
                '',
            ]
        )


def lower(law, mode, *, first_group=0, group_clamps=False):
    if mode not in ('serial', 'tile'):
        raise ValueError(f'unknown matrix schedule {mode}')
    if first_group and not (
        mode == 'tile' and law.guards and 0 < first_group < law.views[law.guards[0].checks[0][0]].size
    ):
        raise ValueError('invalid leading group')
    if group_clamps and mode != 'tile':
        raise ValueError('clamp grouping requires a tiled schedule')
    return Emitter(law, mode == 'tile', first_group, group_clamps).code()
