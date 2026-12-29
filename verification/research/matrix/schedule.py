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


class Emitter:
    def __init__(self, law, tiled):
        self.law = law
        self.tiled = tiled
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
            if self.tiled:
                # Make the immutable loads for this single max/min available
                # together. Do not advance to the next conjunct on failure.
                for i in range(view.size):
                    key = f'{name}[{i}]'
                    if key not in self.loaded:
                        self.loaded[key] = self.fresh(key, view.width)
            for i in range(view.size):
                key = f'{name}[{i}]'
                if key not in self.loaded:
                    self.loaded[key] = self.fresh(key, view.width)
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
            for base in range(0, len(indices), tile):
                stores = []
                self.cache.clear()
                for pos in range(base, min(base + tile, len(indices))):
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


def lower(law, mode):
    if mode not in ('serial', 'tile'):
        raise ValueError(f'unknown matrix schedule {mode}')
    return Emitter(law, mode == 'tile').code()
