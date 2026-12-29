"""Parse the opt-in matrix fragment. Axis identity is nominal, even for equal extents."""

from dataclasses import dataclass
from math import prod

from syntax import IDENT, KEYS, Token, lex, normalize_source, number

MAX_SOURCE = 65_536
MAX_WORK = 4096
MAX_DEPTH = 32
RESERVED = KEYS | {'matrix', 'Math', 'max', 'min', 'sum', 'write', 'loan', 'edit', 'result', 'old'}


@dataclass(frozen=True)
class View:
    name: str
    mode: str
    width: int
    axes: tuple[str, ...]
    shape: tuple[int, ...]

    @property
    def size(self):
        return prod(self.shape)


@dataclass(frozen=True)
class Guard:
    checks: tuple[tuple[str, str, int], ...]
    code: int


@dataclass(frozen=True)
class Expr:
    token: Token
    op: str
    data: object = None
    args: tuple['Expr', ...] = ()
    height: int = 1


@dataclass(frozen=True)
class Equation:
    dest: str
    indices: tuple[str, ...]
    expr: Expr


@dataclass(frozen=True)
class Law:
    name: str
    status: int
    axes: dict[str, int]
    views: dict[str, View]
    guards: tuple[Guard, ...]
    bounds: dict[str, tuple[int, int]]
    equations: tuple[Equation, ...]


def limit(width):
    return (1 << width) - 1


def expect_axis(token, found, want):
    if found != want:
        token.fail('M04', f'index {token.s} has axis {found}, expected {want}')


class Parser:
    def __init__(self, source):
        if len(source.encode('utf-8')) > MAX_SOURCE:
            Token('', 1, 1).fail('M09', 'matrix source exceeds 65536 bytes')
        self.tokens = list(lex(normalize_source(source)))
        self.pos = 0
        self.axes = {}
        self.views = {}
        self.bounds = {}
        self.guarded = 0

    @property
    def token(self):
        return self.tokens[self.pos]

    def take(self, expected=None):
        here = self.token
        if here.s == '<eof>' or expected is not None and here.s != expected:
            here.fail('M01', f'expected {expected or "token"}, got {here.s}')
        self.pos += 1
        return here

    def accept(self, s):
        if self.token.s != s:
            return False
        self.take()
        return True

    def name(self):
        t = self.take()
        if not IDENT.fullmatch(t.s) or t.s in RESERVED:
            t.fail('M01', 'expected an identifier')
        if len(t.s) > 64:
            t.fail('M09', 'identifier exceeds 64 characters')
        return t

    def axis(self):
        t = self.name()
        if t.s not in self.axes:
            t.fail('M02', f'unknown axis {t.s}')
        return t

    def width(self):
        t = self.take()
        if t.s not in ('u32', 'u64'):
            t.fail('M06', 'expected an unsigned u32 or u64 word')
        return int(t.s[1:])

    def literal(self, width):
        t = self.take()
        n = number(t)
        if n > limit(width):
            t.fail('M06', f'literal outside u{width}')
        return n

    def view(self, t):
        if t.s in self.views:
            t.fail('M02', f'duplicate parameter {t.s}')
        self.take(':')
        mode = self.take()
        if mode.s not in ('loan', 'edit'):
            mode.fail('M05', 'expected loan or edit')
        self.take('view')
        self.take('<')
        width = self.width()
        self.take(',')
        axes = [self.axis().s]
        if self.accept(','):
            axes.append(self.axis().s)
        self.take('>')
        item = View(t.s, mode.s, width, tuple(axes), tuple(self.axes[k] for k in axes))
        if item.size > 64:
            t.fail('M03', 'flattened view exceeds 64 words')
        self.views[t.s] = item
        if item.mode == 'loan':
            self.bounds[t.s] = (0, limit(width))

    def effects(self):
        self.take('uses')
        start = self.take('[')
        missing = {('read' if v.mode == 'loan' else 'write', v.name) for v in self.views.values()}
        if not self.accept(']'):
            while True:
                op = self.take()
                self.take('(')
                subject = self.name()
                self.take(')')
                effect = op.s, subject.s
                if effect not in missing:
                    op.fail('M05', f'duplicate or invalid effect {op.s}({subject.s})')
                missing.remove(effect)
                if not self.accept(','):
                    break
            self.take(']')
        if missing:
            op, name = sorted(missing)[0]
            start.fail('M05', f'missing effect {op}({name})')

    def guard(self, status):
        checks = []
        while True:
            token = self.take()
            if token.s not in ('min', 'max'):
                token.fail('M01', 'expected min or max over one input')
            self.take('(')
            name = self.name()
            if name.s not in self.bounds:
                name.fail('M05', 'guard may inspect only input views')
            self.take(')')
            op = self.take()
            expected = '<=' if token.s == 'max' else '>='
            if op.s != expected:
                op.fail('M01', f'expected {expected} for {token.s}')
            view = self.views[name.s]
            value = self.literal(view.width)
            low, high = self.bounds[name.s]
            if token.s == 'max':
                high = min(high, value)
            else:
                low = max(low, value)
            if low > high:
                op.fail('M07', 'guard excludes every successful input')
            self.bounds[name.s] = low, high
            self.guarded += view.size
            if self.guarded > 256:
                token.fail('M09', 'more than 256 expanded guard tests')
            checks.append((name.s, op.s, value))
            if not self.accept('&&'):
                break
        self.take('else')
        self.take('return')
        if not (code := self.literal(status)):
            self.tokens[self.pos - 1].fail('M08', 'a refusal must return a nonzero status')
        self.take(';')
        return Guard(tuple(checks), code)

    def bind(self, env):
        name = self.name()
        if name.s in env or name.s in self.views:
            name.fail('M02', f'duplicate or shadowed index {name.s}')
        self.take(':')
        axis = self.axis()
        env[name.s] = axis.s
        return name, axis.s

    def element(self, env, width):
        t = self.name()
        if t.s not in self.bounds:
            t.fail('M05', 'Math may read only declared loan views')
        view = self.views[t.s]
        if view.width != width:
            t.fail('M06', f'expected u{width}, got u{view.width}')
        self.take('[')
        names = []
        for axis in view.axes:
            if names:
                self.take(',')
            i = self.name()
            if i.s not in env:
                i.fail('M02', f'unbound index {i.s}')
            expect_axis(i, env[i.s], axis)
            names.append(i.s)
        self.take(']')
        return Expr(t, 'load', (t.s, tuple(names)))

    def expression(self, env, width, level=0, minimum=1):
        if level >= MAX_DEPTH:
            self.token.fail('M09', 'expression exceeds 32 levels')
        t = self.token
        if self.accept('('):
            node = self.expression(env, width, level + 1)
            self.take(')')
        elif t.s[0].isdigit():
            node = Expr(t, 'word', self.literal(width))
        elif t.s in ('sum', 'min', 'max'):
            self.take()
            self.take('(')
            if self.token.s != '<eof>' and self.tokens[self.pos + 1].s == ':':
                inner = env.copy()
                index, axis = self.bind(inner)
                self.take(',')
                value = self.expression(inner, width, level + 1)
                node = Expr(t, t.s, (index.s, axis), (value,), value.height + 1)
            else:
                if t.s == 'sum':
                    t.fail('M01', 'sum requires a bound index')
                a = self.expression(env, width, level + 1)
                self.take(',')
                b = self.expression(env, width, level + 1)
                node = Expr(t, t.s, None, (a, b), 1 + max(a.height, b.height))
            self.take(')')
        else:
            node = self.element(env, width)
        precedence = {'+': 1, '-': 1, '*': 2}
        while (prio := precedence.get(self.token.s, 0)) >= minimum:
            op = self.take()
            right = self.expression(env, width, level + 1, prio + 1)
            node = Expr(op, op.s, None, (node, right), 1 + max(node.height, right.height))
            if node.height > MAX_DEPTH:
                op.fail('M09', 'expression exceeds 32 levels')
        if node.height > MAX_DEPTH:
            t.fail('M09', 'expression exceeds 32 levels')
        return node

    def equation(self, missing):
        dest = self.name()
        view = self.views.get(dest.s)
        if view is None or view.mode != 'edit':
            dest.fail('M05', 'expected an edit view on the left of an equation')
        if dest.s not in missing:
            dest.fail('M08', f'{dest.s} defined more than once')
        missing.remove(dest.s)
        self.take('[')
        env = {}
        for want in view.axes:
            if env:
                self.take(',')
            index, axis = self.bind(env)
            expect_axis(index, axis, want)
        self.take(']')
        self.take('=')
        value = self.expression(env, view.width)
        self.take(';')
        return Equation(dest.s, tuple(env), value)

    def parse(self):
        self.take('matrix')
        name = self.name().s
        self.take('<')
        while True:
            t = self.name()
            if t.s in self.axes:
                t.fail('M02', f'duplicate axis {t.s}')
            self.take('=')
            n = number(self.take())
            if not 1 <= n <= 64:
                t.fail('M03', 'axis length must be in 1..64')
            self.axes[t.s] = n
            if not self.accept(','):
                break
        self.take('>')
        self.take('(')
        while True:
            self.view(self.name())
            if not self.accept(','):
                break
        self.take(')')
        if sum(v.size for v in self.views.values()) > 256:
            self.token.fail('M09', 'more than 256 parameter words')
        self.take('->')
        status = self.width()
        self.effects()
        self.take('{')
        guards = []
        while self.accept('guard'):
            guards.append(self.guard(status))
        self.take('Math')
        self.take('{')
        missing = {v.name for v in self.views.values() if v.mode == 'edit'}
        equations = []
        while self.token.s != '}':
            equations.append(self.equation(missing))
        if missing or not equations:
            self.token.fail('M08', 'every edit view must have exactly one complete equation')
        self.take('}')
        self.take('return')
        if self.literal(status) != 0:
            self.tokens[self.pos - 1].fail('M08', 'success must return zero')
        self.take(';')
        self.take('}')
        if self.token.s != '<eof>':
            self.token.fail('M01', 'expected a single matrix declaration')
        return Law(name, status, self.axes, self.views, tuple(guards), self.bounds, tuple(equations))
