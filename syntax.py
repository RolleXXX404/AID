"""Lexer and parser for AID Core 0.1 and declarative wire layouts."""
from __future__ import annotations
from dataclasses import dataclass
import re


class AidError(ValueError):
    def __init__(self, token, code, message, notes=()):
        self.token = token
        self.code = code
        self.message = message
        self.notes = tuple(notes)
        super().__init__(f"{token.line}:{token.col}: {code}: {message}")


@dataclass(frozen=True)
class Token:
    s: str
    line: int
    col: int

    def fail(self, code, message, *, notes=()):
        raise AidError(self, code, message, notes)


@dataclass(frozen=True)
class Note:
    token: Token
    message: str


@dataclass(frozen=True)
class Node:
    t: Token
    op: str
    args: tuple = ()


@dataclass(frozen=True)
class Type:
    kind: str
    width: int
    size: int = 1


@dataclass(frozen=True)
class Field:
    name: Token
    start: int
    end: int

    @property
    def mask(self):
        return (1 << (self.end - self.start)) - 1


@dataclass(frozen=True)
class Wire:
    name: Token
    width: int
    fields: tuple[Field, ...]

    def field(self, token):
        for field in self.fields:
            if field.name.s == token.s and token.s != '_':
                return field
        token.fail('E44', f'unknown or reserved field {self.name.s}.{token.s}')


@dataclass
class Procedure:
    name: Token
    params: list
    result: int
    effects: list
    body: list
    order: tuple[Token, ...] | None = None


OPS = {'==': 1, '!=': 1, '<': 1, '>': 1, '<=': 1, '>=': 1, '|': 2, '^': 3,
       '&': 4, '<<': 5, '>>': 5, '+': 6, '-': 6, '+%': 6, '-%': 6, '*': 7, '*%': 7}
CHECKED = {'add_checked', 'sub_checked', 'mul_checked'}
KEYS = set('proc uses on guard else if let return stage publish cancel view slot signal read acquire bits u32 u64'.split()) | CHECKED
LEX = re.compile(r'[ \t\r\n]+|//[^\n]*|[A-Za-z_][A-Za-z_0-9]*|0x[0-9a-fA-F](?:_?[0-9a-fA-F])*|[0-9](?:_?[0-9])*|->|==|!=|<=|>=|<<|>>|\.\.|[+*-]%|[][{}(),;.:=<>+*&|^-]')
IDENT = re.compile('[a-zA-Z_][a-zA-Z_0-9]*')


def lex(source):
    line = col = 1
    pos = 0
    while pos < len(source):
        m = LEX.match(source, pos)
        if not m:
            Token(source[pos], line, col).fail('E01', f'unexpected character {source[pos]!r}')
        s = m.group()
        if not s.isspace() and not s.startswith('//'):
            yield Token(s, line, col)
        pos = m.end()
        if '\n' in s:
            line, col = line + s.count('\n'), len(s) - s.rfind('\n')
        else:
            col += len(s)
    yield Token('<eof>', line, col)


def number(t):
    if not t.s[0].isdigit():
        t.fail('E02', 'expected unsigned literal')
    s = t.s.replace('_', '')
    if len(s) > 66:
        t.fail('E10', 'literal too long')
    v = int(s, 16 if s.startswith('0x') else 10)
    if v >= 1 << 64:
        t.fail('E10', 'literal exceeds u64')
    return v


class Parser:
    def __init__(self, src):
        self.stream = iter(lex(src))
        self.cur = next(self.stream)
        self.wires = {}

    def take(self, expected=None):
        t = self.cur
        if t.s == '<eof>' or (expected is not None and t.s != expected):
            t.fail('E02', f"expected {expected or 'token'}, got {t.s}")
        self.cur = next(self.stream)
        return t

    def name(self):
        t = self.take()
        if not IDENT.fullmatch(t.s) or t.s in KEYS:
            t.fail('E03', 'expected non-reserved identifier')
        return t

    def width(self):
        t = self.take()
        if t.s not in ('u32', 'u64'):
            t.fail('E04', 'expected u32 or u64')
        return int(t.s[1:])

    def param(self):
        name = self.name()
        self.take(':')
        if self.cur.s not in ('view', 'slot', 'signal', 'receipt'):
            return name, Type('int', self.width())
        k = self.take().s
        self.take('<')
        w = self.width()
        size = 1
        if k != 'signal':
            self.take(',')
            size = number(self.take())
            if not 1 <= size <= 64:
                name.fail('E04', 'array length must be 1..64')
        self.take('>')
        return name, Type(k, w, size)

    def effect(self):
        t = self.take()
        if t.s not in ('read', 'publish', 'consume', 'acquire'):
            t.fail('E05', 'unknown effect')
        self.take('(')
        name = self.name()
        self.take(')')
        code = None
        if t.s in ('publish', 'consume'):
            self.take('on')
            code = number(self.take())
        return t, name, code

    def items(self, end, parser):
        res = []
        if self.cur.s != end:
            res.append(parser())
            while self.cur.s == ',':
                self.take()
                res.append(parser())
        self.take(end)
        return res

    def wire(self):
        self.take('wire')
        name = self.name()
        if name.s in self.wires:
            name.fail('E11', 'duplicate wire layout')
        self.take(':')
        width = self.width()
        self.take('{')
        fields, names, used = [], set(), 0
        while self.cur.s != '}':
            key = self.name()
            if key.s == 'pack' or (key.s != '_' and key.s in names):
                key.fail('E43', 'duplicate or reserved wire field name')
            self.take(':')
            start = number(self.take())
            self.take('..')
            end = number(self.take())
            self.take(';')
            if not 0 <= start < end <= width:
                key.fail('E40', f'expected 0 <= start < end <= {width}, got {start}..{end}')
            field = Field(key, start, end)
            mask = field.mask << start
            if mask & used:
                key.fail('E41', f'overlapping bits in {name.s}: {mask & used:#x}')
            used |= mask
            fields.append(field)
            names.add(key.s)
        self.take('}')
        missing = ((1 << width) - 1) ^ used
        if missing:
            name.fail('E42', f'unassigned bits in {name.s}: {missing:#x}, use _ for reserved bits')
        self.wires[name.s] = Wire(name, width, tuple(fields))

    def module(self):
        procs = []
        # "wire" is contextual, so existing variable and procedure names remain valid.
        while self.cur.s == 'wire':
            self.wire()
        while self.cur.s != '<eof>':
            self.take('proc')
            name = self.name()
            if name.s in self.wires:
                name.fail('E11', 'procedure conflicts with wire layout')
            self.take('(')
            params = self.items(')', self.param)
            self.take('->')
            result = self.width()
            self.take('uses')
            self.take('[')
            effects = self.items(']', self.effect)
            order = None
            if self.cur.s == 'ordered':
                self.take()
                self.take('[')
                order = tuple(self.items(']', self.name))
            procs.append(Procedure(name, params, result, effects, self.block(), order))
        if not procs:
            self.cur.fail('E02', 'empty module')
        return procs

    def block(self):
        self.take('{')
        body = []
        while self.cur.s != '}':
            body.append(self.statement())
        self.take('}')
        return body

    def statement(self):
        t = self.take()
        op = t.s
        if op == 'let':
            name = self.name()
            annotation = None
            if self.cur.s == ':':
                self.take(':')
                annotation = self.width()
            self.take('=')
            if self.cur.s in CHECKED:
                fn = self.take()
                self.take('(')
                a = self.expr()
                self.take(',')
                b = self.expr()
                self.take(')')
                self.take('else')
                return Node(fn, 'checked', (name, a, b, self.block(), annotation))
            args = (name, self.expr(), annotation)
        elif op == 'guard':
            cond = self.expr()
            self.take('else')
            return Node(t, op, (cond, self.block()))
        elif op == 'if':
            cond = self.expr()
            yes = self.block()
            self.take('else')
            return Node(t, op, (cond, yes, self.block()))
        elif op == 'stage':
            slot = self.name()
            self.take('[')
            i = number(self.take())
            self.take(']')
            self.take('=')
            args = (slot, i, self.expr())
        elif op in ('publish', 'cancel', 'consume', 'retain'):
            slot = self.name()
            self.take('->')
            args = (slot, self.expr())
        elif op == 'finish':
            def action():
                command = self.take()
                if command.s not in ('publish', 'cancel', 'consume', 'retain'):
                    command.fail('E61', 'expected publish, cancel, consume or retain')
                return command, self.name()
            self.take('[')
            actions = tuple(self.items(']', action))
            self.take('->')
            args = (actions, self.expr())
        elif op == 'return':
            args = (self.expr(),)
        else:
            t.fail('E02', f'unexpected statement {op!r}')
        self.take(';')
        return Node(t, op, args)

    def wire_expr(self, layout):
        wire = self.wires.get(layout.s)
        if wire is None:
            layout.fail('E44', f'unknown wire layout {layout.s}')
        self.take('.')
        op = self.name()
        self.take('(')
        if op.s != 'pack':
            field = wire.field(op)
            base = self.expr()
            self.take(')')
            return Node(op, 'field', (base, wire, field))

        pending = {f.name.s for f in wire.fields if f.name.s != '_'}

        def assignment():
            key = self.name()
            field = wire.field(key)
            if key.s not in pending:
                key.fail('E45', f'duplicate value for {layout.s}.{key.s}')
            pending.remove(key.s)
            self.take('=')
            return field, self.expr()

        # Keep source order even when arguments arrive in a different order than the fields.
        values = self.items(')', assignment)
        if pending:
            op.fail('E45', f'missing values for {layout.s}: {", ".join(sorted(pending))}')
        return Node(op, 'pack', (wire, tuple(values)))

    def expr(self, prec=1):
        t = self.cur
        if t.s == '(':
            self.take()
            n = self.expr()
            self.take(')')
        elif t.s[0].isdigit():
            n = Node(t, 'lit', (number(self.take()),))
        elif t.s == 'bits':
            self.take()
            self.take('(')
            base = self.expr()
            self.take(',')
            start = number(self.take())
            self.take(',')
            length = number(self.take())
            self.take(')')
            n = Node(t, 'bits', (base, start, length))
        elif t.s == 'acquire':
            self.take()
            self.take('(')
            n = Node(t, 'acquire', (self.name(),))
            self.take(')')
        else:
            name = self.name()
            if self.cur.s == '.':
                n = self.wire_expr(name)
            elif self.cur.s == '[':
                self.take()
                n = Node(name, 'index', (self.expr(),))
                self.take(']')
            else:
                n = Node(name, 'name')
        while OPS.get(self.cur.s, 0) >= prec:
            op = self.take()
            n = Node(op, op.s, (n, self.expr(OPS[op.s] + 1)))
        return n
