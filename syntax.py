"""Lexer and parser for AID Core 0.1 and declarative wire layouts."""
from __future__ import annotations
from collections.abc import Mapping
from dataclasses import dataclass, field, replace
from itertools import tee
import re
from types import MappingProxyType
import signedmath as sm
import floatmath as fm
import casts


class AidError(ValueError):
    def __init__(self, token, code, message, notes=(), *, replacement=None, hint=None):
        self.token = token
        self.code = code
        self.message = message
        self.notes = tuple(notes)
        self.replacement = replacement
        self.hint = hint
        super().__init__(f"{token.line}:{token.col}: {code}: {message}")


@dataclass(frozen=True, slots=True)
class Token:
    s: str
    line: int
    col: int
    spelling: str | None = None

    def fail(self, code, message, *, notes=(), replacement=None, hint=None):
        raise AidError(self, code, message, notes, replacement=replacement, hint=hint)


def spelling(text, names):
    """Only suggest an unambiguous single edit, transposition or case change."""
    def nearby(name):
        a, b = sorted((name, text), key=len)
        if len(b) - len(a) > 1:
            return False
        if a.lower() == b.lower():
            return True
        first = next((i for i in range(len(a)) if a[i] != b[i]), len(a))
        if len(a) != len(b):
            return a[first:] == b[first+1:]
        return (a[first+1:] == b[first+1:] or
                a[first:first+2] == b[first:first+2][::-1] and a[first+2:] == b[first+2:])

    choices = [name for name in names if nearby(name)]
    return choices[0] if len(choices) == 1 else None


@dataclass(frozen=True, slots=True)
class Note:
    token: Token
    message: str


@dataclass(frozen=True, slots=True)
class LoopSite:
    """Source of the finite proof copies. A missing index denotes do/when."""
    start: int
    stop: int
    dynamic: bool
    barrier: str | None


@dataclass(frozen=True, slots=True)
class ShiftedIndex:
    """Provenance of a folded destination and its implicit read in an update."""
    name: str
    delta: int


@dataclass(frozen=True, slots=True)
class Node:
    t: Token
    op: str
    args: tuple = ()
    loop: LoopSite | str | ShiftedIndex | None = None


@dataclass(frozen=True, slots=True)
class Domain:
    name: Token
    kind: str
    width: int
    variants: tuple[tuple[Token, int], ...]
    member: str = 'value'
    low: int = 0
    high: int = 0

    @property
    def address(self):
        return self.kind == 'address'

    @property
    def value_class(self):
        return self.kind=='value'

    def accepts(self,value):
        if self.kind == 'float':
            return type(value) is int and 0 <= value < 1 << self.width
        if self.kind == 'signed':
            return self.low <= value <= self.high
        if self.value_class:
            return self.low<=value<=self.high
        return any(v==value for _,v in self.variants)

    def resolve(self, token):
        if self.value_class:
            token.fail('E91','use a value class constructor')
        if self.address:
            token.fail('E58','an address has no variants')
        for name, value in self.variants:
            if name.s == token.s:
                return value
        token.fail('E52', f'unknown {self.name.s} variant {token.s}',
                   replacement=spelling(token.s, (n.s for n,_ in self.variants)),
                   notes=[Note(self.name, 'variants: ' + ', '.join(n.s for n, _ in self.variants))])

    def label(self, value):
        if self.kind == 'float':
            return str(fm.unpack(value, self.width)) if self.accepts(value) else None
        if self.kind == 'signed':
            return str(value) if self.accepts(value) else None
        if self.value_class:
            return f'{self.name.s}({value})' if self.accepts(value) else None
        return next((self.name.s + '.' + n.s for n, k in self.variants if k == value), None)


def signed_type(width):
    return Domain(Token(f'i{width}', 1, 1), 'signed', width, (), 'value', *sm.bounds(width))


I32, I64 = signed_type(32), signed_type(64)
F32 = Domain(Token('f32', 1, 1), 'float', 32, ())
F64 = Domain(Token('f64', 1, 1), 'float', 64, ())
FLOATS = MappingProxyType({'f32': F32, 'float': F32, 'f64': F64, 'double': F64})
NUMBERS = MappingProxyType({'i32': I32, 'int': I32, 'i64': I64, 'long': I64, **FLOATS})
INTEGER_TARGETS = MappingProxyType(
    {'u32': (32, None), 'u64': (64, None), 'i32': (32, I32), 'i64': (64, I64)}
)


def has_fp_type(ty):
    return fm.real(ty.domain) or bool(ty.record and any(fm.real(f.domain) for f in ty.record.fields))


def interval_fits(width, domain, lo, hi):
    if width not in (32, 64) or domain and not sm.signed(domain):
        return False
    low, high = sm.bounds(width) if domain else (0, (1 << width) - 1)
    return low <= lo <= hi <= high


def decimal(token):
    text = token.s
    return not text.startswith('0x') and ('.' in text or 'e' in text or 'E' in text)


@dataclass(frozen=True, slots=True)
class Constant:
    name: Token
    width: int
    value: int
    domain: Domain | None = None

    @property
    def unsigned(self):
        return self.domain is None and self.width in (32, 64)


@dataclass(frozen=True, slots=True)
class Member:
    name: Token
    width: int
    offset: int
    domain: Domain | None = None


@dataclass(frozen=True, slots=True)
class Record:
    name: Token
    fields: tuple[Member, ...]
    size: int
    alignment: int
    padding: tuple[int, ...]
    fixed: bool = False

    @property
    def width(self):
        # A row's field access width is independent of over-alignment.
        return max(m.width for m in self.fields)

    def index(self, token):
        for i, member in enumerate(self.fields):
            if member.name.s == token.s:
                return i
        token.fail('E51', f'unknown field {self.name.s}.{token.s}',
                   replacement=spelling(token.s, (m.name.s for m in self.fields)),
                   notes=[Note(self.name, 'fields: ' + ', '.join(m.name.s for m in self.fields))])


@dataclass(frozen=True, slots=True)
class Type:
    kind: str
    width: int
    size: int = 1
    domain: Domain | None = None
    record: Record | None = None
    mode: str | None = None
    block: bool = False
    buffer: bool = False

    @property
    def writable(self):
        return self.kind=='view' and self.mode in ('own','edit')

    @property
    def cells(self):
        """Scalar proof inputs. The public extent of a block counts records."""
        return self.size * len(self.record.fields) if self.block else self.size

    def element(self, index):
        if self.block:
            return self.record.fields[index % len(self.record.fields)]
        return self.record.fields[index] if self.record else self

    def field(self, index):
        if self.block:
            return self.element(index).name.s
        return self.record.fields[index].name.s if self.record else index

    def label(self, name, index):
        if self.block:
            return f'{name}[{index // len(self.record.fields)}].{self.field(index)}'
        return f'{name}.{self.field(index)}' if self.record else f'{name}[{index}]'

    def cell_value(self, data, index):
        if self.block:
            data = data[index // len(self.record.fields)]
        return data[self.field(index)]

    def text(self):
        if self.mode:
            return self.mode+' '+replace(self,mode=None).text()
        if self.buffer:
            element = self.record.name.s if self.record else self.domain.name.s if self.domain else f'u{self.width}'
            return f'buffer<{element},{self.size}>'
        if self.kind == 'int':
            if self.width == 1:
                return 'bool'
            return self.domain.name.s if self.domain else f'u{self.width}'
        if self.record:
            if self.block:
                return f'view<{self.record.name.s},{self.size}>'
            return f'{self.kind}<{self.record.name.s}>'
        count = '' if self.kind == 'signal' else f',{self.size}'
        element = self.domain.name.s if self.domain else f'u{self.width}'
        return f'{self.kind}<{element}{count}>'


@dataclass(frozen=True, slots=True)
class Field:
    name: Token
    start: int
    end: int

    @property
    def mask(self):
        return (1 << (self.end - self.start)) - 1


@dataclass(frozen=True, slots=True)
class Wire:
    name: Token
    width: int
    fields: tuple[Field, ...]

    def field(self, token):
        for item in self.fields:
            if item.name.s == token.s and token.s != '_':
                return item
        token.fail('E44', f'unknown or reserved field {self.name.s}.{token.s}')


@dataclass(frozen=True, slots=True)
class Procedure:
    name: Token
    params: tuple[tuple[Token, Type], ...]
    result: int
    effects: tuple[tuple[Token, Token, int | None], ...]
    body: tuple[Node, ...]
    order: tuple[Token, ...] | None = None
    returns: Domain | None = None
    ensures: tuple[Node, ...] = ()
    internal: bool = False
    requires: tuple[Node, ...] = ()
    loops: tuple = ()
    aliases: Mapping[str, str] = field(default_factory=lambda: MappingProxyType({}))
    retries: tuple = ()
    # One-based expanded postcondition number -> source binder and value.
    families: Mapping[int, tuple[str, int]] = field(default_factory=lambda: MappingProxyType({}))
    loop_labels: Mapping[str, Token] = field(default_factory=lambda: MappingProxyType({}))
    fp: bool = False
    effectful: bool = False
    # Local view name -> (backing resource, statically known view type).
    slices: Mapping[str, tuple[str, Type]] = field(default_factory=lambda: MappingProxyType({}))
    # Each public group becomes one pointer. Proofs keep the resources distinct.
    workspaces: tuple = ()
    # Only explicitly narrowed write effects appear here. Indices refer to
    # members of one record, never to rows, flattened cells or byte offsets.
    write_fields: Mapping[str, frozenset[int]] = field(default_factory=lambda: MappingProxyType({}))
    compute: bool = False

    @property
    def call_limit(self):
        return COMPUTE_LIMIT if self.compute else MAX_CALLS

    @property
    def walk_limit(self):
        return COMPUTE_LIMIT if self.compute else MAX_WALK

    def field_names(self, resource):
        ty = next(ty for name, ty in self.params if name.s == resource)
        return [ty.field(i) for i in sorted(self.write_fields[resource])]

    @property
    def symbol(self):
        return ('aid.fn.' if self.internal else '') + self.name.s


OPS = {'==': 1, '!=': 1, '<': 1, '>': 1, '<=': 1, '>=': 1, '|': 2, '^': 3,
       '&': 4, '<<': 5, '>>': 5, '+': 6, '-': 6, '+%': 6, '-%': 6, '*': 7, '*%': 7, '/': 7, '%': 7}
WRAPPING = {'+%': '+', '-%': '-', '*%': '*'}
OPS.update({'||': -1, '&&': 0})
POST_OPS = {**OPS, '=>': -2}
OUTCOMES = {'published': 'publish', 'cancelled': 'cancel', 'consumed': 'consume', 'retained': 'retain'}
CHECKED = {'add_checked', 'sub_checked', 'mul_checked','offset_checked','distance_checked'}
BOOLEAN = {'true': 1, 'false': 0}
KEYS = set('proc uses on guard else if let return stage publish cancel view slot signal read acquire bits u32 u64'.split()) | CHECKED | set(BOOLEAN)
# Consume horizontal whitespace together with the next token. An explicit
# invalid-character branch keeps finditer from searching past a lexical error.
# The end branch consumes trailing spaces in one match, even on a long line.
LEX = re.compile(
    r'[ \t\r]*(?:'
    r'([A-Za-z_][A-Za-z_0-9]*|0x[0-9a-fA-F](?:_?[0-9a-fA-F])*|'
    r'[0-9](?:_?[0-9])*(?:\.[0-9](?:_?[0-9])*)?(?:[eE][+-]?[0-9](?:_?[0-9])*)?|'
    r'::|->|==|!=|<=|>=|<<|>>|\.\.|=>|&&|\|\||[+*-]%|/(?!/)|[][{}(),;.:=<>+*%&|^!-])'
    r'|(\n+)|//[^\n]*|(.)|\Z)'
)
IDENT = re.compile('[a-zA-Z_][a-zA-Z_0-9]*')
# Same structural bound as the independent Rust front end. Parsing depth
# and tree depth differ for parentheses and left-associated expressions.
MAX_DEPTH = 128
MAX_CALL_DEPTH = 32
MAX_CALLS = 65_536
MAX_WALK = 65_536
COMPUTE_LIMIT = 1_048_576
MAX_STEPS = 16_777_216


def body_open(tokens, start):
    """Find an executable procedure body in an already parsed token sequence.

    An all template also has braces, but only inside a contract list.
    """
    brackets = 0
    for i in range(start, len(tokens)):
        word = tokens[i].s
        brackets += (word == '[') - (word == ']')
        if not brackets and word == '{':
            return i
    raise ValueError('missing procedure body')


def normalize_source(source: str) -> str:
    """Use the same line endings for parsing, positions and source identity."""
    return source.replace('\r\n', '\n').replace('\r', '\n')


def lex(source):
    line = 1
    newline = -1
    for m in LEX.finditer(source):
        kind = m.lastindex
        if kind == 1:
            yield Token(m[1], line, m.start(1) - newline)
        elif kind == 2:
            line += len(m[2])
            newline = m.end() - 1
        elif kind == 3:
            Token(m[3], line, m.start(3) - newline).fail('E01', f'unexpected character {m[3]!r}')
    yield Token('<eof>', line, len(source) - newline)


def number(t):
    if not t.s[0].isdigit():
        t.fail('E02', 'expected unsigned literal')
    s = t.s.replace('_', '')
    if len(s) > 66:
        t.fail('E10', 'literal too long')
    try:
        v = int(s, 16 if s.startswith('0x') else 10)
    except ValueError:
        t.fail('E10', 'expected an integer literal')
    if v >= 1 << 64:
        t.fail('E10', 'literal exceeds u64')
    return v


class Parser:
    def __init__(self, src):
        self.stream = iter(lex(src))
        self.cur = next(self.stream)
        self.package=None
        if self.cur.s in ('module','use'):
            from namespaces import link
            self.package=link([self.cur,*self.stream])
            self.stream=iter(self.package.tokens)
            self.cur=next(self.stream)
        self.wires = {}
        self.constants = {}
        self.records = {}
        self.workspaces = {}
        self.groups = {}
        self.group_signatures = {}
        self.domains = {}
        self.has_values=False
        self.params = {}
        self.returns = None
        self.in_post = False
        self.fp = False
        self.functions = set()
        self.indices = {}
        self.static_indices = set()
        self.stage_count = 0
        self.loop_budget = 4096
        self.expanded_tokens = 0
        self.family_budget = 4096
        self.family_tokens = 0
        self.finish_words = 0
        self.loops = []
        self.when_depth = 0
        self.retry_depth=0
        self.walk_depth=0
        self.induction_limit = None
        self.expanding_family = False
        self.parsing_prefix = False
        self.contract_list = False
        self.retries=[]

    def take(self, expected=None, project=True):
        t = self.cur
        if self.in_post and self.indices:
            self.family_tokens += 1
            if self.family_tokens > 131072:
                t.fail('E81', 'postcondition expansion exceeds 131072 tokens')
        elif self.indices or self.retry_depth:
            self.expanded_tokens+=1
            if self.expanded_tokens>131072:
                t.fail('E81','loop expansion exceeds 131072 tokens')
        if t.s == '<eof>' or (expected is not None and t.s != expected):
            t.fail('E02', f"expected {expected or 'token'}, got {t.s}")
        self.cur = next(self.stream)
        if self.groups and project and self.cur.s == '.' and (group := self.groups.get(t.s)):
            self.take('.')
            member = self.take(project=False)
            if not IDENT.fullmatch(member.s) or member.s in KEYS:
                member.fail('E03', 'expected non-reserved identifier')
            return group.project(t, member)
        return t

    def name(self):
        t = self.take()
        if (not IDENT.fullmatch(t.s) and not (self.groups and t.s in self.params)) or t.s in KEYS:
            t.fail('E03', 'expected non-reserved identifier')
        return t

    def width(self):
        t = self.take()
        if t.s not in ('u32', 'u64'):
            t.fail('E04', 'expected u32 or u64')
        return int(t.s[1:])

    def unique(self, name):
        for table in (self.constants, self.domains, self.records, self.wires, self.workspaces):
            if name.s in table:
                name.fail('E11', f'duplicate declaration {name.s}',
                          notes=[Note(table[name.s].name, 'previous declaration')])

    def scalar(self):
        if self.cur.s in self.domains:
            domain = self.domains[self.take().s]
            return domain.width, domain
        if self.cur.s in NUMBERS:
            domain = NUMBERS[self.take().s]
            return domain.width, domain
        if self.cur.s in ('bool', 'boolean'):
            self.take()
            return 1, None
        return self.width(), None

    def nat(self, *, store=False):
        token = self.take()
        if token.s in self.indices:
            if not store and not self.in_post:
                self.static_indices.add(token.s)
            return self.indices[token.s]
        const = self.constants.get(token.s)
        if const is None:
            return number(token)
        if not const.unsigned:
            token.fail('E55', 'integer constant required')
        return const.value

    def interval_bounds(self, at):
        """Parse mathematical endpoints. The tested word supplies their width."""

        def endpoint():
            negated = self.cur.s == '-'
            if negated:
                self.take()
            const = self.constants.get(self.cur.s)
            if const is not None and sm.signed(const.domain):
                self.take()
                n = const.value
            else:
                n = self.nat()
            return -n if negated else n

        lo = endpoint()
        self.take('..')
        closed = self.cur.s == '='
        if closed:
            self.take()
        hi = endpoint() - int(not closed)
        if hi < lo:
            at.fail('E92', 'empty integer interval')
        return lo, hi

    def static_subscript(self):
        name = self.cur.s if self.cur.s in self.indices else None
        value = self.nat(store=True)
        if name is None:
            return value, name
        result = self.displaced(value)
        delta = result - value
        return result, ShiftedIndex(name, delta) if delta else name

    def displaced(self, value):
        if self.cur.s not in ('+', '-'):
            return value
        op = self.take()
        if self.cur.s in self.indices:
            self.cur.fail('E02', 'expected a constant displacement')
        amount = self.nat()
        delta = amount if op.s == '+' else -amount
        if not 0 <= value + delta < 1 << 64:
            op.fail('E16', 'index displacement is outside u64')
        return value + delta

    def variant(self, token):
        domain = self.domains[token.s]
        self.take('.')
        key = self.name()
        value = domain.resolve(key)
        declaration = next(t for t, k in domain.variants if k == value)
        return Constant(declaration, domain.width, value, domain)

    def const(self):
        self.take('const')
        name = self.name()
        self.unique(name)
        self.take(':')
        width, domain = self.scalar()
        self.take('=')
        value = constant_value(self.expr(), width, domain)
        self.take(';')
        self.constants[name.s] = Constant(name, width, value, domain)

    def separator(self):
        if self.cur.s != '}':
            if self.cur.s == ',':
                self.take()
            else:
                self.take(';')

    def value_class(self):
        self.take('value')
        self.take('class')
        name=self.name()
        self.unique(name)
        if name.s in ('code','raw'):
            name.fail('E91','reserved intrinsic name')
        self.take('(')
        member='value'
        if self.cur.s=='val':
            self.take()
            member=self.name().s
            self.take(':')
        width=self.width()
        self.take(')')
        lo,hi=0,(1<<width)-1
        if self.cur.s=='in':
            self.take()
            lo=self.nat()
            self.take('..')
            inclusive=self.cur.s=='='
            if inclusive:
                self.take()
            hi=self.nat()-int(not inclusive)
        self.take(';')
        if not 0<=lo<=hi<1<<width:
            name.fail('E91',f'expected a nonempty interval within u{width}')
        self.has_values=True
        self.domains[name.s]=Domain(name,'value',width,(),member,lo,hi)

    def domain(self):
        kind = self.take()
        name = self.name()
        self.unique(name)
        self.take(':')
        width = self.width()
        if kind.s == 'address':
            self.take(';')
            self.domains[name.s] = Domain(name,kind.s,width,())
            return
        self.take('{')
        variants, names, values = [], {}, {}
        while self.cur.s != '}':
            key = self.name()
            if key.s in names:
                key.fail('E52', 'duplicate variant', notes=[Note(names[key.s], 'first declaration')])
            self.take('=')
            v = constant_value(self.expr(), width)
            if v in values:
                key.fail('E52', f'duplicate discriminant {v}',
                         notes=[Note(values[v], 'value already assigned')])
            variants.append((key, v))
            names[key.s] = values[v] = key
            self.separator()
        self.take('}')
        if not variants:
            name.fail('E52', 'expected at least one named variant')
        self.domains[name.s] = Domain(name, kind.s, width, tuple(variants))

    def record(self):
        self.take()
        name = self.name()
        self.unique(name)
        layout = None
        if self.cur.s == 'layout':
            layout = self.take()
            self.take('(')
            self.take('size')
            self.take('=')
            total = self.nat()
            self.take(',')
            self.take('align')
            self.take('=')
            alignment = self.nat()
            if self.cur.s == ',':
                self.take()
            self.take(')')
            if (alignment not in (4,8,16,32,64) or not 1 <= total <= 4096
                    or total % alignment):
                layout.fail('E56','size must be 1..4096 and a multiple of alignment 4, 8, 16, 32 or 64')
        self.take('{')
        fields, names, padding = [], {}, []
        offset, align = 0, 4
        while self.cur.s != '}':
            key = self.name()
            if key.s in names or key.s == '_' or len(fields) == 64:
                notes = [Note(names[key.s], 'first declaration')] if key.s in names else []
                key.fail('E50', 'record needs 1..64 distinct named fields', notes=notes)
            names[key.s] = key
            self.take(':')
            w, domain = self.scalar()
            if w == 1:
                key.fail('E04', 'bool is a scalar, use an explicit word for stored flags')
            size = w // 8
            align = max(align, size)
            if layout:
                if self.cur.s != 'at':
                    key.fail('E56','fixed layouts require an explicit byte offset for every field')
                self.take()
                position = self.cur
                start = self.nat()
                if alignment < size or start % size or start < offset or start + size > total:
                    position.fail('E57', f'expected aligned field at or after {offset} ending within {total} bytes',
                                  notes=[Note(layout,'fixed layout declared here')])
                padding.extend(range(offset,start,4))
                offset = start
            elif self.cur.s == 'at':
                self.cur.fail('E56','offsets require layout(size=..., align=...)')
            elif offset % size:
                padding.append(offset)
                offset += 4
            fields.append(Member(key, w, offset, domain))
            offset += size
            self.separator()
        self.take('}')
        if not fields:
            name.fail('E50', 'empty record')
        if layout:
            padding.extend(range(offset,total,4))
            offset, align = total, alignment
        elif offset % align:
            padding.append(offset)
            offset += 4
        self.records[name.s] = Record(name, tuple(fields), offset, align, tuple(padding), bool(layout))

    def variable(self):
        token = self.name()
        if self.groups and (token.s in self.groups or '.' in token.s):
            token.fail('E11', 'cannot shadow a workspace or projected field')
        if token.s in self.indices:
            token.fail('E11','cannot shadow a loop index')
        if token.s in self.constants or token.s in self.domains or token.s in self.records or token.s in self.workspaces:
            self.unique(token)
        return token

    def param(self):
        name = self.variable()
        self.take(':')
        qualifier = self.take() if self.cur.s in ('own','loan','edit') else None
        if self.cur.s in self.workspaces:
            import workspaces
            return workspaces.parameter(self, name, qualifier)
        _,ty=self.param_type(name)
        if ty.buffer and qualifier is None:
            name.fail('E94', 'a buffer needs loan, edit or own')
        if ty.block and not ty.buffer and (qualifier is None or qualifier.s not in ('loan', 'edit')):
            name.fail('E94', 'a block of records requires loan or edit')
        if qualifier:
            if ty.kind!='view' and not (qualifier.s=='own' and ty.kind in ('slot','receipt')):
                qualifier.fail('E94','expected a memory object or an owned linear endpoint')
            ty=replace(ty,mode=qualifier.s)
        return name,ty

    def param_type(self,name):
        buffer = self.cur.s == 'buffer' and 'buffer' not in self.records and 'buffer' not in self.domains
        if not buffer and self.cur.s not in ('view', 'slot', 'signal', 'receipt'):
            if self.cur.s in self.records:
                rec = self.records[self.take().s]
                return name, Type('view', rec.width, len(rec.fields), record=rec)
            w, domain = self.scalar()
            return name, Type('int', w, domain=domain)
        k = self.take().s
        if buffer:
            k = 'view'
        self.take('<')
        if self.cur.s in self.records and k != 'signal':
            rec = self.records[self.take().s]
            if k == 'view' and self.cur.s == ',':
                self.take(',')
                count = self.nat()
                if buffer and not 1 <= count <= 0x7fff_ffff // rec.size:
                    name.fail('E04', 'buffer byte length must be in 1..2147483647')
                if not buffer and not 1 <= count <= 64:
                    name.fail('E04', 'record count must be 1..64')
                self.take('>')
                return name, Type(k, rec.width, count, record=rec, block=True, buffer=buffer)
            if buffer:
                name.fail('E04', 'a buffer needs an element count')
            self.take('>')
            return name, Type(k, rec.width, len(rec.fields), record=rec)
        domain = None
        if k == 'view' and self.cur.s in NUMBERS and self.cur.s not in self.domains:
            w, domain = self.scalar()
        else:
            w = self.width()
        size = 1
        if k != 'signal':
            self.take(',')
            size = self.nat()
            if buffer and not 1 <= size <= 0x7fff_ffff // (w // 8):
                name.fail('E04', 'buffer byte length must be in 1..2147483647')
            if not buffer and not 1 <= size <= 64:
                name.fail('E04', 'array length must be 1..64')
        self.take('>')
        return name, Type(k, w, size, domain=domain, buffer=buffer)

    def member(self, base, *, block=False):
        self.take('.')
        key = self.name()
        ty = self.params.get(base.s)
        if ty is None or ty.record is None:
            key.fail('E51', f'{base.s} is not a record')
        if ty.block != block:
            key.fail('E51', 'select a record by index before selecting its field')
        return ty.record.index(key)

    def indexed(self, base, *, allow_block=False):
        ty = self.params.get(base.s)
        if ty and ty.record and not (ty.block and allow_block):
            base.fail('E51', f'select a named field of {ty.record.name.s}')
        self.take('[')
        return bool(ty and ty.block)

    def effect(self):
        t = self.take()
        if t.s == 'compute':
            if self.compute:
                t.fail('E23', 'duplicate compute profile')
            self.compute = True
            return t, t, None
        if t.s == 'fp':
            if self.fp:
                t.fail('E23', 'duplicate fp profile')
            self.fp = True
            return t, t, None
        if t.s not in ('read', 'write','publish', 'consume', 'acquire'):
            t.fail('E05', 'unknown effect')
        self.take('(')
        name = self.name()
        if t.s == 'write' and self.cur.s == '.':
            fields = set()
            base = name
            while True:
                if base.s != name.s:
                    base.fail('E23', 'use a separate write effect for each record')
                index = self.member(base)
                if index in fields:
                    base.fail('E23', 'duplicate field in write effect')
                fields.add(index)
                if self.cur.s != ',':
                    break
                self.take(',')
                base = self.name()
            self.write_fields[name.s] = frozenset(fields)
        self.take(')')
        code = None
        if t.s in ('publish', 'consume'):
            self.take('on')
            tag = self.take()
            if tag.s in BOOLEAN:
                const = Constant(tag, 1, BOOLEAN[tag.s])
            elif tag.s in self.domains:
                const = self.variant(tag)
            elif tag.s in self.constants:
                const = self.constants[tag.s]
            else:
                if self.result == 1:
                    tag.fail('E12', 'a boolean success status must be true or false')
                if self.returns and not sm.signed(self.returns) and tag.s[0].isdigit():
                    tag.fail('E55', f'expected a member of {self.returns.name.s}')
                code = -number(self.take()) if tag.s == '-' and sm.signed(self.returns) else number(tag)
                if sm.signed(self.returns) and not self.returns.accepts(code):
                    tag.fail('E10', 'success code exceeds result type')
                const = None
            if const:
                if const.domain != self.returns:
                    tag.fail('E55', 'status belongs to a different domain')
                if const.width != self.result:
                    tag.fail('E12', 'status width mismatch')
                code = const.value
        return t, name, code

    def items(self, end, parser, *, trailing=True):
        res = []
        if self.cur.s != end:
            res.append(parser())
            while self.cur.s == ',':
                self.take()
                if trailing and self.cur.s == end:
                    break
                res.append(parser())
        self.take(end)
        return res

    def wire(self):
        self.take('wire')
        name = self.name()
        self.unique(name)
        self.take(':')
        width = self.width()
        self.take('{')
        fields, names, used = [], set(), 0
        while self.cur.s != '}':
            key = self.name()
            if key.s == 'pack' or (key.s != '_' and key.s in names):
                key.fail('E43', 'duplicate or reserved wire field name')
            self.take(':')
            start = self.nat()
            self.take('..')
            end = self.nat()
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

    def family_start(self):
        # "all" remains a valid identifier, including in "all == in".
        if self.in_pre or self.cur.s != 'all':
            return False
        look, self.stream = tee(self.stream)
        name = next(look)
        return name.s != 'is' and IDENT.fullmatch(name.s) and next(look).s == 'in'

    def family_binder(self):
        binder = self.name()
        self.unique(binder)
        if binder.s in self.params or binder.s in self.indices or binder.s in OUTCOMES or binder.s in (
            'result', 'old', 'reads', 'observed', 'before', 'code', 'raw', 'when', 'all', 'in',
        ):
            binder.fail('E11', 'postcondition index shadows a parameter or intrinsic')
        self.take('in')
        return binder

    def has_family_limit(self):
        # The old static family still expands before type checking. Only
        # the explicit "limit N {" suffix selects a single symbolic index.
        look,self.stream=tee(self.stream)
        first=second=None
        for token in look:
            if token.s in ('{','}',';','<eof>'):
                return token.s=='{' and first=='limit'
            first,second=second,token.s
        return False

    def prefix(self, depth):
        token = self.take('all')
        if not self.contract_list and self.induction_limit is None:
            token.fail('E70','put symbolic all in an ensures or invariant list')
        if self.parsing_prefix:
            token.fail('E70','nested symbolic ranges are unavailable')
        self.parsing_prefix = True
        binder = self.family_binder()
        if self.nat()!=0:
            token.fail('E80','symbolic all requires a zero lower bound')
        self.take('..')
        bound = self.expr(depth=depth)
        if self.cur.s == 'limit':
            self.take()
            maximum = self.nat()
        elif self.induction_limit and bound.op=='name' and bound.t.s==self.induction_limit[0]:
            maximum = self.induction_limit[1]
        else:
            token.fail('E80','symbolic all needs a limit or the current loop counter')
        if maximum > MAX_WALK:
            token.fail('E80','symbolic all limit exceeds 65536')
        self.take('{')
        term = self.expr(depth=depth)
        self.take('}')
        self.parsing_prefix = False
        return Node(token,'prefix',(binder,bound,maximum,term))

    def contract_item(self, clauses, families):
        if not self.family_start() or self.has_family_limit():
            clauses.append(self.expr())
            return
        token = self.take('all')
        binder = self.family_binder()
        start = self.displaced(self.nat())
        self.take('..')
        end = self.displaced(self.nat())
        if start > end or end > 256:
            token.fail('E80', 'expected 0 <= start <= end <= 256 for all')
        self.family_budget -= max(end - start, 1)
        if self.family_budget < 0:
            token.fail('E81', 'postcondition expansion exceeds 4096 items')
        marker, saved = self.cur, self.stream
        for i in range(start, max(end, start + 1)):
            self.cur = marker
            self.stream, saved = tee(saved)
            self.indices[binder.s] = i
            self.take('{')
            self.expanding_family = True
            term = self.expr()
            self.expanding_family = False
            self.take('}')
            del self.indices[binder.s]
            if start == end:
                # Check even an empty template statically. Its lazy premise
                # is false, so it cannot constrain any caller or exit.
                zero = Node(token, 'lit', (0,))
                never = Node(token, '==', (zero, Node(token, 'lit', (1,))))
                term = Node(token, '=>', (never, term))
            else:
                families[len(clauses) + 1] = (binder.s, i)
            clauses.append(term)

    def module(self):
        procs = []
        # "wire" is contextual, so existing variable and procedure names remain valid.
        declarations = {'wire': self.wire, 'record': self.record, 'struct': self.record,
                        'const': self.const, 'enum': self.domain, 'error': self.domain,
                        'address': self.domain, 'value':self.value_class}
        while self.cur.s in declarations or self.cur.s == 'workspace':
            if self.cur.s == 'workspace':
                import workspaces
                workspaces.parse_layout(self)
            else:
                declarations[self.cur.s]()
        while self.cur.s != '<eof>':
            effectful = self.cur.s == 'internal'
            if effectful:
                self.take()
            internal = effectful or self.cur.s == 'fn'
            self.take('fn' if internal and not effectful else 'proc')
            name = self.name()
            self.unique(name)
            if internal and name.s in ('raw','code'):
                name.fail('E77','reserved intrinsic name')
            self.take('(')
            params = self.items(')', self.param)
            self.take('->')
            if self.workspaces:
                params = workspaces.bind(self, params, name)
            self.params = {param.s: ty for param, ty in params}
            self.aliases={}
            self.slices = {}
            self.slice_sites = {}
            result, self.returns = self.scalar()
            self.result = result
            self.fp = False
            self.compute = False
            self.write_fields = {}
            effects = []
            if effectful or not internal or self.cur.s == 'uses':
                self.take('uses')
                self.take('[')
                effects = self.items(']', self.effect)
                if self.fp or self.compute:
                    effects = [effect for effect in effects if effect[0].s not in ('fp','compute')]
                if self.groups:
                    effects = workspaces.effects(self.groups, effects)
            for param, ty in params:
                if ty.block and ty.writable and not any(
                    op.s == 'write' and obj.s == param.s for op, obj, _ in effects
                ):
                    param.fail('E94', 'an edit block needs write permission, use loan for read-only access')
            order = None
            if self.cur.s == 'ordered':
                self.take()
                self.take('[')
                order = tuple(self.items(']', self.name))
            posts, pres = [], []
            families = {}
            while self.cur.s in ('requires','ensures'):
                clause = self.take()
                before = clause.s == 'requires'
                if before and (not internal or posts):
                    clause.fail('E75','requires is allowed on internal functions before ensures')
                if 'result' in self.params or 'result' in self.constants or 'result' in self.groups:
                    clause.fail('E70', 'result is reserved in postconditions')
                self.in_post = True
                self.in_pre = before
                destination = pres if before else posts
                if self.cur.s == '[':
                    self.take()
                    prior = len(destination)
                    self.contract_list = True
                    self.items(']', lambda: self.contract_item(destination, families))
                    self.contract_list = False
                    if len(destination) == prior:
                        clause.fail('E70', 'empty postcondition list')
                else:
                    destination.append(self.expr())
                    self.take(';')
                self.in_post = False
            self.loops=[]
            self.retries=[]
            self.loop_labels = {}
            self.finishes = {}
            self.used_finishes = set()
            if internal and not effectful and self.cur.s == '=':
                token = self.take()
                body = (Node(token,'return',(self.expr(),)),)
                self.take(';')
            else:
                body = self.block()
            for key, (label, _) in self.finishes.items():
                if key not in self.used_finishes:
                    label.fail('E61', 'named finish must be used in the procedure')
            procs.append(Procedure(
                name, tuple(params), result, tuple(effects), body, order, self.returns,
                tuple(posts), internal, tuple(pres), tuple(self.loops),
                MappingProxyType(self.aliases.copy()), tuple(self.retries), MappingProxyType(families),
                MappingProxyType(self.loop_labels), self.fp, effectful, MappingProxyType(self.slices.copy()),
                tuple(self.groups.values()), MappingProxyType(self.write_fields.copy()), self.compute,
            ))
            self.groups.clear()
            if internal:
                self.functions.add(name.s)
        if not procs:
            self.cur.fail('E02', 'empty module')
        return procs

    def finish_definition(self):
        look, self.stream = tee(self.stream)
        name = next(look)
        if not IDENT.fullmatch(name.s) or next(look).s != '=':
            return False
        self.take('finish')
        name = self.name()
        self.unique(name)
        if name.s in self.params or name.s in self.finishes or name.s in self.loop_labels:
            name.fail('E11', 'duplicate or shadowed finish name')
        self.take('=')
        actions = self.finish_actions()
        for _, endpoint in actions:
            if endpoint.s not in self.params or self.params[endpoint.s].kind not in ('slot', 'receipt'):
                endpoint.fail('E20', 'expected a declared linear endpoint')
        self.finishes[name.s] = name, actions
        self.take(';')
        return True

    def finish_actions(self):
        def action():
            command = self.take()
            if command.s not in ('publish', 'cancel', 'consume', 'retain'):
                command.fail('E61', 'expected publish, cancel, consume or retain')
            return command, self.name()

        self.take('[')
        return tuple(self.items(']', action))

    def block(self, depth=0):
        if depth >= MAX_DEPTH:
            self.cur.fail('E90', 'block nesting limit exceeded')
        self.take('{')
        body = []
        while self.cur.s != '}':
            if depth == 0 and self.cur.s == 'finish' and self.finish_definition():
                continue
            body.append(self.statement(depth + 1))
        self.take('}')
        return tuple(body)

    def failure(self, depth):
        if self.cur.s in ('return', 'cancel', 'publish', 'consume', 'retain', 'finish'):
            return (self.statement(depth),)
        return self.block(depth)

    def loop(self, token, depth):
        index=self.variable()
        second = None
        if self.cur.s == ',':
            self.take()
            second = self.variable()
        self.take('in')
        if self.cur.s in ('chunks', 'chunks_mut') or second is not None:
            return self.chunks(token, depth, index, second)
        start=self.nat()
        self.take('..')
        end=self.expr()
        dynamic=self.cur.s=='limit'
        if dynamic:
            self.take()
            stop=self.nat()
        elif end.op=='lit':
            stop=end.args[0]
            if end.loop is not None:
                self.static_indices.add(end.loop)
        elif end.op == 'const' and end.args[0].width == 1:
            end.t.fail('E55', 'a boolean constant is not a loop bound')
        elif end.op=='const' and end.args[0].unsigned:
            stop=end.args[0].value
        else:
            token.fail('E80','dynamic upper bound requires limit N')
        if self.cur.s == 'invariant':
            return self.induction(token, depth, index, start, stop, end if dynamic else None)
        if stop<start or stop-start>256:
            token.fail('E80','expected an ordered range of at most 256 iterations')
        count=stop-start
        self.loop_budget-=max(1,count)
        if self.loop_budget<0 or len(self.indices)+self.retry_depth+self.walk_depth>=8:
            token.fail('E81','loop expansion exceeds depth 8 or 4096 iterations')
        self.loops.append((token.line,index.s,start,stop,dynamic))
        # Replay the original token stream, preserving source locations.
        # A zero-trip loop gets one discarded body for static checking.
        marker, saved = self.cur,self.stream
        limit=Token(f'$limit{len(self.indices)}',token.line,token.col)
        iterations=[]
        stages=self.stage_count
        for i in range(start, start+max(count,1)):
            self.cur=marker
            self.stream,saved=tee(saved)
            self.indices[index.s]=i
            body=self.block(depth)
            del self.indices[index.s]
            iteration=Node(token,'scope',(None,body,not count))
            if dynamic and count:
                test=Node(Token('>',token.line,token.col),'>',(Node(limit,'name'),Node(token,'lit',(i,))))
                iteration=Node(token,'if',(test,(iteration,),()))
            iterations.append(iteration)
        barrier = 'stage' if self.stage_count != stages else (
            'static-index' if index.s in self.static_indices else None)
        self.static_indices.discard(index.s)
        prefix=[]
        if dynamic:
            prefix.append(Node(token,'let',(limit,end,None)))
            if self.cur.s=='else':
                self.take()
                test=Node(Token('<=',token.line,token.col),'<=',(Node(limit,'name'),Node(token,'lit',(stop,))))
                prefix.append(Node(token,'guard',(test,self.failure(depth))))
            else:
                prefix.append(Node(token,'limit',(limit,stop)))
        return Node(token,'scope',(index,(*prefix, *iterations),False),
                    LoopSite(start,stop,dynamic,barrier))

    def induction(self, token, depth, index, start, stop, end):
        maximum = COMPUTE_LIMIT if self.compute else MAX_WALK
        if start != 0 or not 0 <= stop <= maximum:
            token.fail('E80', f'an invariant needs a zero-based range with limit at most {maximum}, got {start}..{stop}')
        if self.walk_depth + self.retry_depth + len(self.indices) >= 8:
            token.fail('E81', 'loop nesting exceeds 8')
        marker = self.take('invariant')
        if index.s == 'result':
            index.fail('E11', 'result cannot be the induction variable')
        self.take('[')
        self.in_post, self.in_pre = True, False
        self.induction_limit = index.s, stop
        clauses = tuple(self.items(']', self.expr))
        self.induction_limit = None
        self.in_post = False
        if not clauses:
            marker.fail('E70', 'empty loop invariant')
        self.loops.append((token.line,index.s,0,stop,end is not None))
        self.walk_depth += 1
        body = self.block(depth)
        self.walk_depth -= 1
        prefix = []
        limit = None
        if end is not None:
            # Freeze the length before any body effect. The optional refusal
            # executes before the base obligation on the accepted path.
            limit = replace(token,s=f'$bound{self.walk_depth}')
            prefix.append(Node(token,'let',(limit,end,None)))
            if self.cur.s == 'else':
                self.take()
                test = Node(replace(token,s='<='),'<=',(Node(limit,'name'),Node(token,'lit',(stop,))))
                prefix.append(Node(token,'guard',(test,self.failure(depth))))
            else:
                prefix.append(Node(token,'limit',(limit,stop)))
        loop = Node(token,'walk',(index,stop,body,limit,clauses))
        return Node(token,'scope',(None,(*prefix,loop),False))

    def chunks(self, token, depth, first, second):
        iterator = self.take()
        if iterator.s not in ('chunks', 'chunks_mut'):
            iterator.fail('E80', 'expected chunks or chunks_mut')
        if self.walk_depth + self.retry_depth + len(self.indices) >= 8:
            token.fail('E81', 'loop nesting exceeds 8')
        self.take('(')
        source = self.expr()
        self.take(',')
        length = self.expr()
        self.take(')')
        index = first if second else replace(token, s=f'$walk{self.walk_depth}')
        name = second or first
        at = replace(iterator, s='slice_mut' if iterator.s == 'chunks_mut' else 'slice')
        self.declare_slice(at,name,source,length)
        root, view = self.slices[name.s]
        parent = self.params[root]
        if not parent.buffer:
            source.t.fail('E94', 'chunks needs a buffer')
        count, tail = divmod(parent.size, view.size)
        maximum = COMPUTE_LIMIT if self.compute else MAX_WALK
        if tail or not 1 <= count <= maximum:
            iterator.fail('E80', f'expected 1..{maximum} complete chunks without a tail, got {count} and {tail} remaining')
        size = Node(length.t,'lit',(view.size,))
        offset = Node(replace(at, s='*'), '*', (Node(index,'name'), size))
        part = Node(at, 'slice', (source.t, name, offset, None))
        self.loops.append((token.line,index.s,0,count,False))
        self.walk_depth += 1
        body = self.block(depth)
        self.walk_depth -= 1
        return Node(token, 'walk', (index, count, (part, *body), None, ()))

    def retry(self, token, depth):
        if self.retry_depth + self.walk_depth + len(self.indices) >= 8:
            token.fail('E81', 'loop nesting exceeds 8')
        self.retry_depth += 1
        limit = None
        if self.cur.s == 'limit':
            self.take()
            limit = self.nat()
        marker, saved = self.cur, self.stream
        # Keep each test next to the body whose locals it can inspect.
        # No synthetic scalar or replay of the condition on either edge.
        attempts = []
        stages=self.stage_count
        while True:
            self.cur = marker
            self.stream, saved = tee(saved)
            step = self.block(depth)
            test = self.take('when')
            condition = self.expr(condition=True)
            attempts.append((step, test, condition))
            if len(attempts) == 1:
                if self.cur.s == 'limit' and limit is None:
                    self.take()
                    limit = self.nat()
                if limit is None or not 1 <= limit <= 256:
                    token.fail('E99', 'do needs one limit in 1..256')
                self.loop_budget -= limit
                if self.loop_budget < 0:
                    token.fail('E81', 'loop expansion exceeds 4096 iterations')
                continuation = (self.cur, self.stream)
            if len(attempts) >= limit:
                break
        self.cur, self.stream = continuation
        self.retry_depth -= 1
        self.retries.append((token.line, limit))
        if self.cur.s != 'exhausted':
            self.cur.fail('E99', 'expected exhausted with a terminating failure path')
        failed = self.take()
        site=LoopSite(0,limit,False,'stage' if self.stage_count!=stages else None)
        return Node(token, 'retry', (tuple(attempts), failed, self.failure(depth)),site)

    def alias(self,source,dest):
        root=self.aliases.get(source.s,source.s)
        ty=self.params.get(root)
        if not ty or ty.kind not in ('view','slot','receipt'):
            source.fail('E94','expected an object, slot or receipt')
        if dest.s in self.params and self.aliases.get(dest.s)!=root:
            dest.fail('E11','resource binding shadows a different name')
        self.aliases[dest.s]=root
        self.params[dest.s]=ty

    def declare_slice(self, at, dest, source, length):
        if source.op != 'name':
            at.fail('E77', 'expected a source, an offset and a constant length')
        token = source.t
        root = self.aliases.get(token.s, token.s)
        ty = self.params.get(root)
        if not ty or ty.kind != 'view' or ty.record and not ty.block:
            token.fail('E94', 'slice needs an array or a block of records')
        if length.op == 'lit' and not length.loop:
            count, = length.args
        elif length.op == 'const' and length.args[0].unsigned:
            count = length.args[0].value
        else:
            length.t.fail('E04', 'slice length must be a constant')
        if not 1 <= count <= min(64, ty.size):
            length.t.fail('E04', 'slice length must fit the source and be in 1..64')
        mode = 'edit' if at.s == 'slice_mut' else 'loan'
        view = replace(ty, size=count, mode=mode, buffer=False)
        if dest.s in self.params and (
            self.slices.get(dest.s) != (root, view) or self.slice_sites[dest.s] != dest
        ):
            dest.fail('E11', 'conflicting slice name')
        self.slices[dest.s] = root, view
        self.slice_sites[dest.s] = dest
        self.params[dest.s] = view

    def slice_binding(self, expr, dest, depth):
        if len(expr.args) != 3:
            expr.t.fail('E77', 'expected a source, an offset and a constant length')
        source, offset, length = expr.args
        self.declare_slice(expr.t,dest,source,length)
        if self.cur.s == 'else':
            self.take()
            failure = self.failure(depth)
        else:
            self.take(';')
            failure = None
        return Node(expr.t, 'slice', (source.t, dest, offset, failure))

    def statement(self, depth):
        if depth > MAX_DEPTH:
            self.cur.fail('E90', 'block nesting limit exceeded')
        t = self.take()
        if self.cur.s == ':' and IDENT.fullmatch(t.s) and t.s not in KEYS:
            self.take(':')
            if self.cur.s not in ('for', 'do'):
                self.cur.fail('E80', 'a loop label must precede for or do')
            self.unique(t)
            if (
                t.s in self.params
                or t.s in self.finishes
                or self.loop_labels.setdefault(t.s, self.cur) != self.cur
            ):
                t.fail('E11', 'duplicate or shadowed loop label')
            t = self.take()
            if t.s == 'do' and self.cur.s not in ('{', 'limit'):
                self.cur.fail('E80', 'expected retry loop after label')
        op = t.s
        store_index = None
        if op == 'do' and self.cur.s in ('{', 'limit'):
            return self.retry(t, depth)
        if op in ('loan', 'edit') and IDENT.fullmatch(self.cur.s):
            source = self.name()
            self.take('as')
            dest=self.variable()
            self.alias(source,dest)
            return Node(t,'borrow',(source,dest,self.block(depth)))
        if op=='drop' and IDENT.fullmatch(self.cur.s):
            name=self.name()
            self.take(';')
            return Node(t,'drop',(name,))
        if op=='when' and self.cur.s in ('(','{'):
            from choices import choice
            return choice(self,t,False,depth)
        if op=='for':
            return self.loop(t, depth)
        if op == 'let':
            name = self.variable()
            if name.s=='mut' and IDENT.fullmatch(self.cur.s):
                op='var'
                name=self.variable()
            annotation = None
            if self.cur.s == ':':
                self.take(':')
                width, domain = self.scalar()
                annotation = domain or width
            self.take('=')
            if self.cur.s=='move':
                move=self.take()
                if op=='var' or annotation:
                    name.fail('E94','a move takes a fresh unannotated binding')
                source=self.name()
                self.alias(source,name)
                self.take(';')
                return Node(move,'move',(source,name))
            if self.cur.s in CHECKED:
                fn = self.take()
                if op=='var':
                    fn.fail('E82','bind a checked result before using it as a mutable local')
                self.take('(')
                a = self.expr()
                self.take(',')
                b = self.expr()
                self.take(')')
                self.take('else')
                return Node(fn, 'checked', (name, a, b, self.failure(depth), annotation))
            value = self.expr()
            if (value.op == 'call' and value.t.s in ('slice', 'slice_mut')
                    and (self.cur.s == 'else' or value.t.s not in self.functions)):
                if op == 'var' or annotation:
                    name.fail('E94', 'a slice needs a fresh immutable binding')
                return self.slice_binding(value, name, depth)
            if self.cur.s == 'else' and value.op == 'call' and value.t.s == 'fit':
                if op == 'var':
                    value.t.fail('E82', 'bind a checked result before using it as a mutable local')
                if len(value.args) != 1:
                    value.t.fail('E02', 'fit needs one operand')
                if not annotation or annotation == 1 or (isinstance(annotation, Domain) and not sm.signed(annotation)):
                    value.t.fail('E19', 'fit needs an explicit integer result type')
                key = annotation.name.s if isinstance(annotation, Domain) else f'u{annotation}'
                self.take('else')
                return Node(value.t, 'fit', (name, value.args[0], key, self.failure(depth)))
            # Keep existing variables and functions named div_checked or
            # rem_checked usable. Only the explicit failure edge is new.
            if (self.cur.s == 'else' and value.op == 'call'
                    and value.t.s in ('div_checked', 'rem_checked')):
                if op == 'var':
                    value.t.fail('E82', 'bind a checked result before using it as a mutable local')
                if len(value.args) != 2:
                    value.t.fail('E02', 'checked division needs two operands')
                self.take('else')
                return Node(value.t, 'checked', (name, *value.args, self.failure(depth), annotation))
            args = (name, value, annotation)
        elif op == 'guard':
            cond = self.expr(condition=True)
            self.take('else')
            return Node(t, op, (cond, self.failure(depth)))
        elif op == 'if':
            cond = self.expr(condition=True)
            yes = self.block(depth)
            no=()
            if self.cur.s=='else':
                self.take()
                no=(self.statement(depth + 1),) if self.cur.s=='if' else self.block(depth)
            return Node(t, op, (cond, yes, no))
        elif op in ('stage','store') or (op in self.params and op!='finish' and self.cur.s in ('.','[')):
            if op in ('stage','store'):
                slot=self.name()
            else:
                slot, op = t, 'store'
            member = self.cur.s == '.'
            block = False
            row_name = None
            if member:
                i = self.member(slot)
            else:
                block = self.indexed(slot, allow_block=op == 'store')
                if (op == 'store' and slot.s in self.params and self.params[slot.s].buffer
                        and IDENT.fullmatch(self.cur.s) and self.cur.s not in self.constants
                        and self.cur.s not in self.indices):
                    # A named SSA word is stable across both sides of +=.
                    # Bind computed offsets explicitly, including acquire.
                    row_name = Node(self.name(), 'name')
                    i = 0
                elif op == 'store':
                    i, store_index = self.static_subscript()
                else:
                    i = self.nat()
                self.take(']')
                if block:
                    if self.cur.s != '.':
                        slot.fail('E51', 'a block store needs an indexed record and a field')
                    column = self.member(slot, block=True)
                    ty = self.params[slot.s]
                    if i >= ty.size:
                        t.fail('E24', 'store outside record block')
                    row = i
                    i = row * len(ty.record.fields) + column
            if op == 'stage':
                self.stage_count += 1
            update = None
            if op == 'store' and self.cur.s in ('+', '-', '*', '/', '%', '+%', '-%', '*%', '&', '|', '^', '<<', '>>'):
                update = self.take()
            self.take('=')
            rhs = self.expr()
            if update:
                if member:
                    lhs = Node(slot, 'member', (i,))
                elif block:
                    lhs = Node(slot, 'row_field', (row_name or Node(slot, 'lit', (row,), store_index), column))
                else:
                    lhs = Node(slot, 'index', (row_name or Node(slot, 'lit', (i,), store_index),))
                rhs = Node(update, update.s, (lhs, rhs))
            args = (slot, i, rhs, row_name) if row_name else (slot, i, rhs)
        elif op in ('publish', 'cancel', 'consume', 'retain'):
            slot = self.name()
            self.take('->')
            args = (slot, self.expr())
        elif op == 'finish':
            if self.cur.s == '[':
                actions = self.finish_actions()
            else:
                alias = self.name()
                if alias.s not in self.finishes:
                    alias.fail('E61', 'unknown named finish')
                _, actions = self.finishes[alias.s]
                self.used_finishes.add(alias.s)
                self.finish_words += len(actions)
                if self.finish_words > 131072:
                    alias.fail('E81', 'named finish expansion exceeds 131072 actions')
            self.take('->')
            args = (actions, self.expr())
        elif op == 'return':
            args = (self.expr(),)
        elif IDENT.fullmatch(op) and self.cur.s in ('=','+','-','*','/','%','+%','-%','*%','&','|','^','<<','>>'):
            update=self.take() if self.cur.s!='=' else None
            self.take('=')
            value=self.expr()
            if update:
                value=Node(update,update.s,(Node(t,'name'),value))
            args=(t,value)
            op='assign'
        else:
            t.fail('E02', f'unexpected statement {op!r}')
        self.take(';')
        return Node(t, op, args, store_index)

    def wire_expr(self, layout, depth):
        wire = self.wires.get(layout.s)
        if wire is None:
            layout.fail('E44', f'unknown wire layout {layout.s}')
        self.take('.')
        op = self.name()
        self.take('(')
        if op.s != 'pack':
            field = wire.field(op)
            base = self.expr(depth=depth)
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
            return field, self.expr(depth=depth)

        # Keep source order even when arguments arrive in a different order than the fields.
        values = self.items(')', assignment, trailing=False)
        if pending:
            op.fail('E45', f'missing values for {layout.s}: {", ".join(sorted(pending))}')
        return Node(op, 'pack', (wire, tuple(values)))

    def expr(self, prec=None, *, depth=0, condition=True):
        if depth >= MAX_DEPTH:
            self.cur.fail('E90', 'expression nesting limit exceeded')
        child = depth + 1
        ops = POST_OPS if self.in_post else OPS
        if prec is None:
            prec = -2 if self.in_post else -1
        t = self.cur
        if self.in_post and not self.expanding_family and self.family_start():
            n = self.prefix(child)
        elif t.s=='&':
            if self.in_post:
                t.fail('E70','contracts cannot create borrows')
            self.take()
            name = self.name()
            # Keep &mut valid as a shared borrow of an existing object named mut.
            mutable = name.s == 'mut' and IDENT.fullmatch(self.cur.s)
            if mutable:
                name = self.name()
            operands = (name,)
            if self.cur.s == '[':
                self.take('[')
                operands += (self.expr(depth=child),)
                self.take(']')
            n = Node(t, 'edit_ref' if mutable else 'reference', operands)
        elif t.s == '-':
            self.take()
            if self.cur.s[0].isdigit() and decimal(self.cur):
                n = Node(t, 'real', ('-' + self.take().s,))
            elif self.cur.s[0].isdigit():
                n = Node(t, 'lit', (-number(self.take()),))
            else:
                n = Node(t, 'neg', (self.expr(8, depth=child),))
        elif t.s in BOOLEAN:
            self.take()
            n = Node(t, 'const', (Constant(t, 1, BOOLEAN[t.s]),))
        elif t.s == '!':
            self.take()
            n = Node(t, '!', (self.expr(8, depth=child),))
        elif t.s == '(':
            self.take()
            n = self.expr(depth=child)
            self.take(')')
        elif t.s[0].isdigit():
            n = Node(t, 'real', (self.take().s,)) if decimal(t) else Node(t, 'lit', (number(self.take()),))
        elif t.s == 'bits':
            self.take()
            self.take('(')
            base = self.expr(depth=child)
            self.take(',')
            start = self.nat()
            self.take(',')
            length = self.nat()
            self.take(')')
            n = Node(t, 'bits', (base, start, length))
        elif t.s == 'acquire':
            self.take()
            self.take('(')
            n = Node(t, 'acquire', (self.name(),))
            self.take(')')
        else:
            if t.s in ('u32', 'u64'):
                name = self.take()
                if self.cur.s != '(':
                    t.fail('E03', 'expected non-reserved identifier')
            else:
                name = self.name()
            if name.s=='when' and self.cur.s in ('(','{'):
                if self.in_post:
                    name.fail('E70','when is executable syntax')
                from choices import choice
                n=choice(self,name,True,depth)
            elif name.s in self.indices:
                n=Node(name,'lit',(self.indices[name.s],),None if self.in_post else name.s)
            elif self.in_post and name.s == 'result':
                if self.in_pre:
                    name.fail('E75','result is unavailable before the call')
                n = Node(name, 'result')
            elif self.in_post and name.s in ('reads', 'observed', 'before') and self.cur.s == '(':
                if self.in_pre:
                    name.fail('E75', 'acquire history is unavailable before the call')
                self.take('(')
                signal = self.name()
                args = (signal,)
                if name.s != 'reads':
                    self.take(',')
                    args += (self.expr(depth=child),)
                if name.s == 'before':
                    self.take(',')
                    other = self.name()
                    self.take(',')
                    args += (other, self.expr(depth=child))
                self.take(')')
                n = Node(name, name.s, args)
            elif self.in_post and name.s == 'unwritten' and self.cur.s == '(':
                if self.in_pre:
                    name.fail('E75', 'write history is unavailable before the call')
                self.take('(')
                arg = self.name()
                if arg.s in self.groups:
                    import workspaces
                    n = workspaces.untouched(self.groups[arg.s], name, arg)
                else:
                    n = Node(name, 'unwritten', (arg,))
                self.take(')')
            elif self.in_post and name.s in OUTCOMES and self.cur.s == '(':
                self.take()
                n = Node(name, 'outcome', (self.name(),))
                self.take(')')
            elif self.in_post and name.s=='old' and self.cur.s=='(':
                self.take()
                arg=self.expr(depth=child)
                self.take(')')
                if arg.op not in ('member', 'index', 'row_field'):
                    name.fail('E70','old() expects a memory field or cell')
                n=Node(name,'old',(arg,))
            elif (
                self.cur.s == '('
                and name.s in casts.NAMES
                and name.s not in self.domains
                and (self.in_post or name.s not in self.functions)
            ):
                self.take()
                n = Node(name, 'to_int', (self.expr(depth=child), casts.NAMES[name.s]))
                self.take(')')
            elif self.in_post and self.cur.s == '(' and name.s in casts.TESTS:
                self.take()
                n = Node(name, name.s, (self.expr(depth=child),))
                self.take(')')
            elif (self.in_post and name.s == 'equal_or_both_nan' and self.cur.s == '('
                  and name.s not in self.domains):
                if not self.fp:
                    name.fail('E18', 'equal_or_both_nan needs uses [fp]')
                self.take('(')
                left = self.expr(depth=child)
                self.take(',')
                right = self.expr(depth=child)
                self.take(')')
                n = Node(name, name.s, (left, right))
            elif self.fp and self.cur.s == '(' and (name.s in fm.FUNCTIONS or name.s in FLOATS):
                self.take()
                operand = self.expr(depth=child)
                self.take(')')
                n = (Node(name, 'to_float', (operand, FLOATS[name.s])) if name.s in FLOATS
                     else Node(name, name.s, (operand,)))
            elif name.s in ('code','raw') and self.cur.s == '(':
                self.take()
                n = Node(name, name.s, (self.expr(depth=child),))
                self.take(')')
            elif name.s in self.constants:
                n = Node(name, 'const', (self.constants[name.s],))
            elif name.s in self.domains and self.cur.s=='(':
                self.take()
                domain=self.domains[name.s]
                if not domain.value_class:
                    name.fail('E91','only value classes have numeric constructors')
                n=Node(name,'wrap',(self.expr(depth=child),domain))
                self.take(')')
            elif name.s in self.domains and self.cur.s == '.':
                n = Node(name, 'const', (self.variant(name),))
            elif self.cur.s == '.' and self.has_values and name.s not in self.wires and (
                    name.s not in self.params or not self.params[name.s].record):
                n=Node(name,'name')
            elif self.cur.s == '.' and name.s in self.params and name.s not in self.wires:
                n = Node(name, 'member', (self.member(name),))
            elif self.cur.s == '.':
                n = self.wire_expr(name, child)
            elif self.cur.s == '[':
                block = self.indexed(name, allow_block=True)
                if self.in_post and self.cur.s in self.indices:
                    source = self.cur
                    value, _ = self.static_subscript()
                    sub = Node(source, 'lit', (value,))
                else:
                    sub = self.expr(depth=child)
                self.take(']')
                if block:
                    if self.cur.s != '.':
                        name.fail('E51', 'a block read needs an indexed record and a field')
                    n = Node(name, 'row_field', (sub, self.member(name, block=True)))
                else:
                    n = Node(name, 'index', (sub,))
            elif self.cur.s == '(':
                if self.in_post:
                    name.fail('E70','contracts cannot call executable functions')
                self.take()
                arguments = self.items(')', lambda: self.expr(depth=child))
                if name.s in self.group_signatures:
                    import workspaces
                    arguments = workspaces.arguments(self, name, arguments)
                if name.s not in ('slice', 'slice_mut') or name.s in self.functions:
                    for j, argument in enumerate(arguments):
                        if argument.op == 'name' and argument.t.s in self.slices:
                            ty = self.slices[argument.t.s][1]
                            mode = 'edit_ref' if ty.writable else 'reference'
                            arguments[j] = Node(argument.t, mode, (argument.t,))
                n = Node(name, 'call', tuple(arguments))
            else:
                n = Node(name, 'name')
        if self.has_values and self.cur.s=='.':
            self.take()
            field=self.name()
            n=Node(field,'unbox',(n,))
        # A following 'in' can also begin the next when pattern. Do not
        # consume such a token at the end of an ordinary arm expression.
        while ops.get(self.cur.s, -3) >= prec or (
            prec <= 1 and self.cur.s in ('is', '!', 'in')
            and (condition or self.cur.line == t.line)
        ):
            op = self.take()
            if op.s == 'in' or (op.s == '!' and self.cur.s == 'in'):
                if op.s == '!':
                    self.take('in')
                lo, hi = self.interval_bounds(op)
                n = Node(op, '!in' if op.s == '!' else 'in', (n, lo, hi))
                continue
            if op.s in ('is','!'):
                if op.s=='!':
                    self.take('is')
                ty=self.name()
                domain=self.domains.get(ty.s)
                if not domain or domain.address:
                    ty.fail('E93','is expects a value class, enum or error domain')
                n=Node(op,'!is' if op.s=='!' else 'is',(n,domain))
                continue
            if op.s in ('&&', '||') and self.cur.s in (
                ';', ')', ']', ',', '{', '}', '->', 'else', '&&', '||', '<eof>'
            ):
                op.fail('E02', f'missing operand after {op.s}',
                        hint=f'Add a boolean expression after {op.s}, for example ready != 0.')
            right = self.expr(ops[op.s] + int(op.s != '=>'), depth=child, condition=condition)
            if not self.in_post and op.s in ('&&', '||'):
                # The RHS is the selected arm. Retain the original token so
                # control positions can branch on each operand directly.
                short = int(op.s == '||')
                flag = Node(op, 'const', (Constant(op, 1, short),))
                n = Node(op, 'select', (n, flag, right) if short else (n, right, flag))
            else:
                n = Node(op, op.s, (n, right))
        return n


def constant_value(node, width, domain=None, *, depth=0):
    """Closed, left-to-right expression over already declared constants."""
    t, op, args = node.t, node.op, node.args
    if depth >= MAX_DEPTH:
        t.fail('E90', 'constant expression nesting limit exceeded')
    mask = (1 << width) - 1
    if op=='wrap' and domain and domain==args[1]:
        value=constant_value(args[0],width,depth=depth + 1)
        if not domain.accepts(value):
            t.fail('E91',f'{domain.name.s} requires {domain.low}..{domain.high}')
        return value
    if not domain and op=='unbox' and args[0].op=='const':
        c,=args[0].args
        if not c.domain or not c.domain.value_class or c.domain.member!=t.s:
            t.fail('E91','unknown underlying value')
        if c.width!=width:
            t.fail('E12','value class width mismatch')
        return c.value
    if op == 'const':
        value, = args
        if value.domain != domain:
            t.fail('E55', 'constant belongs to a different domain')
        if value.width != width:
            t.fail('E12', 'constant width mismatch')
        return value.value
    if width == 1:
        if op == 'select' and t.s in ('&&', '||'):
            a, b, c = (constant_value(x, 1, depth=depth + 1) for x in args)
            return b if a else c
        if op == '!':
            return 1 - constant_value(args[0], 1, depth=depth + 1)
        if op in ('==', '!='):
            a, b = (constant_value(x, 1, depth=depth + 1) for x in args)
            return int((a == b) == (op == '=='))
        t.fail('E53', 'expected a boolean constant')
    if fm.real(domain):
        if op in ('lit', 'real'):
            try:
                if op == 'lit':
                    return fm.literal_integer(args[0], width, negative_zero=t.s == '-' and not args[0])
                return fm.decimal(args[0], width)
            except ValueError as ex:
                t.fail('E10', str(ex))
        if op not in ('+', '-', '*', '/', 'neg'):
            t.fail('E53', 'expected a closed floating expression')
        operands = [constant_value(x, width, domain, depth=depth + 1) for x in args]
        result = fm.evaluate(op, width, *operands)
        if not fm.evaluate('is_finite', width, result):
            t.fail('E18', 'a named floating constant must be finite')
        return result
    if sm.signed(domain):
        if op == 'lit':
            if not domain.accepts(args[0]):
                t.fail('E10', f'literal outside i{width}')
            return args[0]
        if op == 'neg':
            x = constant_value(args[0], width, domain, depth=depth + 1)
            if x == domain.low:
                t.fail('E16', 'negation of the minimum signed value')
            return -x
        if op not in ('+', '-', '*', '/', '%', '+%', '-%', '*%', '<<', '>>', '|', '&', '^'):
            t.fail('E53', 'expected a closed signed expression')
        a, b = (constant_value(x, width, domain, depth=depth + 1) for x in args)
        try:
            return sm.evaluate(op, a, b, width)
        except ArithmeticError as error:
            code = 'E15' if op in ('<<', '>>') else 'E17' if op in ('/', '%') and not b else 'E16'
            t.fail(code, str(error))
    if domain:
        t.fail('E55', f'expected a member of {domain.name.s}')
    if op == 'lit':
        if t.s == '-' or not 0 <= args[0] <= mask:
            t.fail('E10', f'constant exceeds u{width}')
        return args[0]
    if op == 'code' and args[0].op == 'const' and args[0].args[0].domain and not args[0].args[0].domain.value_class:
        tag = args[0].args[0]
        if sm.signed(tag.domain) or fm.real(tag.domain):
            t.fail('E55', 'code() expects an enum or error value')
        if tag.width != width:
            t.fail('E12', 'code width mismatch')
        return tag.value
    if op not in ('+', '-', '*', '/', '%', '+%', '-%', '*%', '<<', '>>', '|', '&', '^'):
        t.fail('E53', 'expected a closed integer constant expression')
    a, b = (constant_value(x, width, depth=depth + 1) for x in args)
    if op in ('<<', '>>') and b >= width:
        t.fail('E15', 'constant shift outside word')
    if op in ('/', '%') and not b:
        t.fail('E17', 'zero divisor in constant expression')
    import operator
    fn = {'+':operator.add, '-':operator.sub, '*':operator.mul, '<<':operator.lshift,
          '>>':operator.rshift, '|':operator.or_, '&':operator.and_, '^':operator.xor}
    fn.update({'/': operator.floordiv, '%': operator.mod})
    n = fn[WRAPPING.get(op, op)](a, b)
    if op in WRAPPING or op == '<<':
        return n & mask
    if not 0 <= n <= mask:
        t.fail('E16', f'constant expression overflows u{width}')
    return n
