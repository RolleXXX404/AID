"""Resolve a closed set of module blocks over lexer tokens. No file discovery.

The flat core receives distinct identifiers and original token locations. Member
and variant names belong to their record/domain, not the surrounding namespace.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, replace
from types import MappingProxyType
from syntax import FLOATS, IDENT, KEYS, NUMBERS, Token, Note
from floatmath import FUNCTIONS as FP_FUNCTIONS
from casts import TESTS as FIT_PREDICATES

ITEMS = {'fn', 'proc', 'record', 'struct', 'workspace', 'wire', 'value', 'const', 'enum', 'address', 'error'}
TYPES = {'record', 'struct', 'workspace', 'value', 'enum', 'address', 'error'}
RESERVED = KEYS | set(
    'module pub use as fn when in is val class ordered requires ensures for limit mut own loan edit move finish consume retain raw code layout at size align published cancelled consumed retained'.split()
)
PREFIX = 'aidm_'
PRECISION_CONFLICTS = (
    set(NUMBERS) | FP_FUNCTIONS | FIT_PREDICATES
    | {'fp', 'fit', 'old', 'result', 'all', 'reads', 'observed', 'before', 'unwritten'}
)


def encode(path):
    return PREFIX + '_'.join(f'{len(word)}_{word}' for word in path)


def identifier(token):
    if not IDENT.fullmatch(token.s) or token.s in RESERVED:
        token.fail('E84', 'expected a module identifier')
    return token.s


@dataclass(frozen=True, slots=True)
class Symbol:
    token: Token
    path: tuple[str, ...]
    kind: str
    public: bool

    @property
    def key(self):
        return encode(self.path) if len(self.path) > 1 else self.token.s

    @property
    def qualified(self):
        return '::'.join(self.path)


@dataclass(frozen=True, slots=True)
class Package:
    tokens: tuple[Token, ...]
    symbols: Mapping[str, Symbol]
    scopes: tuple[str, ...]

    def resolve(self, name):
        return next((s.key for s in self.symbols.values() if s.qualified == name), name)

    def external(self, name):
        return self.symbols[name].qualified if name in self.symbols else name

    def visible(self, name):
        return name not in self.symbols or self.symbols[name].public

    def flatten(self):
        # A newline can separate when arms even without punctuation.
        parts = []
        previous = None
        for token in self.tokens[:-1]:
            if previous is not None:
                parts.append(' ' if previous == token.line else '\n')
            parts.append(token.s)
            previous = token.line
        return ''.join(parts) + '\n'

    def display(self, text):
        return IDENT.sub(lambda match: self.external(match[0]), text)

    def explain(self, error):
        error.message = self.display(error.message)
        error.notes = tuple(replace(n, message=self.display(n.message)) for n in error.notes)
        if hasattr(error, 'counterexample') and 'callee' in error.counterexample:
            error.counterexample['callee'] = self.external(error.counterexample['callee'])
        if hasattr(error, 'proof'):
            for key in ('procedure', 'callee'):
                if key in error.proof:
                    error.proof[key] = self.external(error.proof[key])
        error.args = (f'{error.token.line}:{error.token.col}: {error.code}: {error.message}',)


def parse_path(tokens, i):
    parts = [identifier(tokens[i])]
    i += 1
    while i < len(tokens) and tokens[i].s == '::':
        if i + 1 == len(tokens):
            tokens[i].fail('E84', 'missing name after ::')
        parts.append(identifier(tokens[i + 1]))
        i += 2
    return tuple(parts), i


def end_of_item(tokens, start):
    stack = []
    kind = tokens[start].s
    close = {'(': ')', '{': '}', '[': ']'}
    expression = False
    for i in range(start, len(tokens)):
        t = tokens[i]
        if t.s in close:
            stack.append(close[t.s])
        elif t.s in close.values():
            if not stack or stack.pop() != t.s:
                t.fail('E84', 'unbalanced module item')
            if not stack and t.s == '}' and not expression:
                return i + 1
        elif not stack:
            if t.s == '=' and kind == 'fn':
                expression = True
            if t.s == ';' and (kind not in ('fn', 'proc') or expression):
                return i + 1
    tokens[start].fail('E84', 'unterminated module item')


def link(tokens):
    eof = tokens[-1]
    declared = {}
    aliases = {}
    precisions = {}
    scopes = {}
    items = []
    uses = []
    for token in tokens:
        if token.s.startswith(PREFIX):
            token.fail('E89', 'aidm_ is reserved for module linkage')
    i = 0
    scope = ()
    root = False
    while i < len(tokens) - 1:
        t = tokens[i]
        if t.s == 'module':
            if root or scope:
                t.fail('E84', 'put module blocks before root items and use :: for nested paths')
            path, j = parse_path(tokens, i + 1)
            if tokens[j].s != '{':
                tokens[j].fail('E84', 'expected a module block')
            if path in scopes:
                t.fail('E84', 'duplicate module', notes=[Note(scopes[path], 'first declaration')])
            scopes[path] = t
            scope = path
            i = j + 1
            continue
        if t.s == '}' and scope:
            scope = ()
            i += 1
            continue
        root |= not scope
        if t.s == 'use':
            path, j = parse_path(tokens, i + 1)
            if len(path) < 2 and not (path[0] in FLOATS and tokens[j].s == 'as'):
                t.fail('E85', 'use expects a qualified item')
            alias = tokens[j - 1]
            if tokens[j].s == 'as':
                alias = tokens[j + 1]
                identifier(alias)
                j += 2
            if tokens[j].s != ';':
                tokens[j].fail('E84', 'expected ; after use')
            uses.append((scope, tokens[i + 1], path, alias))
            i = j + 1
            continue
        public = not scope or t.s == 'pub'
        if t.s == 'pub':
            i += 1
            t = tokens[i]
        start = i
        effectful = t.s == 'internal'
        if effectful:
            i += 1
            t = tokens[i]
            if t.s != 'proc':
                t.fail('E84', 'expected proc after internal')
        if t.s not in ITEMS:
            t.fail('E84', 'expected a declaration in module')
        if scope and t.s == 'proc' and not public and not effectful:
            t.fail('E86', 'module entry points need pub proc, internal helpers use fn')
        j = i + 1 + int(t.s == 'value')
        if j >= len(tokens):
            t.fail('E84', 'missing declaration name')
        if t.s == 'value' and tokens[i + 1].s != 'class':
            tokens[i + 1].fail('E84', 'expected value class')
        key = tokens[j]
        name = identifier(key) if scope else key.s
        path = (*scope, name)
        if path in declared:
            key.fail(
                'E87',
                'duplicate name in namespace',
                notes=[Note(declared[path].token, 'first declaration')],
            )
        item = Symbol(key, path, 'fn' if effectful else t.s, public)
        declared[path] = item
        end = end_of_item(tokens, i)
        items.append((scope, item, tokens[start:end], j - start))
        i = end
    if scope:
        eof.fail('E84', 'missing } after module')

    def resolve(here, path, at):
        if path not in declared:
            at.fail('E85', f'unknown module item {"::".join(path)}')
        symbol = declared[path]
        if path[:-1] != here and not symbol.public:
            at.fail('E86', f'{symbol.qualified} is private', notes=[Note(symbol.token, 'declared here')])
        return symbol

    imports = {(*here, alias.s) for here, _, _, alias in uses}
    for here, token, path, alias in uses:
        target = resolve(here, path, token) if len(path) > 1 else None
        dest = (*here, alias.s)
        if dest in aliases or dest in declared or dest in precisions:
            alias.fail('E87', f'conflicting import {alias.s}')
        if target is not None:
            aliases[dest] = target
        else:
            real = FLOATS[path[0]].name.s
            if alias.s in PRECISION_CONFLICTS or (real,) in declared or any(
                (*here, spelling) in declared or (*here, spelling) in imports
                for spelling in (path[0], real)
            ):
                alias.fail('E87', 'conflicting floating type alias')
            precisions[dest] = real

    groups = [[], [], []]
    # Selecting a precision alone must not hoist helpers across an earlier
    # caller. Preserve the same order as in the direct, single-file parser.
    precision_only = bool(precisions) and all(not here for here, *_ in items)
    for here, item, body, definition in items:
        group = {'fn': 1, 'proc': 2}.get(item.kind, 0)
        out = groups[0 if precision_only else group]
        code = False
        brackets = 0
        locals_seen = set()
        k = 0
        while k < len(body):
            tok = body[k]
            word = tok.s
            previous = body[k - 1].s if k else ''
            following = body[k + 1].s if k + 1 < len(body) else ''
            brackets += (word == '[') - (word == ']')
            if not brackets and (word == '{' or (word == '=' and item.kind == 'fn')):
                code = True
            if (
                k < definition
                or previous == '.'
                or (not code and k > definition and item.kind in ('fn', 'proc')
                    and ((word in ('reads', 'observed', 'before', 'unwritten') and following == '(')
                         or (word == 'all' and following != 'is' and IDENT.fullmatch(following)
                             and k + 2 < len(body) and body[k + 2].s == 'in')))
                or (item.kind in ('struct', 'record', 'workspace', 'wire', 'value') and following == ':')
                or (item.kind in ('enum', 'error') and following == '=')
                or (previous in ('(', ',') and following == '=')
            ):
                out.append(tok)
                k += 1
                continue
            if following == '::':
                path, k = parse_path(body, k)
                symbol = resolve(here, path, tok)
                tok = body[k - 1]
            else:
                k += 1
                path = (*here, word)
                if path in precisions:
                    # Preserve field and variant names above. An alias cannot
                    # accidentally turn a value reference into a builtin name.
                    if not (
                        previous == ':'
                        or (previous == '->' and not code and not brackets)
                        or (previous == '<' and k >= 3 and body[k-3].s in ('view','buffer'))
                        or following == '('
                    ):
                        tok.fail('E87', 'expected a floating type or conversion')
                    out.append(replace(tok, s=precisions[path], spelling=word))
                    continue
                symbol = declared.get(path) or aliases.get(path)
                if not code and previous == 'all' and following == 'in' and symbol:
                    tok.fail('E87', f'{word} shadows an item or import')
                binding = (
                    following == ':' or previous in ('let', 'mut', 'val', 'for', 'as')
                    or (previous=='finish' and following=='=')
                ) and tok != item.token
                if binding:
                    if symbol and word not in RESERVED:
                        tok.fail('E87', f'{word} shadows an item or import')
                    locals_seen.add(word)
                if (
                    symbol is None
                    and here
                    and (word,) in declared
                    and word not in locals_seen
                    and word not in RESERVED
                ):
                    tok.fail('E86', 'root declarations are not visible inside a module')
                if not symbol or word in RESERVED:
                    out.append(tok)
                    continue
            if (
                item.public
                and not symbol.public
                and symbol.kind in TYPES
                and (item.kind not in ('fn', 'proc') or not code)
            ):
                tok.fail('E86', 'a public signature cannot expose a private type')
            out.append(replace(tok, s=symbol.key, spelling=tok.s))
    flattened = [token for group in groups for token in group] + [eof]
    symbols = MappingProxyType({s.key: s for s in declared.values()})
    return Package(tuple(flattened), symbols, tuple('::'.join(k) for k in scopes))
