"""Finite, token-aware changes to a checked procedure's body. No header rewrites."""

from __future__ import annotations

from dataclasses import dataclass, field
from hashlib import sha256
import re

from choices import RangePattern
from syntax import IDENT, Node, body_open, decimal, lex, number

INVERT = {'==': '!=', '!=': '==', '<': '>=', '>=': '<', '>': '<=', '<=': '>'}
BOUNDARY = {'<': '<=', '<=': '<', '>': '>=', '>=': '>'}
DECISIONS = {'cancel': 'publish', 'publish': 'cancel', 'consume': 'retain', 'retain': 'consume'}
OPERATORS = (
    'invert',
    'boundary',
    'limit',
    'variant',
    'index',
    'source',
    'acquire_swap',
    'acquire_remove',
    'acquire_add',
    'publish',
    'finish',
)
# Preserve the version 1 default enumeration, including plan and replay IDs.
EXTRA_OPERATORS = ('priority', 'store_bit')


def digest(text):
    return sha256(text.encode('utf-8')).hexdigest()


@dataclass(frozen=True)
class Edit:
    start: int
    end: int
    replacement: str


@dataclass(frozen=True)
class Candidate:
    operator: str
    edits: tuple[Edit, ...]
    site: dict | None = field(default=None, hash=False)


class Body:
    """Positions refer to the unmodified normalized source, including comments."""

    def __init__(self, source, module, name):
        self.text = source
        self.proc = module.exports[name]
        self.module = module
        self.lines = [0] + [i + 1 for i, c in enumerate(source) if c == '\n']
        tokens = list(lex(source))
        start = next(
            i for i, t in enumerate(tokens) if (t.line, t.col) == (self.proc.name.line, self.proc.name.col)
        )
        head = body_open(tokens, start)
        self.opening = self.offset(tokens[head])
        self.contract_start = next(
            (
                self.offset(tokens[i])
                for i in range(start, head)
                if tokens[i].s == 'ensures' and i > start and tokens[i - 1].s == ']'
            ),
            None,
        )
        depth = 0
        for end in range(head, len(tokens)):
            depth += int(tokens[end].s == '{') - int(tokens[end].s == '}')
            if not depth:
                break
        self.start, self.end = self.opening + 1, self.offset(tokens[end])
        self.tokens = tokens[head + 1 : end]
        self.words = [t.s for t in self.tokens]
        # The linker keeps the location of the last path component, also
        # for aliases. Keep resolved values separate from the source spans:
        # a spelling alone cannot distinguish two module scopes.
        linked = module.package.tokens if module.package else self.tokens
        self.constant_values = {
            (t.line, t.col): c.value
            for t in linked
            if (c := module.constants.get(t.s)) is not None and c.unsigned
        }
        self.names = {t.s for t in tokens}
        self.params = {t.s: ty for t, ty in self.proc.params}
        self.signals = [name for name, t in self.params.items() if t.kind == 'signal']
        self.pairs = {}
        stack = []
        for i, w in enumerate(self.words):
            if w in ('[', '(', '{'):
                stack.append(i)
            elif w in (']', ')', '}'):
                self.pairs[stack.pop()] = i
        self.contracts = self.invariant_spans()
        # A token spelled 'in' can also bind a loop index or start a
        # when pattern. Only the parsed one-operand predicates are sites.
        self.intervals = {}
        self.negations = set()
        self.flags = set()
        pending = [self.proc.body]
        while pending:
            node = pending.pop()
            if isinstance(node, Node):
                if node.op in ('in', '!in') and not isinstance(node, RangePattern):
                    self.intervals.setdefault(self.offset(node.t), set()).add(node.args[1:])
                elif node.op == '!':
                    self.negations.add(self.offset(node.t))
                elif node.op in ('guard', 'if', 'select'):
                    if node.args[0].op == 'name':
                        self.flags.add(self.offset(node.args[0].t))
                    if node.op == 'select' and node.t.s in ('&&', '||'):
                        right = node.args[1] if node.t.s == '&&' else node.args[2]
                        if right.op == 'name':
                            self.flags.add(self.offset(right.t))
                elif node.op == 'retry':
                    self.flags.update(self.offset(test.t) for _, _, test in node.args[0] if test.op == 'name')
                pending.append(node.args)
            elif isinstance(node, tuple):
                pending.extend(node)
        self.variants = []
        if self.proc.returns and self.proc.returns.kind in ('error', 'enum'):
            self.variants = [t.s for t, _ in self.proc.returns.variants]

    def invariant_spans(self):
        if 'invariant' not in self.words:
            return ()
        # Match the parsed clause, including a zero-trip outer scope. A
        # resource or helper called invariant remains an executable site.
        points = set()
        pending = [self.proc.body]
        while pending:
            node = pending.pop()
            if isinstance(node, Node):
                if node.op == 'walk' and node.args[4]:
                    points.add(self.offset(node.args[4][0].t))
                pending.append(node.args)
            elif isinstance(node, tuple):
                pending.extend(node)
        regions = []
        for i, word in enumerate(self.words):
            if word == 'invariant' and self.words[i+1:i+2] == ['[']:
                last = self.pairs[i+1]
                span = self.span(i,last,'')
                if self.words[last+1:last+2] == ['{'] and any(span.start <= p < span.end for p in points):
                    regions.append((span.start,span.end))
        if any(not any(a <= point < b for a,b in regions) for point in points):
            raise ValueError('missing loop invariant span')
        return tuple(regions)

    def offset(self, t):
        return self.lines[t.line - 1] + t.col - 1

    def span(self, i, j, replacement):
        return Edit(
            self.offset(self.tokens[i]), self.offset(self.tokens[j]) + len(self.words[j]), replacement
        )

    def fragment(self, i, j):
        e = self.span(i, j, '')
        return self.text[e.start : e.end]

    def through(self, start, word):
        pos = start
        while pos < len(self.words):
            if self.words[pos] == word:
                return pos
            if self.words[pos] in (';', '}'):
                break
            pos = self.pairs.get(pos, pos) + 1
        return None

    def apply(self, candidate):
        parts = []
        pos = 0
        for edit in candidate.edits:
            if not self.start <= edit.start <= edit.end <= self.end or edit.start < pos:
                raise ValueError('mutation outside the selected body or overlapping changes')
            parts.extend((self.text[pos : edit.start], edit.replacement))
            pos = edit.end
        parts.append(self.text[pos:])
        return ''.join(parts)

    def describe(self, candidate):
        from bisect import bisect_right

        def location(offset):
            line = bisect_right(self.lines, offset)
            return dict(line=line, column=offset - self.lines[line - 1] + 1)

        return [
            dict(
                start=location(e.start),
                end=location(e.end),
                original=self.text[e.start : e.end],
                replacement=e.replacement,
            )
            for e in candidate.edits
        ]

    def interpreted_source(self, changed):
        # Only the test interpreter may execute a statically valid rejected
        # body for witness replay. Preserve line and column coordinates.
        if self.contract_start is None:
            return changed
        i, j = self.contract_start, self.opening
        return changed[:i] + re.sub(r'[^\n]', ' ', changed[i:j]) + changed[j:]

    def integer_operand(self, i):
        arg = self.tokens[i]
        if arg.s[0].isdigit():
            # A floating threshold still has an invertible comparison.
            # Integer +/- 1 edits apply only to an integer token.
            return i, None if decimal(arg) else number(arg)
        end = i
        while end + 2 < len(self.words) and self.words[end + 1] == '::':
            end += 2
        last = self.tokens[end]
        return end, self.constant_values.get((last.line, last.col))

    def generate(self, allowed=OPERATORS):
        seen = set()
        for candidate in self._selected(allowed):
            if candidate.operator not in allowed or candidate.edits in seen:
                continue
            if any(e.start < b and e.end > a for e in candidate.edits for a,b in self.contracts):
                continue
            if all(self.text[e.start : e.end] == e.replacement for e in candidate.edits):
                continue
            seen.add(candidate.edits)
            yield candidate

    def _selected(self, allowed):
        if any(op in allowed for op in OPERATORS):
            yield from self._sites()
        if 'priority' in allowed:
            from mutation_coverage import priorities

            yield from priorities(self)
        if 'store_bit' in allowed:
            from mutation_coverage import stores

            yield from stores(self)

    def _sites(self):
        def one(kind, i, j, value):
            return Candidate(kind, (self.span(i, j, value),))

        w = self.words
        bindings = []
        indices = {}
        atom = 'unused'
        while atom in self.names:
            atom += '_'
        for i, op in enumerate(w):
            prev = w[i - 1] if i else '{'
            following = w[i + 1] if i + 1 < len(w) else ''
            offset = self.offset(self.tokens[i])
            if offset in self.negations:
                # Whitespace keeps e.g. return!flag from becoming returnflag.
                yield one('invert', i, i, ' ')
            elif op in ('&&', '||'):
                yield one('invert', i, i, '||' if op == '&&' else '&&')
            elif offset in self.flags:
                yield one('invert', i, i, '!' + op)
            elif op in INVERT:
                yield one('invert', i, i, INVERT[op])
            elif op == 'is' or (
                op == 'in' and self.offset(self.tokens[i - int(prev == '!')]) in self.intervals
            ):
                start = i - int(prev == '!')
                alternate = op if prev == '!' else '!' + op
                if (
                    prev == '!'
                    and start > 0
                    and self.offset(self.tokens[start])
                    == self.offset(self.tokens[start - 1]) + len(w[start - 1])
                ):
                    alternate = ' ' + alternate
                yield one('invert', start, i, alternate)
                if op == 'in':
                    # Preserve a qualified constant's declaration. Do not
                    # substitute an expanded index whose value varies here.
                    left = i + 1
                    lower, _ = self.integer_operand(left + int(w[left] == '-'))
                    dots = lower + 1
                    closed = w[dots + 1] == '='
                    yield one('boundary', dots, dots + int(closed), '..' if closed else '..=')
                    right = dots + 1 + int(closed)
                    upper, _ = self.integer_operand(right + int(w[right] == '-'))
                    bounds = self.intervals[self.offset(self.tokens[start])]
                    for j, k, values in (
                        (left, lower, {a for a, _ in bounds}),
                        (right, upper, {b + int(not closed) for _, b in bounds}),
                    ):
                        if len(values) == 1:
                            value = next(iter(values))
                            for alt in (value - 1, value + 1):
                                if -(1 << 63) <= alt < 1 << 64:
                                    yield one('boundary', j, k, str(alt))
            if op in BOUNDARY:
                yield one('boundary', i, i, BOUNDARY[op])
            if (op in INVERT or op == 'limit') and following:
                end, value = self.integer_operand(i + 1)
                if value is not None:
                    kind = 'limit' if op == 'limit' else 'boundary'
                    for alt in (value - 1, value + 1):
                        if 0 <= alt <= 2**64 - 1:
                            yield one(kind, i + 1, end, str(alt))
            if op in ('return', '->') and self.variants:
                # The last component of an error/enum variant is sufficient
                # even for a qualified type. Leave the domain untouched.
                j = self.through(i + 1, ';')
                if j is not None and j >= i + 4 and w[j - 2] == '.' and w[j - 1] in self.variants:
                    for alt in self.variants:
                        yield one('variant', j - 1, j - 1, alt)
            definition = op == 'finish' and w[i + 2 : i + 4] == ['=', '[']
            if op == 'finish' and (following == '[' or definition):
                opening = i + (3 if definition else 1)
                end = self.pairs[opening]
                toggles = []
                for k in range(opening + 1, end):
                    if w[k] in DECISIONS and w[k - 1] in ('[', ','):
                        toggle = self.span(k, k, DECISIONS[w[k]])
                        toggles.append(toggle)
                        yield Candidate('finish', (toggle,))
                if len(toggles) > 1:
                    yield Candidate('finish', tuple(toggles))
                if definition:
                    continue
                # Try a coherent alternative for the whole ordered group.
                j = self.through(end + 1, ';')
                if toggles and j is not None and w[j - 2] == '.' and w[j - 1] in self.variants:
                    for alt in self.variants:
                        if alt != w[j - 1]:
                            yield Candidate('finish', (*toggles, self.span(j - 1, j - 1, alt)))
                if toggles and j is not None and not self.proc.returns:
                    last, value = self.integer_operand(end + 2)
                    if value is not None and last + 1 == j:
                        codes = {code for _, _, code in self.proc.effects if code is not None}
                        for code in sorted(codes | {0, 1}):
                            if code != value:
                                yield Candidate('finish', (*toggles, self.span(end + 2, last, str(code))))
            if op in DECISIONS and prev in ('{', ';', '}', 'else', 'exhausted', '->'):
                yield one('finish', i, i, DECISIONS[op])
            if op == 'stage':
                eq = self.through(i + 1, '=')
                j = self.through(i + 1, ';')
                if eq is not None and j is not None and j > eq + 1:
                    for value in ('0', '1'):
                        yield one('publish', eq + 1, j - 1, value)
                    for name, ty in self.params.items():
                        if ty.kind == 'int':
                            yield one('publish', eq + 1, j - 1, name)
            resource, first = op, i
            if following == '[' and prev == '.' and i >= 2 and self.proc.workspaces:
                # Retain the complete source span, including intervening
                # whitespace. The logical name has no whitespace.
                resource, first = w[i-2]+'.'+op, i-2
            if following == '[' and resource in self.params and self.params[resource].kind in ('receipt', 'view'):
                end = self.pairs[i + 1]
                if w[end + 1 : end + 2] != ['=']:
                    for value in ('0', '1'):
                        yield one('index', i + 2, end - 1, value)
                    for other, ty in self.params.items():
                        if (
                            other != resource
                            and ty.kind in ('receipt', 'view')
                            and ty.width == self.params[resource].width
                        ):
                            yield one('source', first, i, other)
                    key = tuple(w[i + 2 : end])
                    if len(key) == 3 and key[1] == '.' or len(key) == 1 and IDENT.fullmatch(key[0]):
                        indices[key] = True
            if op == 'acquire' and following == '(':
                end = self.pairs[i + 1]
                yield one('acquire_remove', i, end, '0')
                for other in self.signals:
                    if other != w[i + 2]:
                        yield one('source', i + 2, i + 2, other)
            if op == 'let':
                eq = self.through(i + 1, '=')
                if (
                    eq is not None
                    and w[eq + 1 : eq + 3] == ['acquire', '(']
                    and w[eq + 5 : eq + 6] == [';']
                ):
                    end = eq + 5
                    bindings.append((i, end, w[eq + 3]))
                    yield one('acquire_remove', i, end, '')
            if op in (
                'let',
                'return',
                'finish',
                'stage',
                'guard',
                'publish',
                'cancel',
                'consume',
                'retain',
            ) and prev in ('{', '}', ';'):
                for signal in self.signals:
                    offset = self.offset(self.tokens[i])
                    yield Candidate(
                        'acquire_add', (Edit(offset, offset, f'let {atom} = acquire({signal}); '),)
                    )
        for (i, j, a), (k, l, b) in zip(bindings, bindings[1:]):
            if j + 1 == k and a != b:
                yield Candidate(
                    'acquire_swap',
                    (self.span(i, j, self.fragment(k, l)), self.span(k, l, self.fragment(i, j))),
                )
        # A correlated choice can feed both a lookup and an audit field.
        # Mutate their shared source in a single variant, not the contracts.
        for key in indices:
            edits = []
            for pos in range(len(w) - len(key) + 1):
                if tuple(w[pos : pos + len(key)]) != key or pos == 0 or w[pos - 1] not in ('[', '='):
                    continue
                edits.append(self.span(pos, pos + len(key) - 1, '0'))
            if len(edits) > 1:
                yield Candidate('index', tuple(edits))
