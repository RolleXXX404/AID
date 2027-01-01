"""Parse exhaustive, ordered when alternatives into scoped tests and lazy choices."""

from __future__ import annotations

from dataclasses import replace
from syntax import Node, Note

TERMINALS = {'return', 'finish', 'publish', 'cancel', 'consume', 'retain'}


class RangePattern(Node):
    """Same integer test as 'in', but the source grammar forbids '!in' here."""

    __slots__ = ()


class CapturedName(Node):
    """Read the hidden binding and refine the source name it captured."""

    __slots__ = ()


def original(node):
    return node.args[0] if isinstance(node, CapturedName) else node


class Patterns:
    def __init__(self, parser, binder, stable, depth):
        self.p = parser
        self.depth = depth
        self.subject = Node(binder, 'name') if binder else None
        if stable:
            # The definition stays at "when". A use in a pattern points
            # to the explicit subject for source diagnostics.
            token = replace(stable.t, s=binder.s, spelling=stable.t.spelling or stable.t.s)
            self.subject = CapturedName(token, 'name', (stable,))
        self.domain = None
        self.seen = []
        self.types = set()
        self.numeric = False
        self.boolean = False

    def add(self, token, lo, hi, domain=None, *, boolean=False):
        if boolean:
            if self.domain or self.numeric or self.types:
                token.fail('E92', 'cannot mix boolean and other patterns')
            self.boolean = True
        elif domain:
            if self.boolean or self.numeric or self.types or (self.domain and self.domain != domain):
                token.fail('E92', 'cannot mix nominal and numeric patterns')
            self.domain = domain
        else:
            if self.domain or self.boolean:
                token.fail('E92', 'cannot mix nominal and numeric patterns')
            self.numeric = True
        if hi < lo:
            token.fail('E92', 'empty when range')
        for a, b, first in self.seen:
            if a <= hi and lo <= b:
                token.fail('E92', 'overlapping when patterns', notes=[Note(first, 'previous pattern')])
        self.seen.append((lo, hi, token))

    def pattern(self):
        p = self.p
        token = p.cur
        if token.s in ('is', '!'):
            negative = p.take().s == '!'
            if negative:
                p.take('is')
            ty = p.name()
            d = p.domains.get(ty.s)
            if not d or d.address:
                ty.fail('E93', 'is expects a value class, enum or error domain')
            if self.domain or self.boolean or (ty.s, negative) in self.types:
                ty.fail('E92', 'mixed or repeated type pattern')
            self.types.add((ty.s, negative))
            return Node(token, '!is' if negative else 'is', (original(self.subject), d))
        if token.s == 'in':
            p.take()
            lo, hi = p.interval_bounds(token)
            self.add(token, lo, hi)
            return RangePattern(token, 'in', (self.subject, lo, hi))
        item = p.expr(8, depth=self.depth)
        if item.op == 'lit':
            value = item.args[0]
            self.add(token, value, value)
        elif item.op == 'const':
            (c,) = item.args
            self.add(token, c.value, c.value, None if c.domain and c.domain.kind == 'signed' else c.domain,
                     boolean=c.width == 1)
        else:
            token.fail('E92', 'expected a literal, constant, range, variant or type test')
        return Node(token, '==', (self.subject, item))

    def tests(self):
        if not self.subject:
            return self.p.expr(depth=self.depth, condition=True)
        test = self.pattern()
        while self.p.cur.s == ',':
            join = self.p.take()
            more = self.pattern()
            if test.op in ('is', '!is') or more.op in ('is', '!is'):
                join.fail('E92', 'type patterns require a separate arm')
            test = Node(join, 'either', (test, more))
        return test

    def exhaustive(self):
        if self.boolean:
            return {a for a, _, _ in self.seen} == {0, 1}
        d = self.domain
        return (
            d and d.kind in ('enum', 'error') and {a for a, _, _ in self.seen} == {v for _, v in d.variants}
        )


def choice(p, at, expression, depth):
    if p.when_depth >= 8:
        at.fail('E92', 'when nesting exceeds 8')
    p.when_depth += 1
    binder = subject = stable = None
    if p.cur.s == '(':
        p.take()
        if p.cur.s == 'val':
            p.take()
            binder = p.variable()
            p.take('=')
        subject = p.expr(depth=depth + 1)
        p.take(')')
        if binder is None:
            binder = replace(at, s=f'$when{p.when_depth}')
            if subject.op == 'name':
                stable = subject
    p.take('{')
    patterns = Patterns(p, binder, stable, depth + 1)
    arms = []
    has_else = False
    while p.cur.s != '}':
        start = p.cur
        if has_else or len(arms) >= 32:
            start.fail('E92', 'else must be last, at most 32 arms')
        if start.s == 'else':
            p.take()
            has_else = True
            test = None
        else:
            test = patterns.tests()
        p.take('->')
        if expression:
            value = p.expr(depth=depth + 1, condition=False)
            if p.cur.s in (',', ';'):
                p.take()
            elif p.cur.s != '}' and p.cur.line <= start.line:
                p.cur.fail('E92', 'separate when results with a comma, semicolon or newline')
        else:
            value = p.failure(depth)
            if p.cur.s in (',', ';'):
                p.take()
        arms.append((start, test, value))
    p.take('}')
    p.when_depth -= 1
    if not arms or (not has_else and not patterns.exhaustive()):
        missing = ''
        if patterns.boolean:
            missing = 'false' if patterns.seen[0][0] else 'true'
        if patterns.domain:
            seen = {i for i, _, _ in patterns.seen}
            missing = ', '.join(t.s for t, k in patterns.domain.variants if k not in seen)
        at.fail('E92', 'non-exhaustive when, add else' + (f' or cover {missing}' if missing else ''))
    _, _, tail = arms.pop()
    for start, test, arm in reversed(arms):
        if expression:
            tail = Node(start, 'select', (test, arm, tail))
        elif (
            has_else
            and len(tail) == 1
            and tail[0].op in TERMINALS
            and (not arm or arm[-1].op not in TERMINALS)
        ):
            # The fallback has no continuation. Keep the successful arm in
            # the enclosing when scope, avoiding a single-predecessor join.
            tail = (Node(start, 'guard', (test, tail)), *arm)
        else:
            tail = (Node(start, 'if', (test, arm, tail)),)
    hint = 1 if patterns.boolean else patterns.domain
    if expression:
        return Node(at, 'choice', (binder, subject, hint, tail))
    body = (Node(at, 'let', (binder, subject, hint)),) if binder else ()
    return Node(at, 'scope', (None, body + tail, False))
