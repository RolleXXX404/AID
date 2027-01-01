"""Opt-in structural mutations on a checked AST and the original token spans."""

from __future__ import annotations

from dataclasses import dataclass
from itertools import permutations

from mutation_sites import Candidate
from syntax import LoopSite, Node, ShiftedIndex


def position(token):
    return dict(line=token.line, column=token.col)


def indexed_stores(statements, path=()):
    """Enumerate source stores and the exact coordinates of their finite copies."""
    for st in statements:
        if st.op == 'scope':
            index, steps, skip = st.args
            if skip:
                continue
            if not isinstance(st.loop, LoopSite):
                yield from indexed_stores(steps, path)
            elif index and not st.loop.dynamic and st.loop.stop > st.loop.start:
                for value, step in zip(range(st.loop.start, st.loop.stop), steps, strict=True):
                    yield from indexed_stores((step,), (*path, (index, value)))
        elif st.op == 'borrow':
            yield from indexed_stores(st.args[2], path)
        elif st.op == 'if':
            for arm in st.args[1:]:
                yield from indexed_stores(arm, path)
        elif st.op == 'store' and path:
            binder = st.loop.name if isinstance(st.loop, ShiftedIndex) else st.loop
            if any(name.s == binder for name, _ in path):
                yield st, path
        # A retry or a dynamic loop needs a distinct iteration selector.
        # Never descend and accidentally change every copy of a store.


def stores(body):
    locations = {(t.line, t.col): i for i, t in enumerate(body.tokens)}
    for st, path in indexed_stores(body.proc.body):
        slot, index, _ = st.args
        key = body.proc.aliases.get(slot.s, slot.s)
        ty = body.proc.slices[key][1] if key in body.proc.slices else body.params[key]
        if not ty.writable or ty.record or ty.domain:
            continue
        opening = locations[slot.line, slot.col] + (3 if '.' in slot.s else 1)
        eq = body.pairs[opening] + 1
        if body.words[eq] != '=':  # no compound assignment
            continue
        end = body.through(eq + 1, ';')
        if end is None:
            raise ValueError('missing store terminator')
        rhs = body.fragment(eq + 1, end - 1)
        # The selector reads only lexical indices. The original expression
        # is evaluated once per executed iteration, even if it reads a signal.
        for bit in range(0, ty.width, 8):
            mask = str(1 << bit)
            for name, value in reversed(path):
                mask = f'when {{ {name.s} == {value} -> {mask}; else -> 0; }}'
            replacement = f'({rhs}) ^ {mask}'
            site = dict(
                store=position(st.t),
                resource=key,
                index=index,
                bit=bit,
                iterations=[dict(binder=t.s, value=v, **position(t)) for t, v in path],
            )
            yield Candidate('store_bit', (body.span(eq + 1, end - 1, replacement),), site)


# Reordering is deliberately limited to total expressions. An arithmetic
# proof, smart cast or dynamic subscript may depend on the preceding guard.
TOTAL = {
    'lit',
    'const',
    'name',
    'member',
    'index',
    'row_field',
    'raw',
    'code',
    'field',
    'bits',
    '==',
    '!=',
    '<',
    '>',
    '<=',
    '>=',
    'is',
    '!is',
    'in',
    '!in',
    '&',
    '|',
    '^',
    'both',
    'either',
}


def dependencies(expressions):
    names = set()
    todo = list(expressions)
    while todo:
        node = todo.pop()
        if node.op not in TOTAL or (
            node.op in ('index', 'row_field') and node.args[0].op not in ('lit', 'const')
        ):
            return None
        if node.op in ('name', 'index', 'member', 'row_field'):
            names.add(node.t.s)
        todo.extend(a for a in node.args if isinstance(a, Node))
    return names


def refusal(statements):
    if len(statements) != 1:
        return None
    exit = statements[0]
    if exit.op == 'return':
        actions = ()
    elif exit.op == 'finish':
        actions = tuple((op.s, endpoint.s) for op, endpoint in exit.args[0])
    elif exit.op in ('cancel', 'retain'):
        actions = ((exit.op, exit.args[0].s),)
    else:
        return None
    if any(op not in ('cancel', 'retain') for op, _ in actions):
        return None
    value = exit.args[-1]
    if value.op == 'lit':
        return actions, value.args[0]
    if value.op == 'const':
        return actions, value.args[0].value
    return None


@dataclass(frozen=True)
class Check:
    first: int  # index into the top-level source statements, including pure bindings
    last: int
    start: int  # inclusive source token range
    end: int
    defines: frozenset[str]
    needs: frozenset[str]
    actions: tuple
    code: int


def check_at(body, locations, last):
    statements = body.proc.body
    st = statements[last]
    if st.op == 'guard' and st.t.s == 'guard':
        args, failure = st.args[:1], st.args[1]
        start = locations[st.t.line, st.t.col]
        defines = set()
    elif st.op == 'checked':
        name, left, right, failure, _ = st.args
        args = left, right
        start = locations[name.line, name.col] - 1
        defines = {name.s}
    else:
        return None
    effect = refusal(failure)
    needs = dependencies(args)
    if effect is None or needs is None:
        return None
    otherwise = body.through(start, 'else')
    if otherwise is None:
        return None
    if body.words[otherwise + 1] == '{':
        end = body.pairs[otherwise + 1]
    else:
        end = body.through(otherwise + 1, ';')
    if end is None:
        return None
    # Carry only contiguous immutable bindings used by this check.
    # Gaps in the source token ranges also catch named finish declarations,
    # which the parser expands without keeping a statement in the AST.
    first = last
    while first:
        prev = statements[first - 1]
        if prev.op != 'let' or prev.args[0].s not in needs:
            break
        uses = dependencies((prev.args[1],))
        pos = locations[prev.t.line, prev.t.col]
        if uses is None or body.through(pos, ';') != start - 1:
            break
        name = prev.args[0].s
        defines.add(name)
        needs.remove(name)
        needs.update(uses)
        first -= 1
        start = pos
    return Check(first, last, start, end, frozenset(defines), frozenset(needs), *effect)


def priorities(body):
    """Permute adjacent independent pairs and triples. Never cross a scope."""
    locations = {(t.line, t.col): i for i, t in enumerate(body.tokens)}
    checks = [c for i in range(len(body.proc.body)) if (c := check_at(body, locations, i)) is not None]
    # Generate triples first. Body.generate deduplicates a two-site swap that
    # is also a permutation of a triple, retaining the third conflict probe.
    for size in (3, 2):
        for start in range(len(checks) - size + 1):
            group = checks[start : start + size]
            if len({c.code for c in group}) != size or len({c.actions for c in group}) != 1:
                continue
            if any(a.end + 1 != b.start or a.last + 1 != b.first for a, b in zip(group, group[1:])):
                continue
            if any(a.defines & (b.defines | b.needs) for a, b in permutations(group, 2)):
                continue
            spans = [body.fragment(c.start, c.end) for c in group]
            for order in permutations(range(size)):
                edits = tuple(
                    body.span(c.start, c.end, spans[k])
                    for j, (c, k) in enumerate(zip(group, order))
                    if j != k
                )
                if edits:
                    site = dict(
                        order=[k + 1 for k in order],
                        checks=[
                            dict(
                                first=c.first,
                                last=c.last,
                                code=c.code,
                                **position(body.proc.body[c.last].t),
                            )
                            for c in group
                        ],
                    )
                    yield Candidate('priority', edits, site)
