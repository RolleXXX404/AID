"""Independent backward check of success edges and physical spans, without versions."""

from collections import defaultdict

from mutation_model import Inconclusive
from . import At, Branch, Call, Change, Rejected, Stop, require


def predecessors(steps):
    edges = defaultdict(list)
    edges[steps[0].label].append((None, False))
    for node in steps:
        if node.label not in edges:
            continue
        if isinstance(node, Call):
            edges[node.ok].append((node, True))
            edges[node.fail].append((node, False))
        elif isinstance(node, Branch):
            if node.constant is not False:
                edges[node.yes].append((node, False))
            if node.constant is not True:
                edges[node.no].append((node, False))
        elif isinstance(node, Change):
            edges[node.next].append((node, False))
        elif not isinstance(node, Stop):
            raise Inconclusive('unrecognised adapter event')
    return edges


def parameter(call, name):
    for index, port in enumerate(call.stage.ports):
        if port.name == name:
            arg = call.args[index]
            require(isinstance(arg, At), 'a transferred word cannot be a literal')
            return arg, port
    raise Rejected(f'no parameter {call.label}.{name}')


def overlaps(event, area, first, stop):
    if isinstance(event, Call):
        for port, arg in zip(event.stage.ports, event.args, strict=True):
            if (
                port.mode == 'edit'
                and arg.area == area
                and arg.start < stop
                and first < arg.start + port.words
            ):
                return True
    if isinstance(event, Change) and event.at.area == area:
        if event.op in ('write', 'acquire'):
            return first <= event.at.start < stop
        if event.op in ('move', 'drop', 'edit'):
            return True
    return False


def audit(plan, contract):
    """Scan all reachable predecessors until the required success edge.

    A read loan changes no bytes. Leaving an edit ends facts obtained through
    that lease, even for an edit that made no subsequent writes.
    """
    by_name = {step.label: step for step in plan.steps}
    actual = {s.label: s.stage for s in plan.steps if isinstance(s, Call)}
    require(len(by_name) == len(plan.steps) and actual == dict(contract.calls), 'different call graph')
    edges = predecessors(plan.steps)
    budget = 4_194_304
    lifetimes = {'loan', 'edit', 'end', 'drop', 'move'}
    scoped = {s.at.area for s in plan.steps if isinstance(s, Change) and s.op in lifetimes}
    regions = {a.name: a for a in plan.areas}

    def permission(destination, at, *, write=False, event=None):
        """Recover the latest ownership change on each incoming path."""
        nonlocal budget
        area = regions[at.area]
        require(area.writable or not write, 'write to immutable input')
        if at.area not in scoped:
            require(at.via is None, 'unbound storage alias')
            return
        pending = list(edges[destination])
        seen = set()
        while pending:
            budget -= 1
            if budget < 0:
                raise Inconclusive('backward ownership budget exceeded')
            node, _ = pending.pop()
            alias = None
            borrowed = False
            if node is not None:
                if node.label in seen:
                    continue
                seen.add(node.label)
                if not isinstance(node, Change) or node.at.area != at.area or node.op not in lifetimes:
                    pending.extend(edges[node.label])
                    continue
                if node.op == 'drop':
                    require(event == 'stop', 'use after drop')
                    continue
                if node.op == 'end':
                    opening = by_name.get(node.at.via)
                    require(
                        isinstance(opening, Change)
                        and opening.op in ('loan', 'edit')
                        and opening.at.area == at.area,
                        'mismatched lease end',
                    )
                    alias = opening.at.via
                else:
                    alias = node.label
                    borrowed = node.op in ('loan', 'edit')
                    require(not write or node.op != 'loan', 'write during shared borrow')
            if event == 'stop':
                require(not borrowed, 'lease escaped at exit')
                continue
            require(alias == at.via, 'reference does not name the active owner or lease')
            if event in lifetimes:
                require(borrowed == (event == 'end'), 'unbalanced lease')

    for step in plan.steps:
        if step.label not in edges:
            continue
        if isinstance(step, Call):
            for port, arg in zip(step.stage.ports, step.args, strict=True):
                if isinstance(arg, At):
                    permission(step.label, arg, write=port.mode == 'edit')
        elif isinstance(step, Change):
            permission(step.label, step.at, write=step.op not in ('loan', 'end'), event=step.op)
        elif isinstance(step, Stop):
            for key in scoped:
                permission(step.label, At(key), event='stop')

    def prove(source, destination, span=None):
        nonlocal budget
        pending = list(edges[destination])
        require(pending, 'no reachable receiver')
        seen = set()
        while pending:
            budget -= 1
            if budget < 0:
                raise Inconclusive('backward handoff proof budget exceeded')
            node, success = pending.pop()
            if node is None:
                require(source is None, f'{destination}: path bypasses {source}')
                continue
            if node.label == source:
                require(
                    success and isinstance(node, Call) and node.test == node.stage.accepted,
                    f'{destination}: failure of {source} reaches the receiver',
                )
                continue
            if node.label in seen:
                continue
            seen.add(node.label)
            if span:
                ended = (
                    isinstance(node, Change)
                    and node.op == 'end'
                    and node.at.area == span[0]
                    and by_name[node.at.via].op == 'edit'
                )
                require(
                    not ended and not overlaps(node, *span),
                    f'{destination}: overwritten or expired at {node.label}',
                )
            pending.extend(edges[node.label])

    for fixed in contract.fixed:
        receiver = by_name[fixed.destination]
        found = [
            v for p, v in zip(receiver.stage.ports, receiver.args, strict=True) if p.name == fixed.argument
        ]
        require(
            len(found) == 1 and type(found[0]) is int and found[0] == fixed.value, 'changed fixed input'
        )
    for gate in contract.gates:
        prove(gate.source, gate.destination)
    for link in contract.links:
        receiver = by_name[link.destination]
        if isinstance(receiver, Stop):
            matches = [area for area in plan.areas if area.name == link.argument]
            require(len(matches) == 1, 'missing terminal area')
            at, port = At(link.argument), matches[0]
        else:
            at, port = parameter(receiver, link.argument)
        region = regions.get(at.area)
        require(
            region is not None
            and region.width == port.width
            and type(at.start) is int
            and 0 <= at.start <= region.words - port.words,
            'invalid receiver footprint',
        )
        if link.source is None:
            area, offset = link.output, 0
        else:
            before, output = parameter(by_name[link.source], link.output)
            require(
                output.mode == 'edit'
                and output.width == port.width
                and 0 <= link.start <= output.words - port.words,
                'source does not expose the requested words',
            )
            area, offset = before.area, before.start
        require(area == at.area and at.start == offset + link.start, 'physical range was redirected')
        prove(link.source, link.destination, (area, at.start, at.start + port.words))
