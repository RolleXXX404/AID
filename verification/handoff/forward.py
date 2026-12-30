"""Forward versions attached to individual words, with lexical access rights."""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass, field

from mutation_model import Inconclusive
from . import At, Branch, Call, Change, Port, Rejected, Stop, require

MAX_NODES = 4096
MAX_WORK = 4_194_304


@dataclass
class State:
    versions: dict
    owners: dict
    leases: dict = field(default_factory=dict)
    successes: frozenset = frozenset()

    def copy(self):
        return State(self.versions.copy(), self.owners.copy(), self.leases.copy(), self.successes)

    def join(self, other, label):
        require(
            (self.owners, self.leases) == (other.owners, other.leases),
            f'{label}: incompatible lifetime at join',
        )
        self.successes &= other.successes
        for area, left in self.versions.items():
            right = other.versions[area]
            if left != right:
                self.versions[area] = tuple(a if a == b else None for a, b in zip(left, right, strict=True))

    def access(self, areas, at, size, write, label):
        require(isinstance(at, At) and at.area in self.owners, f'{label}: unavailable storage')
        key = at.area
        area = areas[key]
        require(
            type(at.start) is int and 0 <= at.start <= area.words - size, f'{label}: out-of-bounds binding'
        )
        via, editable = self.leases.get(key, (self.owners[key], area.writable))
        require(via == at.via, f'{label}: expired or hidden binding for {key}')
        require(not write or editable, f'{label}: write through shared storage')
        return area

    def assign(self, at, size, site=None, port=None):
        words = self.versions[at.area]
        values = tuple((site, port, i) for i in range(size)) if site else (None,) * size
        self.versions[at.area] = words[: at.start] + values + words[at.start + size :]


def change(frame, areas, node):
    label, op, at = node.label, node.op, node.at
    require(isinstance(at, At) and at.area in areas, f'{label}: unknown area')
    key = at.area
    if op in ('write', 'acquire'):
        area = frame.access(areas, at, 1, True, label)
        require(type(node.value) is int and 0 <= node.value < 1 << area.width, f'{label}: invalid word')
        # A new observation never resumes the provenance of the previous one.
        frame.assign(at, 1)
        return
    require(node.value is None and at.start == 0, f'{label}: lifetime events cover an entire area')
    area = frame.access(areas, at, areas[key].words, op in ('edit', 'move', 'drop'), label)
    if op == 'end':
        require(key in frame.leases, f'{label}: no live lease')
        _, editable = frame.leases.pop(key)
        if editable:
            frame.assign(at, area.words)
        return
    require(key not in frame.leases, f'{label}: overlapping leases')
    if op in ('loan', 'edit'):
        frame.leases[key] = (label, op == 'edit')
    elif op == 'move':
        frame.owners[key] = label
    elif op == 'drop':
        del frame.owners[key]
    else:
        raise Inconclusive(f'{label}: unsupported access event {op}')
    if op != 'loan':
        frame.assign(at, area.words)


def bind(frame, areas, call):
    require(
        type(call.test) is int and call.test == call.stage.accepted, f'{call.label}: wrong success status'
    )
    require(len(call.stage.ports) == len(call.args), f'{call.label}: wrong parameter count')
    result = {}
    aliases = {}
    for port, arg in zip(call.stage.ports, call.args, strict=True):
        if type(arg) is int:
            require(
                port.mode == 'value' and 0 <= arg < 1 << port.width,
                f'{call.label}: invalid scalar argument',
            )
        else:
            writes = port.mode == 'edit'
            area = frame.access(areas, arg, port.words, writes, call.label)
            require(port.width == area.width, f'{call.label}: wrong word width')
            if port.mode != 'value':
                for i in range(arg.start, arg.start + port.words):
                    key = (arg.area, i)
                    require(
                        key not in aliases or not (writes or aliases[key]), f'{call.label}: aliased edit'
                    )
                    aliases[key] = writes
        result[port.name] = (arg, port)
    return result


def group(items):
    result = defaultdict(list)
    for item in items:
        result[item.destination].append(item)
    return result


def track(plan, contract):
    steps = plan.steps
    require(steps and plan.areas and contract.calls, 'empty handoff')
    count = sum(a.words for a in plan.areas)
    if (
        len(steps) > MAX_NODES
        or count > 16384
        or len(plan.areas) > 256
        or len(steps) * count > MAX_WORK
        or len(contract.links) + len(contract.gates) + len(contract.fixed) > 65536
    ):
        raise Inconclusive('handoff analysis budget exceeded')
    areas = {a.name: a for a in plan.areas}
    require(
        len(areas) == len(plan.areas)
        and all(
            type(a.name) is str
            and a.name
            and type(a.words) is int
            and a.words > 0
            and type(a.writable) is bool
            and type(a.width) is int
            and a.width in (32, 64)
            for a in plan.areas
        ),
        'invalid storage declaration',
    )
    rank = {s.label: i for i, s in enumerate(steps)}
    require(len(rank) == len(steps) and all(type(k) is str and k for k in rank), 'invalid step labels')
    expected = dict(contract.calls)
    actual = {s.label: s.stage for s in steps if isinstance(s, Call)}
    require(
        len(expected) == len(contract.calls) and actual == expected,
        'call site or checked procedure changed',
    )
    require(len({s.target for s in actual.values()}) == 1, 'inconsistent target')
    links, guards, fixed = map(group, (contract.links, contract.gates, contract.fixed))
    stops = {s.label for s in steps if isinstance(s, Stop)}
    require(
        links.keys() <= actual.keys() | stops
        and fixed.keys() <= actual.keys()
        and guards.keys() <= rank.keys(),
        'unknown consumer',
    )
    require(all(g.source in actual for g in contract.gates), 'unknown success status')
    require(all(l.source is None or l.source in actual for l in contract.links), 'unknown source call')
    require(contract.gates or contract.links, 'no handoff obligations')
    initial = State(
        {name: tuple((None, name, i) for i in range(a.words)) for name, a in areas.items()},
        dict.fromkeys(areas),
    )
    pending = {steps[0].label: initial}
    live = set()
    transfers = 0
    for node in steps:
        label = node.label
        if label not in pending:
            continue
        live.add(label)
        frame = pending.pop(label)
        for gate in guards.get(label, ()):
            require(gate.source in frame.successes, f'{label}: missing success of {gate.source}')

        def send(key, state):
            require(key in rank and rank[key] > rank[label], f'{label}: missing or backward edge')
            if key in pending:
                pending[key].join(state, key)
            else:
                pending[key] = state

        if isinstance(node, (Call, Stop)):
            if isinstance(node, Stop):
                require(not frame.leases, f'{label}: outstanding lease at return')
                actuals = {}
                for link in links.get(label, ()):
                    key = link.argument
                    require(
                        key in frame.owners and frame.owners[key] is None,
                        f'{label}: unavailable terminal area',
                    )
                    a = areas[key]
                    actuals[key] = (At(key), Port(key, 'loan', a.words, a.width))
            else:
                actuals = bind(frame, areas, node)
            for test in fixed.get(label, ()):
                require(
                    test.argument in actuals
                    and type(test.value) is int
                    and actuals[test.argument][0] == test.value,
                    f'{label}: changed fixed argument',
                )
            for link in links.get(label, ()):
                require(
                    link.argument in actuals and type(link.start) is int and link.start >= 0,
                    f'{label}: invalid transfer',
                )
                at, port = actuals[link.argument]
                require(isinstance(at, At), f'{label}: transfer requires storage')
                for i in range(port.words):
                    expected_word = link.source, link.output, link.start + i
                    if frame.versions[at.area][at.start + i] != expected_word:
                        raise Rejected(
                            f'{label}.{port.name}[{i}]: missing version of '
                            f'{link.source or "input"}.{link.output}[{link.start + i}]'
                        )
                    transfers += 1
                if transfers > MAX_WORK:
                    raise Inconclusive('handoff word budget exceeded')
            if isinstance(node, Stop):
                continue
            # No output fact is available on an unaccepted return, even if
            # this particular implementation sometimes leaves memory intact.
            failure = frame.copy()
            for at, port in actuals.values():
                if port.mode == 'edit':
                    frame.assign(at, port.words, label, port.name)
                    failure.assign(at, port.words)
            frame.successes |= {label}
            send(node.ok, frame)
            send(node.fail, failure)
        elif isinstance(node, Change):
            change(frame, areas, node)
            send(node.next, frame)
        elif isinstance(node, Branch):
            require(node.constant is None or type(node.constant) is bool, f'{label}: invalid branch')
            if node.constant is not False:
                send(node.yes, frame.copy())
            if node.constant is not True:
                send(node.no, frame)
        else:
            raise Inconclusive('unsupported handoff step')
    require(
        not pending and actual.keys() <= live and guards.keys() <= live and links.keys() <= live,
        'unreachable required operation',
    )
    return dict(
        steps=len(steps),
        reachable=len(live),
        calls=len(expected),
        links=len(contract.links),
        words=transfers,
        gates=len(contract.gates),
        fixed=len(contract.fixed),
    )
