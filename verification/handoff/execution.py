"""Concrete replay of an adapter path on checked AID source interpreters."""

from __future__ import annotations

from dataclasses import asdict
from hashlib import sha256
import json

from model import run, valid
from . import At, Branch, Call, Change, Stage, Stop, require
from .forward import MAX_NODES, State, bind, change


def identity(plan, contract):
    text = json.dumps(
        (asdict(plan), asdict(contract)), sort_keys=True, separators=(',', ':'), allow_nan=False
    )
    return sha256(text.encode()).hexdigest()


def execute(plan, units, initial, *, choices=None, trace_words=True):
    """Run even a logically wrong wiring, after checking ABI and lifetimes.

    units maps stage symbols to (unchanged source, checked module). Inputs
    include all words, including the initial contents of every writable area.
    """
    areas = {a.name: a for a in plan.areas}
    require(set(areas) == set(initial) and len(areas) == len(plan.areas), 'wrong initial storage')
    data = {}
    for name, value in initial.items():
        area = areas[name]
        require(
            len(value) == area.words and all(valid(v, area.width) for v in value), 'invalid initial word'
        )
        data[name] = list(value)
    versions = {k: (None,) * len(row) for k, row in data.items()}
    rights = State(versions, dict.fromkeys(areas))
    rank = {s.label: i for i, s in enumerate(plan.steps)}
    require(0 < len(rank) == len(plan.steps) <= MAX_NODES, 'invalid adapter size or labels')
    branches = dict(choices or {})
    events = []
    modules = {}
    i = 0
    while True:
        node = plan.steps[i]
        label = node.label
        if isinstance(node, Call):
            declaration = node.stage
            name = declaration.symbol
            if declaration not in modules:
                src, m = units[name]
                require(
                    Stage.bind(src, m, name, declaration.accepted) == declaration,
                    f'{label}: model is from another checked unit',
                )
                modules[declaration] = m
            ports = bind(rights, areas, node)
            args = []
            for at, port in ports.values():
                if isinstance(at, At):
                    v = data[at.area][at.start : at.start + port.words]
                    args.append(v[0] if port.mode == 'value' else v)
                else:
                    args.append(at)
            result = run(modules[declaration], name, args)
            for at, port in ports.values():
                if port.mode == 'edit':
                    data[at.area][at.start : at.start + port.words] = result['objects'][port.name]
            record = dict(site=label, procedure=name, status=result['result'])
            if trace_words:
                record.update(arguments=args, outputs=result.get('objects', {}))
            events.append(record)
            target = node.ok if result['result'] == node.test else node.fail
        elif isinstance(node, Change):
            change(rights, areas, node)
            if node.op in ('write', 'acquire'):
                data[node.at.area][node.at.start] = node.value
            events.append(asdict(node))
            target = node.next
        elif isinstance(node, Branch):
            choice = node.constant if node.constant is not None else branches.pop(label, None)
            require(type(choice) is bool, f'{label}: missing branch choice')
            events.append(dict(site=label, choice=choice))
            target = node.yes if choice else node.no
        else:
            require(isinstance(node, Stop) and not rights.leases and not branches, 'invalid adapter stop')
            return dict(stop=label, events=events, storage=data)
        require(target in rank and rank[target] > i, 'missing or backward edge')
        i = rank[target]
