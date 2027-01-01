"""Reachable pre-states for aid cases. The left transition defines the history."""

from __future__ import annotations

from dataclasses import asdict
from hashlib import sha256

from finite_abi import load_spec
from library.cases import require
from library.finite import replay
from library.finite_graph import collect
from model import run
from tool_reports import parse, same


def from_trace(module, raw, manifest, archived, step, rust):
    """Use a failing command only after a fresh search on the requested reference."""
    from finite_check import search

    require(step, '--from-trace needs a reference procedure')
    report = search(load_spec(module, manifest, step=step), raw, manifest, rust)
    require(same(report, parse(archived)), 'model trace differs from the repeated search')
    trace = report['trace']
    require(
        report['status'] == 'violation'
        and trace
        and trace['actions']
        and trace['failure']['kind'] != 'deadlock',
        'expected a violation caused by a command',
    )
    return [trace['states'][-2], report['actions'][trace['actions'][-1]]]


class Reachable:
    def __init__(self, module, proc, manifest, enabled_only):
        self.bound = load_spec(module, manifest)
        require(self.bound.name == proc, 'use the model step as --proc')
        self.enabled_only = enabled_only
        self.labels = {value: name for name, value in self.bound.actions.items()}
        result, self.graph = collect(self.bound.model, self.bound.limits)
        if result.trace:
            replay(self.bound.model, result.trace)
        self.report = dict(
            spec_sha256=sha256(manifest).hexdigest(),
            step=proc,
            assumptions=list(self.bound.assumptions),
            actions=dict(self.bound.actions),
            enabled_only=enabled_only,
            **asdict(result),
        )
        if result.trace:
            self.report['trace']['states'] = [self.bound.obj(s) for s in result.trace.states]
        self.ids = {} if self.graph is None else {state: i for i, state in enumerate(self.graph.visits)}

    def state(self, data):
        return tuple(data[0][name] for name in self.bound.names)

    def accepts(self, data, *, explicit=False, max_depth=None):
        state = self.state(data)
        label = self.labels.get(data[1])
        if label is None or state not in self.ids:
            require(not explicit, 'state is unreachable or command outside the model alphabet')
            return False
        if self.enabled_only and label not in self.graph.outgoing[state]:
            require(not explicit, 'explicit command is disabled at the requested state')
            return False
        return max_depth is None or self.graph.visits[state].depth <= max_depth

    def inputs(self, spec):
        """Discovery order, then source alphabet order. Apply ranges before yielding."""
        record, word = spec
        for state in self.graph.visits:
            obj = self.bound.obj(state)
            if not all(record[k].accepts(value) for k, value in obj.items()):
                continue
            for label, n in self.bound.actions.items():
                if self.enabled_only and label not in self.graph.outgoing[state]:
                    continue
                if word.accepts(n):
                    yield [obj.copy(), n]

    def position(self, data):
        state = self.state(data)
        label = self.labels[data[1]]
        return dict(
            state=self.ids[state],
            depth=self.graph.visits[state].depth,
            action=label,
            enabled=label in self.graph.outgoing[state],
        )

    def index(self, generated):
        # Linear-size parent links avoid repeating long prefixes in generated corpora.
        used = {}
        for sample in generated:
            s = self.state(sample['args'])
            while s not in used:
                parent = self.graph.visits[s].parent
                used[s] = dict(
                    id=self.ids[s],
                    state=self.bound.obj(s),
                    parent=None if parent is None else self.ids[parent[0]],
                    action=None if parent is None else parent[1],
                )
                if parent is None:
                    break
                s = parent[0]
        return sorted(used.values(), key=lambda row: row['id'])

    def prefix(self, data, peer, key, *, via=None):
        """Certify the selected input with a fresh prefix replay, separately from shrinking.

        The model guarantees left reachability. If the other implementation
        diverged earlier, say so instead of claiming a common trajectory.
        """
        state = self.state(data)
        route = via if via is not None else self.graph.path(state)
        require(route.states[-1] == state, 'prefix does not lead to the selected state')
        model = self.bound.model
        same_states = True
        commands = []
        for s, action, t in zip(route.states[:-1], route.actions, route.states[1:], strict=True):
            move = model.advance(s, action)
            require(
                move is not None
                and move.state == t
                and move.fault is None
                and model.outside(t) is None
                and model.edge(s, action, t) is None
                and model.invariant(t) is None,
                'unreplayable pre-state',
            )
            commands.append(self.bound.actions[action])
            if same_states:
                r = run(peer, key, [self.bound.obj(s), commands[-1]])
                same_states = r['result'] == 0 and r['objects'][
                    self.bound.procedure.params[0][0].s
                ] == self.bound.obj(t)
        require(
            route.states[0] in model.initial and model.invariant(route.states[0]) is None,
            'wrong initial state for witness',
        )
        position = self.position(data)
        if via is not None:
            position['model_depth'] = position['depth']
            position['depth'] = len(commands)
            position['source'] = 'session'
        return dict(
            **position,
            states=[self.bound.obj(s) for s in route.states],
            actions=route.actions,
            codes=commands,
            same_states=same_states,
        )
