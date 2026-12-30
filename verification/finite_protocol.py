"""Differential replay on the existing two-slot IPC model. No guest or remote access."""

from dataclasses import asdict
from functools import lru_cache
import json

from library.finite import Field, Limits, Model, Move, explore, replay
from objectinfo import require
from verification.research.ipc_model import explore as specialized
from verification.research.protocol_abi import Client
from verification.research.protocol_steps import EXPECTED, Protocol, State

BOUNDS = Limits(depth=32, states=50000, attempts=16 * 50000, queue=50000)


def exercise(client, scenario):
    protocol = Protocol(client, scenario)
    reference = specialized(protocol, BOUNDS.depth, BOUNDS.states)
    # State includes all FIFO contents, in-flight operations, ghost tags
    # and ownership. Dictionary equality compares whole frozen states.
    states = [State()]
    ids = {states[0]: 0}
    labels = tuple(str(n) for n in range(16))

    @lru_cache(maxsize=1024)
    def moves(i):
        choices = tuple(protocol.steps(states[i]))
        require(len(choices) <= len(labels), 'unexamined protocol action')
        return choices

    def go(s, action):
        allowed = moves(s[0])
        index = int(action)
        if index >= len(allowed):
            return None
        m = allowed[index]
        if m.after not in ids:
            require(len(states) < BOUNDS.states, 'state representation exhausted')
            ids[m.after] = len(states)
            states.append(m.after)
        return Move((ids[m.after],), m.fault)

    model = Model(
        (Field('state', 0, BOUNDS.states),),
        ((0,),),
        labels,
        go,
        invariant=lambda s: protocol.check_state(states[s[0]]),
        can_stop=lambda s: protocol.complete(states[s[0]]),
    )
    result = explore(model, BOUNDS)
    require(result.status != 'unknown', 'budget exhausted')
    expected = EXPECTED[scenario]
    stats = reference['stats']
    record = dict(
        scenario=scenario,
        status=result.status,
        depth=result.depth,
        max_transition_depth=result.max_transition_depth,
        states=result.states,
        transitions=result.transitions,
        attempts=result.attempts,
        queue_peak=result.queue_peak,
    )
    if expected is None:
        require(
            reference['status'] == 'BOUNDED' and stats['depth_frontier'] == 0 and result.status == 'closed',
            'expected a closed graph',
        )
        require(
            (result.states, result.transitions, result.queue_peak)
            == (stats['states'], stats['transitions'], stats['peak']['search_queue']),
            'graph size changed',
        )
        require(result.max_transition_depth == stats['max_depth'], 'graph depth changed')
    else:
        require(result.status == 'violation' and reference['failure']['kind'] == expected, 'expected fault')
        failure = result.trace.failure
        require(
            (failure.kind if failure.kind == 'deadlock' else failure.label) == expected, 'wrong diagnosis'
        )
        require(result.depth == len(reference['failure']['trace']), 'different shortest path length')
        moves.cache_clear()
        replay(model, result.trace)
        trace = []
        for (i,), label, (j,) in zip(
            result.trace.states[:-1], result.trace.actions, result.trace.states[1:], strict=True
        ):
            step = moves(i)[int(label)]
            require(step.after == states[j], 'replay state changed')
            trace.append(dict(actor=step.actor, op=step.op, data=step.data, after=asdict(step.after)))
        record.update(reason=expected, trace=trace)
    print(json.dumps(record, separators=(',', ':')), flush=True)


def main():
    client = Client(True)
    print('Limits', asdict(BOUNDS), 'two slots, two participants, three requests, explicit polling steps')
    for scenario in EXPECTED:
        exercise(client, scenario)
    print('PASS same closed graphs and fault classes, shortest lengths and fresh transition replays')


if __name__ == '__main__':
    main()
