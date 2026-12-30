"""Finite accounting for one-shot notifications and delayed sender retirement.

This model uses the existing checked AID queue client. It does not allocate
objects in a kernel or run code from the local AID Core tree.
"""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
from dataclasses import dataclass, replace, fields
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

from objectinfo import require
from .ipc_model import MAX_DEPTH, MAX_STATES, canonical, explore
from .protocol_abi import ABI, NOTIFY, REVISION, SQ_SIZE, CQ_SIZE, Client, core_manifest
from .protocol_steps import Protocol, State, Step, REQUESTS, bit, members

NO_RESOURCES = -7
POOL = 'kernel/nucleus/src/pool.rs'
DISPATCH = 'kernel/nucleus/src/user/dispatch.rs'
CHARGE = 'kernel/nucleus/src/user/memory.rs'
PINS = {
    POOL: '9b2ee5da90d810b6a3b1792c7840c1c2c12fda1f7acb47ad90c6c0e1621ec74b',
    DISPATCH: '9180d1b4ab975653792abcca464c0e93efb69776c4c9aa5b60cea3c2812b9874',
    CHARGE: 'ad1ecc608af841865d8be8336f855cba7f938a6a7588119ae221b1c797786e90',
}
ASSUMPTIONS = [
    'Two application participants and an internal poller, atomic lock sections and coherent cursors.',
    'Three one-shot WAITs, one possible CANCEL for the first, no timers, faults or counter wrap.',
    'Only the notification budget of this protocol is modeled. The real global table has 128 slots.',
    'Successful creation, capability handoff and SQ publication are one transition. Other resources suffice.',
    'Failed creation publishes nothing. Repeated identical refusals without a refund are collapsed.',
    'Each SIGNAL permit keeps its original generation alive. Physical indices are ghost state, not ABI tags.',
    'Release can be followed by a delayed quota refund. No claim about hardware order or fairness.',
    'In stuck-sender the first peer never sends or closes after its cancelled request was acknowledged.',
]


def anchors(root):
    data = core_manifest(root)
    env = dict(os.environ, GIT_ALLOW_PROTOCOL='file', GIT_NO_LAZY_FETCH='1', GIT_TERMINAL_PROMPT='0')
    patterns = {
        ABI: ('NoResources = 7,', '-(self as i64)'),
        NOTIFY: (
            'pub const MAX_NOTIFICATIONS: usize = 128;',
            'w.bits = 0;',
            'n.state.store(FREE, Ordering::Release);',
            'quota.finish();',
        ),
        POOL: (
            'PoolError::QuotaExceeded(_) | PoolError::TooManyPools => Error::NoResources,',
            'pub fn charged(',
            'take(pool, kind)?;',
            'untake(self.pool, self.kind);',
        ),
        DISPATCH: (
            'let id = charged(pid, Quota::Notification, || {',
            'notify::create().ok_or(Error::NoResources)',
        ),
        CHARGE: ('crate::pool::charged(crate::pool::of_process(pid), kind, create)',),
    }
    for path, keywords in patterns.items():
        raw = subprocess.check_output(
            ['git', '--no-replace-objects', '-C', root.resolve(), 'cat-file', 'blob', f'{REVISION}:{path}'],
            env=env,
            timeout=30,
        )
        stamp = sha256(raw).hexdigest()
        if path in PINS:
            require(stamp == PINS[path], f'changed quota source: {path}')
            data['files'][path] = dict(sha256=stamp)
        else:
            require(stamp == data['files'][path]['sha256'], 'unbound notification source')
        lines = raw.decode('utf-8').splitlines()
        where = []
        for term in keywords:
            matches = [i for i, line in enumerate(lines, 1) if line.strip() == term]
            require(len(matches) == 1, f'{path}: expected one occurrence of {term!r}')
            where.append(matches[0])
        data['files'][path]['quota_lines'] = where
    return data


@dataclass(frozen=True, slots=True)
class Stock(State):
    charged: int = 0
    refunds: int = 0
    allocated: tuple[int, ...] = ()
    blocked: int = 0
    denied: int = 0
    held_on_denial: int = 0
    late_after_retry: bool = False

    def active(self):
        return self.issued() & ~self.released

    def identity(self, request):
        index = self.allocated[request - 1]
        return index, self.allocated[:request].count(index)


class Limited(Protocol):
    def __init__(self, client, capacity, *, stuck=False):
        super().__init__(client, 'shared-notify')
        require(type(capacity) is int and 1 <= capacity <= len(REQUESTS), 'invalid object budget')
        self.capacity = capacity
        self.stuck = stuck
        self.peak_charge = 0
        self.peak_refunds = 0
        self.parents = defaultdict(set)
        self.states = set()
        self.scenario = 'stuck-sender' if stuck else f'quota-{capacity}'

    def publish(self, s):
        if s.posted == len(REQUESTS) or s.posted - s.taken == SQ_SIZE:
            return
        req = s.posted + 1
        if req == 3 and not s.ack & bit(1):
            return
        if s.charged >= self.capacity:
            if s.blocked:
                return
            # Refuse before calling the AID SQ writer. This transition changes
            # only the state of the request that is still with the caller.
            held = bool(s.ack & s.cancelled & s.references()[1] & bit(1))
            next_state = replace(
                s,
                blocked=req,
                denied=s.denied | bit(req),
                held_on_denial=s.held_on_denial | (bit(req) if held else 0),
            )
            tags = ['refused']
            if held:
                tags.append('refused_with_old_sender')
            if s.refunds:
                tags.append('awaiting_refund')
            yield Step(
                'client', 'CREATE_refused', dict(req=req, status=NO_RESOURCES), next_state, tuple(tags)
            )
            return
        busy = {s.allocated[i - 1] for i in members(s.active())}
        index = next(i for i in range(self.capacity) if i not in busy)
        for action in super().publish(s):
            after = replace(action.after, charged=s.charged + 1, blocked=0, allocated=(*s.allocated, index))
            labels = list(action.coverage)
            if s.blocked:
                labels.append('retry_accepted')
                if s.held_on_denial & bit(req):
                    labels.append('retry_after_sender_pressure')
            if index in s.allocated:
                labels.append('storage_reused')
            yield action._replace(after=after, coverage=tuple(labels))

    def peer_steps(self, s):
        for event in super().peer_steps(s):
            if (
                self.stuck
                and s.ack & s.cancelled & bit(1)
                and (
                    event.op == 'SIGNAL'
                    and event.data['for'] == 1
                    or event.op == 'close_sender'
                    and event.data['req'] == 1
                )
            ):
                continue
            yield event

    def steps(self, s):
        # The common BFS starts from State(). Only this empty state has no
        # budget fields. dataclasses.replace preserves Stock thereafter.
        if type(s) is State:
            require(s == State(), 'missing object accounting')
            s = Stock()
        for event in super().steps(s):
            after = event.after
            labels = list(event.coverage)
            if event.op == 'release_object':
                # The physical slot is free. The earlier owner still pays
                # until the separate finish operation completes.
                after = replace(after, refunds=s.refunds | bit(event.data['req']))
            if 'late_after_rearm' in labels and s.held_on_denial & bit(3):
                after = replace(after, late_after_retry=True)
                labels.append('late_after_retry')
            if event.op == 'ACK' and event.data['accepted_as'] == 3 and s.late_after_retry:
                labels.append('confirmed_by_new_signal')
            yield self.transition(s, event._replace(after=after, coverage=tuple(labels)))
        for req in members(s.refunds):
            after = replace(s, refunds=s.refunds & ~bit(req), charged=s.charged - 1)
            yield self.transition(s, Step('kernel', 'refund', dict(req=req), after, ('credit_returned',)))

    def transition(self, s, event):
        after = event.after
        fault = event.fault
        self.states.update((s, after))
        self.parents[after].add(s)
        if event.op == 'CREATE_refused':
            if (
                s.charged != self.capacity
                or event.data['status'] != NO_RESOURCES
                or any(
                    getattr(s, f.name) != getattr(after, f.name)
                    for f in fields(Stock)
                    if f.name not in ('blocked', 'denied', 'held_on_denial')
                )
            ):
                fault = 'changed_state_on_refusal'
        elif event.op == 'WAIT':
            if s.charged >= self.capacity or (s.blocked and s.blocked != event.data['req']):
                fault = 'admission_over_budget'
        elif event.op == 'refund' and not s.refunds & bit(event.data['req']):
            fault = 'unearned_credit'
        if after.allocated[: s.posted] != s.allocated:
            fault = 'changed_object_identity'
        data = dict(
            event.data,
            charged_before=s.charged,
            charged=after.charged,
            waiting=after.blocked,
            refunds=members(after.refunds),
            retained=members(after.references()[1]),
            live=members(after.active()),
        )
        req = event.data.get('req') or event.data.get('for') or event.data.get('accepted_as')
        if req and req <= after.posted:
            data['object'] = after.identity(req)
        return event._replace(data=data, fault=fault)

    def recovery(self, expected):
        """Check existence of a successful retry from every blocked state.

        This traversal does not assume a time limit or that the peer must
        run. A permanently absent sender has a separate negative scenario.
        """
        require(len(self.states) == expected, 'incomplete recovery graph')
        summary = {}
        for req in REQUESTS[1:]:
            waiting = {s for s in self.states if s.blocked == req}
            found = {}
            pending = deque()
            for state in self.states:
                if state.posted != req or state.blocked:
                    continue
                for src in self.parents[state]:
                    if src in waiting and src not in found:
                        found[src] = 1
                        pending.append(src)
            while pending:
                state = pending.popleft()
                for src in self.parents[state]:
                    if src in waiting and src not in found:
                        found[src] = found[state] + 1
                        pending.append(src)
            summary[str(req)] = dict(
                blocked=len(waiting),
                recoverable=len(found),
                longest_shortest_retry=max(found.values(), default=0),
            )
        return summary

    def complete(self, s):
        return super().complete(s) and not (s.blocked or s.charged or s.refunds)

    def check_state(self, s):
        fault = super().check_state(s)
        if fault:
            return fault
        if s.refunds & ~s.released or not 0 <= s.charged <= self.capacity:
            return 'invalid_refund'
        if s.charged != (s.active() | s.refunds).bit_count():
            return 'wrong_charge'
        self.peak_charge = max(self.peak_charge, s.charged)
        self.peak_refunds = max(self.peak_refunds, s.refunds.bit_count())
        if len(s.allocated) != s.posted or any(not 0 <= v < self.capacity for v in s.allocated):
            return 'missing_allocation'
        if len({s.allocated[i - 1] for i in members(s.active())}) != s.active().bit_count():
            return 'recycled_live_slot'
        if s.blocked and (s.blocked != s.posted + 1 or not s.denied & bit(s.blocked)):
            return 'lost_retry'
        if s.held_on_denial & ~s.denied or s.denied & ~(s.issued() | (bit(s.blocked) if s.blocked else 0)):
            return 'invalid_retry_history'
        return None


SCENARIOS = ('quota-1', 'quota-2', 'quota-3', 'stuck-sender', 'unsafe-shared')
COMMON = {
    'completed',
    'storage_reused',
    'credit_returned',
    'reused_after_cancel',
    'no_old_reply',
    'cancel_in_flight',
}
PRESSURE = {'refused', 'refused_with_old_sender', 'retry_after_sender_pressure', 'awaiting_refund'}


def experiment(client, core, depth, limit, rust):
    require(type(depth) is int and 0 <= depth <= MAX_DEPTH, 'invalid depth')
    require(type(limit) is int and 1 <= limit <= MAX_STATES, 'invalid state limit')
    runs = []
    for capacity, stuck in ((1, False), (2, False), (3, False), (1, True)):
        machine = Limited(client, capacity, stuck=stuck)
        run = explore(machine, depth, limit)
        run['capacity'] = capacity
        if run['status'] == 'BOUNDED':
            run['recovery'] = machine.recovery(run['stats']['states'])
        run['stats']['peak'].update(charged=machine.peak_charge, outstanding_refunds=machine.peak_refunds)
        runs.append(run)
    runs.append(explore(Protocol(client, 'unsafe-shared'), depth, limit))
    return dict(
        format='aid.ipc.notification.quota',
        version=1,
        bounds=dict(
            depth=depth, limit=limit, requests=len(REQUESTS), participants=2, sq=SQ_SIZE, cq=CQ_SIZE
        ),
        sources={
            file: sha256(Path(__file__).with_name(file).read_bytes()).hexdigest()
            for file in ('ipc_model.py', 'protocol_steps.py', 'protocol_abi.py', 'quota.py')
        },
        frontends=['python', 'rust'] if rust else ['python'],
        client=client.artifacts,
        core=core,
        assumptions=ASSUMPTIONS,
        runs=runs,
    )


def verdict(report):
    """A cutoff is always inconclusive, including for the negative controls."""
    runs = report['runs']
    if any(row['status'] == 'UNKNOWN' for row in runs):
        return 2
    if tuple(r['scenario'] for r in runs) != SCENARIOS:
        return 1
    for cap, row in enumerate(runs[:3], 1):
        stats = row['stats']
        hits = set(row['witnesses'])
        recovery = row.get('recovery', {})
        if set(recovery) != {'2', '3'} or any(r['recoverable'] != r['blocked'] for r in recovery.values()):
            return 1
        if (
            row['status'] != 'BOUNDED'
            or row['failure']
            or row['cutoff']
            or not stats['terminal']
            or stats['peak']['charged'] != cap
            or stats['states'] != stats['dequeued']
            or stats['depth_frontier']
            or stats['queued_at_stop']
            or not COMMON <= hits
        ):
            return 1
        if cap < 3 and not PRESSURE <= hits:
            return 1
        if cap == 2 and not {'late_after_retry', 'confirmed_by_new_signal'} <= hits:
            return 1
        if cap == 3 and 'refused' in hits:
            return 1
    for row, kind in zip(runs[3:], ('deadlock', 'stale_signal'), strict=True):
        if row['status'] != 'VIOLATION' or (row['failure'] or {}).get('kind') != kind:
            return 1
    last = runs[3]['failure']['trace'][-1]
    if last['data']['waiting'] != 2 or tuple(last['data']['retained']) != (1,):
        return 1
    return 0


def replay(stored, core, rust=False):
    require(
        stored.get('format') == 'aid.ipc.notification.quota' and stored.get('version') == 1,
        'unsupported quota report',
    )
    bounds = stored['bounds']
    paired = 'rust' in stored['frontends']
    actual = experiment(Client(rust or paired), core, bounds['depth'], bounds['limit'], paired)
    require(canonical(stored) == canonical(actual), 'quota evidence changed on replay')
    return actual


def trace(report, selection):
    scenario, _, key = selection.partition('/')
    require(scenario in SCENARIOS, 'unknown quota scenario')
    row = report['runs'][SCENARIOS.index(scenario)]
    if not key and row['failure']:
        steps = row['failure']['trace']
    else:
        key = key or ('confirmed_by_new_signal' if scenario == 'quota-2' else 'completed')
        require(key in row['witnesses'], 'no such witness at this budget')
        steps = row['witnesses'][key]
    for i, step in enumerate(steps, 1):
        state = row['trace_states'][step['after']]
        print(
            f'{i:2} {step["actor"]:<7} {step["op"]:<17} {canonical(step["data"])} '
            f'SQ={state["sq"]["head"]}/{state["sq"]["tail"]} CQ={state["cq"]["head"]}/{state["cq"]["tail"]}'
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repository', type=Path)
    parser.add_argument('--depth', type=int)
    parser.add_argument('--max-states', type=int)
    parser.add_argument('--rust', action='store_true')
    parser.add_argument('--show', metavar='SCENARIO[/WITNESS]')
    dest = parser.add_mutually_exclusive_group()
    dest.add_argument('-o', '--output', type=Path)
    dest.add_argument('--replay', type=Path)
    args = parser.parse_args()
    if args.replay and (args.depth is not None or args.max_states is not None):
        parser.error('replay uses the saved limits')
    try:
        core = anchors(args.repository)
        if args.replay:
            report = replay(json.loads(args.replay.read_text(encoding='ascii')), core, args.rust)
            print('PASS exact five-scenario replay')
        else:
            report = experiment(
                Client(args.rust),
                core,
                40 if args.depth is None else args.depth,
                MAX_STATES if args.max_states is None else args.max_states,
                args.rust,
            )
        if args.output:
            require(
                not args.output.resolve().is_relative_to(args.repository.resolve()),
                'the quota report must stay outside the kernel tree',
            )
            with args.output.open('x', encoding='ascii') as out:
                out.write(canonical(report) + '\n')
        for run in report['runs']:
            detail = (run['failure'] or {}).get('kind') or run['cutoff'] or '-'
            print(run['scenario'], run['status'], detail, canonical(run['stats']))
        if args.show:
            trace(report, args.show)
        return verdict(report)
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as err:
        print(f'quota experiment incomplete: {err}', file=sys.stderr)
        return 2


if __name__ == '__main__':
    sys.exit(main())
