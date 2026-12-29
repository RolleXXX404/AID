#!/usr/bin/env python3
"""Explore and replay a bounded two-participant notification protocol. No network access."""

from __future__ import annotations

import argparse
from collections import deque
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from objectinfo import require
from aidllvm import version
from verification.research.protocol_abi import (
    ABI,
    RING,
    NOTIFY,
    CQ_SIZE,
    SQ_SIZE,
    Client,
    core_manifest,
    words,
)
from verification.research.protocol_steps import EXPECTED, REQUESTS, Protocol, State, members

MAX_DEPTH = 64
MAX_STATES = 100_000
PROFILES = ('suite', *EXPECTED)
COMMON = {
    'cancel_too_early',
    'cancel_wins',
    'completion_wins',
    'cancel_before_enqueue',
    'cancel_in_flight',
    'recheck_removed',
    'bits_returned',
    'signal_before_wait',
    'slot_reused',
    'reused_after_cancel',
    'out_of_order',
    'completed',
}
REQUIRED = {
    'fresh': COMMON | {'old_completion_retained'},
    'drained': COMMON | {'drain_after_cancel'},
    'shared-notify': COMMON
    | {
        'late_before_rearm',
        'late_after_rearm',
        'discarded_old_bit',
        'no_old_reply',
        'new_reply_with_old_bit',
    },
}
LEGACY_ASSUMPTIONS = [
    'Two application participants and an internal single SQ poller. Atomic lock sections and coherent cursors.',
    'Three one-shot WAITs. At most one direct CANCEL for the first tag. One direct signal of bit 1 per published request.',
    'A peer can learn each request at SQ publication through an external channel. No other writers, signals or consumers.',
    'Stable valid handles, sufficient resources, no close, faults, timer, LINK, MULTISHOT, generation or counter wrap.',
    'The drained policy requires explicit peer quiescence. No fairness, elapsed time or hardware memory ordering theorem.',
]
ASSUMPTIONS = [
    LEGACY_ASSUMPTIONS[0],
    'Three one-shot WAITs. At most one direct CANCEL for the first tag. One SIGNAL per request, or the peer can close a cancelled one-shot sender without sending.',
    LEGACY_ASSUMPTIONS[2],
    'Stable valid capabilities, sufficient resources, no faults, timer, LINK, MULTISHOT, generation or counter wrap.',
    'In shared-notify each cancellable WAIT owns an independent kernel object. The receiver closes after ACK. The sender retains a separate SIGNAL capability through send or close.',
    'Object identities are logical generations. The kernel may recycle storage after the last reference is gone and the notification word is reset.',
    LEGACY_ASSUMPTIONS[4],
]
# The report published before the repair records the unprotected policy under
# the old name. Recompute its original graph, including the stale ACK, on replay.
LEGACY_HASHES = {
    'ipc_model.py': '54b9b17bf7743ebb6c4792f73ea961cc5bbcda6ae8043fd6d108f9aa444ae136',
    'protocol_steps.py': '6cfff71033de16d5f81ebe45ecbc8d12e1ce203a87ebff73118fb19582f39c11',
    'protocol_abi.py': 'b5d095e4a94d29b04dc107261e4a24eb3785335748699fde6cf43da47dd9cc1a',
}
LEGACY_EXPECTED = {
    key: 'stale_signal' if key == 'shared-notify' else val
    for key, val in EXPECTED.items()
    if key != 'unsafe-shared'
}


def snapshot(s, protocol):
    def flow(d):
        return {'req': d.req, 'sources': members(d.sources)} if d else None

    state = {
        'sq': {'head': s.taken, 'tail': s.posted, 'unread': list(range(s.taken + 1, s.posted + 1))},
        'cq': {
            'head': s.ack.bit_count(),
            'tail': s.ack.bit_count() + len(s.cq),
            'rows': [
                {'req': c.req, 'words': words(protocol.tag(c.req), c.status), 'sources': members(c.sources)}
                for c in s.cq
            ],
        },
        'cq_used_and_reserved': s.reserved(),
        'client': {
            'owned': members(s.owned),
            'ack': members(s.ack),
            'cancel_called': s.attempted,
            'cancelled': members(s.cancelled),
            'withdraw': s.withdraw,
        },
        'poll': {'phase': s.phase, 'delivery': flow(s.poll)},
        'peer': {'sent': members(s.sent), 'delivery': flow(s.peer)},
        'pending': members(s.pending),
        'object_waiters': s.queue,
        'bit_sources': members(s.bits),
        'delivered_sources': members(s.used),
        'drained_sources': members(s.drained),
    }
    if protocol.isolated:
        rx, tx, held = s.references()
        state['objects'] = {
            'receivers': members(rx),
            'senders': members(tx),
            'held_by_kernel': members(held),
            'closed_without_signal': members(s.skipped),
            'reclaimed': members(s.released),
            'discarded_sources': members(s.discarded),
        }
    return state


def explore(protocol, depth, limit):
    root = State()
    parents = {root: None}
    # Include every examined edge, not just the short examples retained for humans.
    # State numbers follow deterministic BFS discovery order.
    numbers = {root: 0}
    graph = sha256(canonical(snapshot(root, protocol)).encode())
    todo = deque([(root, 0)])
    peaks = dict(search_queue=1, sq=0, cq=0, pending=0, reserved_and_used=0)
    coverage = {}
    visited = expanded = edges = terminal = frontier = longest = 0
    failure = None
    stopped = None
    states = []
    ids = {}

    def record(state):
        if state not in ids:
            ids[state] = len(states)
            states.append(snapshot(state, protocol))
        return ids[state]

    def path(state, final=None):
        history = [] if final is None else [final]
        while parents[state]:
            state, step = parents[state]
            history.append(step)
        return [
            {'actor': step.actor, 'op': step.op, 'data': step.data, 'after': record(step.after)}
            for step in reversed(history)
        ]

    def measure(state, h):
        nonlocal longest
        longest = max(longest, h)
        peaks['sq'] = max(peaks['sq'], state.posted - state.taken)
        peaks['cq'] = max(peaks['cq'], len(state.cq))
        peaks['pending'] = max(peaks['pending'], state.pending.bit_count())
        peaks['reserved_and_used'] = max(peaks['reserved_and_used'], state.reserved())

    record(root)
    while todo:
        current, height = todo.popleft()
        visited += 1
        moves = tuple(protocol.steps(current))
        if not moves:
            if protocol.complete(current):
                terminal += 1
                if 'completed' not in coverage:
                    coverage['completed'] = path(current)
                continue
            failure = {'kind': 'deadlock', 'trace': path(current)}
            if protocol.scenario == 'cycle':
                failure['wait_for'] = [
                    ['client', 'first CQE', 'peer'],
                    ['peer', 'permission after first ACK', 'client'],
                ]
            break
        if height >= depth:
            frontier += 1
            continue
        expanded += 1
        for step in moves:
            after = step.after
            if after not in parents and len(parents) >= limit:
                stopped = 'state_budget'
                break
            edges += 1
            if after not in numbers:
                numbers[after] = len(numbers)
                graph.update(canonical([numbers[after], snapshot(after, protocol)]).encode())
            graph.update(
                canonical(
                    [numbers[current], step.actor, step.op, step.data, numbers[after], step.fault]
                ).encode()
            )
            measure(after, height + 1)
            for label in step.coverage:
                if label not in coverage:
                    coverage[label] = path(current, step)
            error = step.fault or protocol.check_state(after)
            if error:
                failure = {'kind': error, 'trace': path(current, step)}
                parents.setdefault(after, (current, step))
                break
            if after not in parents:
                parents[after] = (current, step)
                todo.append((after, height + 1))
        peaks['search_queue'] = max(peaks['search_queue'], len(todo))
        if failure or stopped:
            break

    if frontier and not failure:
        stopped = 'depth_budget'
    status = 'VIOLATION' if failure else 'UNKNOWN' if stopped else 'BOUNDED'
    return {
        'scenario': protocol.scenario,
        'status': status,
        'cutoff': stopped,
        'graph_sha256': graph.hexdigest(),
        'stats': {
            'states': len(parents),
            'dequeued': visited,
            'expanded': expanded,
            'transitions': edges,
            'max_depth': longest,
            'terminal': terminal,
            'depth_frontier': frontier,
            'queued_at_stop': len(todo),
            'peak': peaks,
        },
        'failure': failure,
        'witnesses': coverage,
        'initial': 0,
        'trace_states': states,
    }


def source_map(artifacts, core):
    refs = {}
    for action, symbol in [('WAIT', 'post_notify'), ('ACK', 'accept_cqe'), ('retain', 'accept_cqe')]:
        record = artifacts[symbol]
        refs[action] = f'{record["file"]}:{record["line"]}'
    for path, actions in (
        (
            RING,
            {
                'take': 'take',
                'add': 'add',
                'recheck': 'recheck',
                'CANCEL': 'cancel',
                'deliver': 'deliver',
                'gone': 'deliver',
            },
        ),
        (
            NOTIFY,
            {
                'enqueue': 'arm',
                'ready': 'arm',
                'SIGNAL': 'send',
                'withdraw': 'withdraw',
                'return_bits': 'return_bits',
            },
        ),
        (ABI, {'drain': 'wait'}),
    ):
        for action, label in actions.items():
            refs[action] = f'aid-core/{path}:{core["files"][path]["lines"][label]}'
    return refs


def experiment(client, core, scenario, depth, limit, rust, *, legacy=False):
    require(type(depth) is int and 0 <= depth <= MAX_DEPTH, 'invalid depth')
    require(type(limit) is int and 1 <= limit <= MAX_STATES, 'invalid state limit')
    profiles = LEGACY_EXPECTED if legacy else EXPECTED
    require(scenario == 'suite' or scenario in profiles, 'invalid experiment name')
    cases = tuple(profiles) if scenario == 'suite' else (scenario,)
    locations = source_map(client.artifacts, core) if core else {}
    hashes = {
        name: sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
        for name in ('ipc_model.py', 'protocol_steps.py', 'protocol_abi.py')
    }
    if not legacy:
        for name in ('one_shot.rs', 'live.rs'):
            path = ROOT / 'verification/core' / name
            hashes[name] = sha256(path.read_bytes()).hexdigest()
        if core:
            locations.update(close_sender=f'aid-core/{ABI}:45', release_object=f'aid-core/{NOTIFY}:216')
    runs = []
    for case in cases:
        policy = 'unsafe-shared' if legacy and case == 'shared-notify' else case
        runs.append(dict(explore(Protocol(client, policy), depth, limit), scenario=case))
    return {
        'format': 'aid.ipc.notification',
        'version': 1 if legacy else 2,
        'core': core,
        'aid': client.artifacts,
        'llvm': version(),
        'locations': locations,
        'frontends': ['python', 'rust'] if rust else ['python'],
        'model_sha256': LEGACY_HASHES if legacy else hashes,
        'assumptions': LEGACY_ASSUMPTIONS if legacy else ASSUMPTIONS,
        'bounds': {
            'scenario': scenario,
            'depth': depth,
            'limit': limit,
            'sq': SQ_SIZE,
            'cq': CQ_SIZE,
            'participants': 2,
            'requests': len(REQUESTS),
        },
        'runs': runs,
    }


def verdict(report):
    """The control suite requires its specific witnesses. A single violation always exits 1."""
    if any(run['status'] == 'UNKNOWN' for run in report['runs']):
        return 2
    if report['bounds']['scenario'] != 'suite':
        return int(report['runs'][0]['status'] == 'VIOLATION')
    profiles = LEGACY_EXPECTED if report.get('version') == 1 else EXPECTED
    if [r['scenario'] for r in report['runs']] != list(profiles):
        return 1
    for run in report['runs']:
        reason = profiles[run['scenario']]
        if reason is None:
            if (
                run['status'] != 'BOUNDED'
                or not run['stats']['terminal']
                or not REQUIRED[run['scenario']].issubset(run['witnesses'])
            ):
                return 1
        elif not run['failure'] or run['failure']['kind'] != reason:
            return 1
    return 0


def canonical(obj):
    return json.dumps(obj, sort_keys=True, allow_nan=False, separators=(',', ':'))


def replay(report, core, require_rust):
    """Reconstruct even the search statistics. Do not execute data or source paths from a report."""
    require(
        report['format'] == 'aid.ipc.notification' and report['version'] in (1, 2),
        'unknown protocol report',
    )
    bounds = report['bounds']
    rust = 'rust' in report['frontends']
    actual = experiment(
        Client(rust or require_rust),
        core,
        bounds['scenario'],
        bounds['depth'],
        bounds['limit'],
        rust,
        legacy=report['version'] == 1,
    )
    require(canonical(report) == canonical(actual), 'protocol report does not match local replay')
    return actual


def show_trace(report, name):
    profile, _, key = name.partition('/')
    run = next((r for r in report['runs'] if r['scenario'] == profile), None)
    if run is None:
        raise ValueError('unknown trace profile')
    if key:
        trace = run['witnesses'][key]
    elif run['failure']:
        trace = run['failure']['trace']
    elif (
        profile == 'shared-notify'
        and report['version'] == 2
        and 'new_reply_with_old_bit' in run['witnesses']
    ):
        trace = run['witnesses']['new_reply_with_old_bit']
    else:
        trace = run['witnesses']['completed']
    for i, step in enumerate(trace, 1):
        after = run['trace_states'][step['after']]
        print(
            f'{i:2} {step["actor"]:<6} {step["op"]:<12} {canonical(step["data"])} '
            f'SQ={after["sq"]["head"]}/{after["sq"]["tail"]} CQ={after["cq"]["head"]}/{after["cq"]["tail"]} '
            f'{report["locations"][step["op"]]}'
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repository', type=Path, help='local Git copy of AID Core at the pinned revision')
    parser.add_argument('--rust', action='store_true', help='also compare the independent Rust IR')
    parser.add_argument('--scenario', choices=PROFILES)
    parser.add_argument('--depth', type=int)
    parser.add_argument('--max-states', type=int)
    parser.add_argument('--show', help='scenario or scenario/witness')
    output = parser.add_mutually_exclusive_group()
    output.add_argument('-o', '--output', type=Path)
    output.add_argument('--replay', type=Path)
    args = parser.parse_args()
    if args.replay and any(x is not None for x in (args.scenario, args.depth, args.max_states)):
        parser.error('replay uses the exact recorded bounds')
    try:
        core = core_manifest(args.repository)
        if args.replay:
            report = replay(json.loads(args.replay.read_text(encoding='utf-8')), core, args.rust)
            if report['version'] == 1:
                print('Historical v1 report: shared-notify is the unsafe-shared control')
            print('Replayed all states, transitions, bounds and witnesses')
        else:
            report = experiment(
                Client(args.rust),
                core,
                args.scenario or 'suite',
                32 if args.depth is None else args.depth,
                50_000 if args.max_states is None else args.max_states,
                args.rust,
            )
        for run in report['runs']:
            stats = run['stats']
            why = run['failure']['kind'] if run['failure'] else run['cutoff'] or ''
            print(
                f'{run["scenario"]:<14} {run["status"]:<10} {why:<19} depth={stats["max_depth"]} '
                f'states={stats["states"]} edges={stats["transitions"]} peak={stats["peak"]["search_queue"]}'
            )
        if args.show:
            show_trace(report, args.show)
        if args.output:
            with args.output.open('x', encoding='utf-8') as f:
                json.dump(report, f, indent=2, allow_nan=False)
                f.write('\n')
        return verdict(report)
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    sys.exit(main())
