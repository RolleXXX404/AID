"""Run a finite transition model whose actions and laws are checked AID procedures."""

from __future__ import annotations

import argparse
from dataclasses import asdict
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

from finite_abi import bind_spec, load_spec, require
from library.finite import explore, replay
from library.finite_graph import collect
from tool_reports import parse, publish, same, verify_source


def bind(module, spec):
    """Keep the original two-value API for callers that need only the model."""
    bound = bind_spec(module, spec)
    return bound.model, bound.limits


def _graph(bound, graph):
    ids = {s: i for i, s in enumerate(graph.visits)}
    cycle = graph.cycle()
    data = dict(
        initial=[ids[s] for s in bound.model.initial],
        states=[bound.obj(s) for s in ids],
        depths=[visit.depth for visit in graph.visits.values()],
        edges=[
            dict(source=ids[s], action=a, target=ids[t])
            for s, row in graph.outgoing.items()
            for a, t in row.items()
        ],
        cycle=None if cycle is None else dict(states=[ids[s] for s in cycle.states], actions=cycle.actions),
    )
    if graph.recovery and graph.recovery.distances is not None:
        data['policy_steps'] = [graph.recovery.distances[s] for s in ids]
    return data


def _policy(bound, selector, goal, graph):
    recovery = graph.recovery

    def path(route):
        return dict(states=[bound.obj(s) for s in route.states], actions=route.actions)

    witness = recovery.witness
    start = witness.states[0]
    data = dict(
        selector=selector,
        goal=goal,
        status=recovery.status,
        prefix=path(graph.path(start)),
        witness=path(witness),
    )
    if recovery.distances is not None:
        hist = recovery.histogram()
        data.update(
            histogram={str(n): v for n, v in hist.items()}, min_steps=min(hist), max_steps=max(hist)
        )
    elif recovery.status == 'unavailable':
        data['unavailable'] = dict(
            action=recovery.unavailable, code=bound.reader(selector, command=True)(start)
        )
    return data


def metadata(raw, manifest, rust, bound):
    report = dict(
        format='aid.model.result',
        version=1,
        source_sha256=sha256(raw).hexdigest(),
        spec_sha256=sha256(manifest).hexdigest(),
        step=bound.name,
        assumptions=list(bound.assumptions),
        actions=dict(bound.actions),
        interpreter='Python',
        checked_frontends=['Python', 'Rust'] if rust else ['Python'],
    )
    if bound.domain:
        report['action_enum'] = bound.module.source_name(bound.domain.name.s)
    return report


def evaluate(raw, manifest, *, rust=False, step=None, overrides=None, graph=False, policy=None, goal=None):
    require(type(graph) is bool, 'expected boolean graph flag')
    require(policy is not None or goal is None, '--goal requires --policy')
    bound = load_spec(verify_source(raw, rust), manifest, step=step, overrides=overrides)
    return search(bound, raw, manifest, rust, graph=graph, policy=policy, goal=goal)


def search(bound, raw, manifest, rust, *, graph=False, policy=None, goal=None):
    """Run a new search on the transition just checked by the CLI or case generator."""
    goal = bound.can_stop if goal is None else goal
    choice = None if policy is None else bound.policy(policy, goal)
    index = None
    if graph or choice is not None:
        result, index = collect(bound.model, bound.limits, edges=graph, policy=choice)
    else:
        result = explore(bound.model, bound.limits)
    report = asdict(result)
    if result.trace:
        # Even with observers installed, the primary counterexample must
        # replay against the original model and its exact failed law.
        replay(bound.model, result.trace)
        report['trace']['states'] = [bound.obj(v) for v in result.trace.states]
    if graph:
        report['graph'] = _graph(bound, index) if index is not None else None
    if choice is not None:
        report['model_status'] = result.status
        if index is not None:
            report['policy'] = _policy(bound, policy, goal, index)
            if index.recovery.status != 'terminates':
                report['status'] = 'violation'
        else:
            report['policy'] = dict(selector=policy, goal=goal, status='unchecked')
    return {**metadata(raw, manifest, rust, bound), **report}


def main(argv):
    parser = argparse.ArgumentParser(prog='aid model', description=__doc__, allow_abbrev=False)
    parser.add_argument('source', type=Path)
    parser.add_argument('--spec', type=Path, required=True)
    parser.add_argument('--step', help='use another checked transition')
    parser.add_argument(
        '--graph', action='store_true', help='include visited states and labelled edges on closure'
    )
    parser.add_argument(
        '--policy',
        metavar='NAME',
        help='require that selecting this action reaches the goal from every visited state',
    )
    parser.add_argument('--goal', metavar='NAME', help='1 at a policy goal, 0 otherwise (default can_stop)')
    session = parser.add_mutually_exclusive_group()
    session.add_argument('--commands', metavar='JSON', help='execute one list of labels or codes')
    session.add_argument(
        '--session', type=Path, help='check a command journal, including every saved frame'
    )
    parser.add_argument(
        '--initial', type=int, help='index of the selected initial state in the specification'
    )
    parser.add_argument(
        '--session-format', metavar='FORMAT', help='explicit identifier for an external journal'
    )
    parser.add_argument(
        '--watch',
        action='append',
        default=[],
        metavar='FIELD=PROC',
        help='record a checked read-only u32 observation per frame',
    )
    parser.add_argument(
        '--shrink', type=int, metavar='N', help='try up to N deletions, replaying from the selected root'
    )
    for option in ('depth', 'states', 'attempts', 'queue'):
        parser.add_argument('--' + option, type=int)
    parser.add_argument('--rust', action='store_true', help='require identical raw LLVM IR from Rust')
    out = parser.add_mutually_exclusive_group()
    out.add_argument('-o', '--out', type=Path)
    out.add_argument('--replay', type=Path)
    out.add_argument(
        '--session-out', type=Path, help='also save the verified, possibly reduced, canonical journal'
    )
    args = parser.parse_args(argv)
    try:
        changes = {
            k: getattr(args, k)
            for k in ('depth', 'states', 'attempts', 'queue')
            if getattr(args, k) is not None
        }
        raw = args.source.read_bytes()
        manifest = args.spec.read_bytes()
        options = dict(rust=args.rust, step=args.step, overrides=changes)
        if args.session is not None or args.commands is not None:
            from finite_session import evaluate as check_session

            require(
                not args.graph and args.policy is None and args.goal is None,
                'graph and policy options require a complete model search',
            )
            commands = parse(args.commands.encode()) if args.commands is not None else None
            result = check_session(
                raw,
                manifest,
                **options,
                commands=commands,
                initial=args.initial,
                watch=args.watch,
                session=args.session.read_bytes() if args.session is not None else None,
                session_format=args.session_format,
                shrink=args.shrink,
            )
            if args.session_out is not None and result['status'] != 'unknown':
                publish(result.get('reduced', result['original']), args.session_out)
        else:
            require(
                not args.watch
                and args.initial is None
                and args.session_out is None
                and args.session_format is None
                and args.shrink is None,
                'session options need --session or --commands',
            )
            result = evaluate(
                raw, manifest, **options, graph=args.graph, policy=args.policy, goal=args.goal
            )
        if args.replay:
            # Never take bounds or decisions from the saved report. Reproduce
            # even the order of the search and the declared assumptions.
            require(
                same(result, parse(args.replay.read_bytes())), 'report does not match the repeated search'
            )
            result['reproduced'] = True
        publish(result, args.out)
        return {'closed': 0, 'executed': 0, 'violation': 1, 'unknown': 3}[result['status']]
    except (ValueError, OSError, RuntimeError, RecursionError, subprocess.SubprocessError) as exc:
        print(exc, file=sys.stderr)
        return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
