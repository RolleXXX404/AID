"""Run a finite transition model whose actions and laws are checked AID procedures."""

from __future__ import annotations

import argparse
from dataclasses import asdict, replace
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

from check import compile_source
from library.finite import Field, Limits, Model, ModelError, Move, explore, replay
from model import run
from tool_reports import parse, publish, same


def require(ok, message):
    if not ok:
        raise ModelError(message)


def verify_source(raw, rust):
    module = compile_source(raw.decode('utf-8'))
    if rust:
        from verification.frontend import RUST, checked_ir

        require(RUST.is_file(), 'build the Rust frontend with cargo build --release --bin aidc-rs')

        checked_ir(raw.decode('utf-8'), module, True)
    return module


def bind(module, spec):
    mandatory = {
        'format',
        'version',
        'step',
        'fields',
        'initial',
        'actions',
        'invariants',
        'edges',
        'limits',
        'assumptions',
    }
    require(
        type(spec) is dict and mandatory <= spec.keys() <= mandatory | {'can_stop'}, 'incorrect model keys'
    )
    require(
        spec['format'] == 'aid.model' and type(spec['version']) is int and spec['version'] == 1,
        'unsupported model',
    )
    for key in ('invariants', 'edges', 'assumptions'):
        items = spec[key]
        require(
            type(items) is list
            and all(type(x) is str and x.strip() for x in items)
            and len(set(items)) == len(items),
            f'invalid {key}',
        )
    require(
        type(spec['limits']) is dict and set(spec['limits']) == {'depth', 'states', 'attempts', 'queue'},
        'expected explicit depth, states, attempts and queue',
    )
    limits = Limits(**spec['limits'])

    def lookup(name, n):
        require(type(name) is str and name, 'expected a public procedure name')
        key = module.resolve(name)
        require(
            key in module.exports and module.visible(key) and module.source_name(key) == name,
            f'expected a public procedure {name!r}',
        )
        p = module.exports[key]
        require(
            not p.internal
            and not p.fp
            and not p.workspaces
            and len(p.params) == n
            and p.result == 32
            and p.returns is None,
            f'wrong signature for {name}',
        )
        return p

    step = lookup(spec['step'], 2)
    (param, mutable), (_, command) = step.params
    record = mutable.record
    require(
        record
        and mutable.kind == 'view'
        and mutable.mode == 'edit'
        and not mutable.block
        and not mutable.buffer,
        'first argument of step must be an edit record',
    )
    require(command.kind == 'int' and command.domain is None and command.width == 32, 'action must be u32')
    names = tuple(f.name.s for f in record.fields)
    bounds = spec['fields']
    require(type(bounds) is dict and set(bounds) == set(names), 'declare the domain of every record field')
    fields = []
    for f in record.fields:
        pair = bounds[f.name.s]
        require(type(pair) is list and len(pair) == 2, 'expected [start,stop] for each field')
        field = Field(f.name.s, *pair)
        require(
            f.domain is None and f.width in (32, 64) and 0 <= field.start < field.stop <= 1 << f.width,
            f'field {f.name.s} must fit its unsigned type',
        )
        fields.append(field)

    def predicate(name, edge=False):
        proc = lookup(name, 3 if edge else 1)
        for i, (_, ty) in enumerate(proc.params):
            if i == 1:
                require(ty == command, 'middle argument of edge law must be a u32 action')
            else:
                require(
                    ty.kind == 'view'
                    and ty.mode == 'loan'
                    and not ty.block
                    and not ty.buffer
                    and ty.record == record,
                    f'{name} must borrow the same record',
                )
        return name

    invariants = tuple(predicate(x) for x in spec['invariants'])
    edges = tuple(predicate(x, True) for x in spec['edges'])
    stop = predicate(spec['can_stop']) if 'can_stop' in spec else None
    require(
        type(spec['initial']) is list
        and all(type(s) is dict and set(s) == set(names) for s in spec['initial']),
        'expected complete initial records',
    )
    actions = spec['actions']
    require(
        type(actions) is dict
        and all(type(v) is int and 0 <= v < 2**32 for v in actions.values())
        and len(set(actions.values())) == len(actions),
        'expected distinct u32 action codes',
    )
    actions = actions.copy()
    transition_name = spec['step']

    def values(state):
        return tuple(state[name] for name in names)

    def obj(state):
        return dict(zip(names, state, strict=True))

    def advance(state, label):
        out = run(module, transition_name, [obj(state), actions[label]])
        target = values(out['objects'][param.s])
        if out['result'] == 0:
            return target
        if out['result'] != 1:
            return Move(target, f'invalid status {out["result"]}')
        if target != state or any(e[0] == 'store' for e in out['events']):
            return Move(target, 'disabled action wrote state')
        return None

    def laws(names, args):
        for name in names:
            status = run(module, name, args)['result']
            if status != 0:
                return f'{name}={status}'
        return None

    def invariant(state):
        return laws(invariants, [obj(state)])

    def edge(state, label, target):
        return laws(edges, [obj(state), actions[label], obj(target)])

    def can_stop(state):
        if stop is None:
            return False
        value = run(module, stop, [obj(state)])['result']
        require(value in (0, 1), 'can_stop must return 0 or 1')
        return value == 1

    initial = tuple(values(s) for s in spec['initial'])
    return Model(tuple(fields), initial, tuple(actions), advance, invariant, edge, can_stop), limits


def evaluate(raw, manifest, *, rust=False, step=None, overrides=None):
    spec = parse(manifest)
    require(type(spec) is dict, 'expected a model object')
    if step is not None:
        require('step' in spec, 'missing step')
        spec['step'] = step
    model, limits = bind(verify_source(raw, rust), spec)
    if overrides:
        limits = replace(limits, **overrides)
    result = explore(model, limits)
    report = asdict(result)
    if result.trace:
        # The report can contain a violation only after fresh execution
        # of every action and the same final failed law.
        replay(model, result.trace)
        names = tuple(f.name for f in model.fields)
        report['trace']['states'] = [dict(zip(names, v, strict=True)) for v in result.trace.states]
    return dict(
        format='aid.model.result',
        version=1,
        source_sha256=sha256(raw).hexdigest(),
        spec_sha256=sha256(manifest).hexdigest(),
        step=spec['step'],
        assumptions=spec['assumptions'],
        actions=spec['actions'],
        interpreter='Python',
        checked_frontends=['Python', 'Rust'] if rust else ['Python'],
        **report,
    )


def main(argv):
    parser = argparse.ArgumentParser(prog='aid model', description=__doc__, allow_abbrev=False)
    parser.add_argument('source', type=Path)
    parser.add_argument('--spec', type=Path, required=True)
    parser.add_argument('--step', help='use another checked transition')
    for option in ('depth', 'states', 'attempts', 'queue'):
        parser.add_argument('--' + option, type=int)
    parser.add_argument('--rust', action='store_true', help='require identical raw LLVM IR from Rust')
    out = parser.add_mutually_exclusive_group()
    out.add_argument('-o', '--out', type=Path)
    out.add_argument('--replay', type=Path)
    args = parser.parse_args(argv)
    try:
        changes = {
            k: getattr(args, k)
            for k in ('depth', 'states', 'attempts', 'queue')
            if getattr(args, k) is not None
        }
        result = evaluate(
            args.source.read_bytes(),
            args.spec.read_bytes(),
            rust=args.rust,
            step=args.step,
            overrides=changes,
        )
        if args.replay:
            # Never take bounds or decisions from the saved report. Reproduce
            # even the order of the search and the declared assumptions.
            require(
                same(result, parse(args.replay.read_bytes())), 'report does not match the repeated search'
            )
            result['reproduced'] = True
        publish(result, args.out)
        return {'closed': 0, 'violation': 1, 'unknown': 3}[result['status']]
    except (ValueError, OSError, RuntimeError, RecursionError, subprocess.SubprocessError) as exc:
        print(exc, file=sys.stderr)
        return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
