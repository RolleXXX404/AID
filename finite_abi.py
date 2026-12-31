"""Bind the trusted model specification to one freshly checked AID module."""

from __future__ import annotations

from dataclasses import dataclass, replace
from types import MappingProxyType
from typing import TYPE_CHECKING

from library.finite import Field, Limits, Model, ModelError, Move, State
from library.finite_graph import Policy
from model import run
from syntax import Domain, Procedure
from tool_reports import parse, public_procedure

if TYPE_CHECKING:
    from check import Module


def require(ok, message):
    if not ok:
        raise ModelError(message)


def _alphabet(module, value):
    domain = None
    if type(value) is str:
        key = module.resolve(value)
        domain = module.domains.get(key)
        require(
            domain is not None
            and module.visible(key)
            and module.source_name(key) == value
            and domain.kind == 'enum'
            and domain.width == 32,
            'actions must name a visible u32 enum',
        )
        value = {t.s: n for t, n in domain.variants}
    require(
        type(value) is dict
        and value
        and all(type(v) is int and 0 <= v < 2**32 for v in value.values())
        and len(set(value.values())) == len(value),
        'expected distinct u32 action codes',
    )
    return MappingProxyType(value.copy()), domain


def _lookup(module, name, n, result=None):
    p = public_procedure(module, name)
    require(
        not p.fp
        and not p.workspaces
        and len(p.params) == n
        and p.result == 32
        and (p.returns is None or p.returns == result),
        f'wrong signature for {name}',
    )
    return p


def _command(ty, domain):
    return ty.kind == 'int' and ty.width == 32 and (ty.domain is None or ty.domain == domain)


def _loan(ty, record):
    return (
        ty.kind == 'view' and ty.mode == 'loan' and not ty.block and not ty.buffer and ty.record == record
    )


@dataclass(frozen=True)
class Bound:
    module: Module
    procedure: Procedure
    name: str
    names: tuple[str, ...]
    actions: MappingProxyType
    domain: Domain | None
    model: Model
    limits: Limits
    assumptions: tuple[str, ...]
    can_stop: str | None

    def obj(self, state: State) -> dict:
        return dict(zip(self.names, state, strict=True))

    def reader(self, name, *, command=False):
        proc = _lookup(self.module, name, 1, self.domain if command else None)
        require(
            _loan(proc.params[0][1], self.procedure.params[0][1].record),
            f'{name} must borrow the model record',
        )
        return lambda state: run(self.module, name, [self.obj(state)])['result']

    def policy(self, selector, goal):
        require(goal is not None, '--policy needs a --goal or a can_stop predicate')
        finish = self.reader(goal)
        pick = self.reader(selector, command=True)
        actions = {v: k for k, v in self.actions.items()}

        def terminal(state):
            status = finish(state)
            require(status in (0, 1), f'{goal} must return 0 or 1')
            return status == 1

        return Policy(terminal, lambda state: actions.get(pick(state)))


def bind_spec(module, spec):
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
    transition = spec['step']
    step = _lookup(module, transition, 2)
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
    actions, domain = _alphabet(module, spec['actions'])
    require(_command(command, domain), 'action must be u32 or the declared action enum')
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
        p = _lookup(module, name, 3 if edge else 1)
        for i, (_, ty) in enumerate(p.params):
            if i == 1:
                require(_command(ty, domain), 'edge law must use u32 or the declared action enum')
            else:
                require(_loan(ty, record), f'{name} must borrow the same record')
        return name

    invariants = tuple(predicate(x) for x in spec['invariants'])
    edges = tuple(predicate(x, True) for x in spec['edges'])
    stop = predicate(spec['can_stop']) if 'can_stop' in spec else None
    require(
        type(spec['initial']) is list
        and all(type(s) is dict and set(s) == set(names) for s in spec['initial']),
        'expected complete initial records',
    )

    def values(state):
        return tuple(state[name] for name in names)

    def obj(state):
        return dict(zip(names, state, strict=True))

    def advance(state, label):
        out = run(module, transition, [obj(state), actions[label]])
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
    model = Model(tuple(fields), initial, tuple(actions), advance, invariant, edge, can_stop)
    return Bound(
        module, step, transition, names, actions, domain, model, limits, tuple(spec['assumptions']), stop
    )


def load_spec(module, manifest, *, step=None, overrides=None):
    spec = parse(manifest)
    require(type(spec) is dict, 'expected a model object')
    if step is not None:
        require('step' in spec, 'missing step')
        spec['step'] = step
    bound = bind_spec(module, spec)
    if overrides:
        require(
            type(overrides) is dict and overrides.keys() <= {'depth', 'states', 'attempts', 'queue'},
            'unknown model limit',
        )
        bound = replace(bound, limits=replace(bound.limits, **overrides))
    return bound
