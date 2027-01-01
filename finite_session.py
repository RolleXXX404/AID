"""Bind a command journal to an explicit AID source, model and trusted readers."""

from __future__ import annotations

from dataclasses import asdict
from hashlib import sha256
import json
import re

from finite_abi import load_spec, require
from library.finite import Trace, replay
from library.finite_session import execute, reduce_failure
from tool_reports import parse, same, verify_source

FORMAT = 'aid.session'


def journal_options(parser):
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


def _readers(bound, watch):
    readers = {}
    names = {}
    for entry in watch:
        require(type(entry) is str and '=' in entry, 'expected --watch FIELD=PROC')
        field, name = entry.split('=', 1)
        require(
            re.fullmatch('[a-zA-Z_][a-zA-Z_0-9]*', field)
            and field not in ('state', 'code')
            and field not in readers,
            'expected a distinct watch field other than state or code',
        )
        readers[field] = bound.reader(name)
        names[field] = name
    return readers, names


def _header(data, expected, fmt, bound):
    """External formats can omit model metadata. They never select executable code."""
    require(type(data) is dict and data.get('format') == fmt, 'wrong session format')
    mandatory = {'version', 'source_sha256', 'mode'}
    if fmt == FORMAT:
        mandatory.update(('spec_sha256', 'initial', 'watch'))
    elif len(bound.model.initial) > 1:
        mandatory.add('initial')
    allowed = set(expected) | {'position', 'commands', 'history'}
    require(
        mandatory | {'position', 'commands', 'history'} <= data.keys() <= allowed, 'invalid session fields'
    )
    for key, value in expected.items():
        if key != 'format' and key in data:
            require(same(data[key], value), f'session mismatch in {key}')
    commands = data['commands']
    require(
        type(commands) is list
        and type(data['history']) is list
        and len(data['history']) == len(commands) + 1,
        'one frame per action plus an initial frame required',
    )
    require(
        type(data['position']) is int and 0 <= data['position'] <= len(commands), 'invalid viewing position'
    )
    return commands, data['position']


def _labels(bound, items, *, numeric):
    names = {code: label for label, code in bound.actions.items()}
    require(type(items) is list, 'expected a JSON array of commands')
    actions = []
    for i, op in enumerate(items, 1):
        if type(op) is int and op in names:
            actions.append(names[op])
        elif not numeric and type(op) is str and op in bound.actions:
            actions.append(op)
        else:
            raise ValueError(f'command {i} outside the declared alphabet')
    return tuple(actions)


def _journal(header, bound, readers, route, position):
    codes = [bound.actions[a] for a in route.actions]
    rows = []
    for i, state in enumerate(route.states):
        row = dict(state=bound.obj(state), code=0 if i == 0 else codes[i - 1])
        for key, reader in readers.items():
            row[key] = reader(state)
        rows.append(row)
    return dict(**header, position=position, commands=codes, history=rows)


def evaluate(
    raw,
    manifest,
    *,
    commands=None,
    session=None,
    session_format=None,
    step=None,
    initial=None,
    overrides=None,
    watch=(),
    shrink=None,
    rust=False,
):
    """Only explicit CLI choices determine which procedures run and with which limits."""
    bound = load_spec(verify_source(raw, rust), manifest, step=step, overrides=overrides)
    return run_bound(
        bound,
        raw,
        manifest,
        commands=commands,
        session=session,
        session_format=session_format,
        initial=initial,
        watch=watch,
        shrink=shrink,
        rust=rust,
    )


def run_bound(
    bound,
    raw,
    manifest,
    *,
    commands=None,
    session=None,
    session_format=None,
    initial=None,
    watch=(),
    shrink=None,
    rust=False,
):
    """Run on a model already checked by the model or cases frontend."""
    require((commands is None) != (session is None), 'expected commands or a session')
    require(
        session_format is None
        or session is not None
        and type(session_format) is str
        and session_format.strip()
        and session_format.isprintable(),
        '--session-format requires --session and a format name',
    )
    require(type(watch) in (list, tuple), 'expected watch bindings')
    require(
        shrink is None or type(shrink) is int and shrink >= 0, 'expected a nonnegative reduction budget'
    )
    if initial is None:
        require(len(bound.model.initial) == 1, 'select a model root with --initial')
        initial = 0
    require(type(initial) is int and 0 <= initial < len(bound.model.initial), 'invalid initial state index')
    readers, names = _readers(bound, watch)
    header = dict(
        format=FORMAT,
        version=1,
        source_sha256=sha256(raw).hexdigest(),
        spec_sha256=sha256(manifest).hexdigest(),
        mode=bound.name,
        initial=initial,
        watch=names,
    )
    report = dict(
        format='aid.session.result',
        version=1,
        step=bound.name,
        source_sha256=header['source_sha256'],
        spec_sha256=header['spec_sha256'],
        initial=initial,
        watch=names,
        actions=dict(bound.actions),
        assumptions=list(bound.assumptions),
        limits=asdict(bound.limits),
        checked_frontends=['Python', 'Rust'] if rust else ['Python'],
        interpreter='Python',
        shrink_budget=shrink,
    )
    if session is not None:
        data = parse(session)
        fmt = session_format if session_format is not None else FORMAT
        commands, position = _header(data, header, fmt, bound)
        report.update(
            session_format=fmt,
            session_sha256=sha256(session).hexdigest(),
            history_verified=False,
            spec_hash_supplied='spec_sha256' in data,
        )
    actions = _labels(bound, commands, numeric=session is not None)
    # Bind even a cut report to all supplied commands, including the
    # unexecuted suffix. Never infer the next input from a saved report.
    report['commands_sha256'] = sha256(
        json.dumps(commands, ensure_ascii=True, separators=(',', ':')).encode('ascii')
    ).hexdigest()
    if session is None:
        position = len(actions)
    execution = execute(bound.model, bound.limits, actions, initial=initial)
    report.update(
        status=execution.status,
        steps=len(execution.route.actions),
        requested=len(actions),
        attempts=execution.attempts,
        position=position,
    )
    if execution.status == 'unknown':
        return dict(report, cutoff=execution.cutoff)
    require(execution.status != 'disabled', f'disabled command at step {execution.attempts}')
    require(execution.route.actions == actions, 'session continues after its first violation')
    journal = _journal(header, bound, readers, execution.route, position)
    if session is not None:
        for i, (expected, found) in enumerate(zip(journal['history'], data['history'], strict=True)):
            require(same(expected, found), f'saved history differs at frame {i}')
        report['history_verified'] = True
    report['original'] = journal
    if bound.can_stop and execution.failure is None:
        report['can_stop'] = bound.model.can_stop(execution.route.states[-1])
    if execution.failure:
        report['failure'] = asdict(execution.failure)
        replay(bound.model, Trace(execution.route.states, actions, execution.failure))
    if shrink is not None:
        require(execution.failure is not None, '--shrink requires a reproduced violation')
        best, stats = reduce_failure(bound.model, bound.limits, actions, shrink, initial=initial)
        require(
            best.failure == execution.failure and best.route.actions[-1:] == actions[-1:],
            'changed violation or final action',
        )
        report['shrink'] = stats
        report['reduced'] = _journal(header, bound, readers, best.route, len(best.route.actions))
    return report
