"""Finite labelled transition systems with explicit budgets and replayable witnesses.

Only immutable, complete tuples of integer words are used as state keys. Model
callbacks must be pure, deterministic, total on their domain and terminating.
Every distinct nondeterministic choice needs its own action label.
"""

from __future__ import annotations

from collections import deque
from collections.abc import Callable
from dataclasses import dataclass

State = tuple[int, ...]


class ModelError(ValueError):
    """The supplied model or replay does not conform to the interface."""


def _check(rule, message):
    if not rule:
        raise ModelError(message)


def _label(x):
    return type(x) is str and bool(x.strip()) and x.isprintable()


@dataclass(frozen=True)
class Field:
    name: str
    start: int
    stop: int

    def __post_init__(self):
        _check(_label(self.name), 'expected a field name')
        _check(
            type(self.start) is int and type(self.stop) is int and self.start < self.stop,
            'expected a nonempty half-open integer domain',
        )


@dataclass(frozen=True)
class Limits:
    depth: int
    states: int
    attempts: int
    queue: int

    def __post_init__(self):
        for value in (self.depth, self.states, self.attempts, self.queue):
            _check(type(value) is int and value >= 0, 'expected a nonnegative integer budget')
        _check(self.states and self.queue, 'state and queue capacities must be positive')


@dataclass(frozen=True)
class Move:
    state: State
    fault: str | None = None


def _safe(_state):
    return None


def _allowed(_state, _action, _after):
    return None


def _must_continue(_state):
    return False


@dataclass(frozen=True)
class Model:
    fields: tuple[Field, ...]
    initial: tuple[State, ...]
    actions: tuple[str, ...]
    step: Callable[[State, str], State | Move | None]
    invariant: Callable[[State], str | None] = _safe
    edge: Callable[[State, str, State], str | None] = _allowed
    can_stop: Callable[[State], bool] = _must_continue

    def __post_init__(self):
        for seq in (self.fields, self.initial, self.actions):
            _check(type(seq) is tuple and seq, 'expected a nonempty tuple')
        _check(all(isinstance(f, Field) for f in self.fields), 'invalid field')
        _check(len({f.name for f in self.fields}) == len(self.fields), 'duplicate field')
        _check(
            all(_label(a) for a in self.actions) and len(set(self.actions)) == len(self.actions),
            'invalid or duplicate action',
        )
        for s in self.initial:
            self.validate(s)
            _check(self.outside(s) is None, 'initial state outside domain')
        _check(len(set(self.initial)) == len(self.initial), 'duplicate initial state')
        _check(
            all(callable(f) for f in (self.step, self.invariant, self.edge, self.can_stop)),
            'invalid callback',
        )

    def validate(self, state):
        _check(
            type(state) is tuple and len(state) == len(self.fields) and all(type(v) is int for v in state),
            'a state must contain one plain integer per field',
        )

    def outside(self, state):
        return next(
            (f.name for f, x in zip(self.fields, state, strict=True) if not f.start <= x < f.stop), None
        )

    def advance(self, state, action):
        target = self.step(state, action)
        if target is None:
            return None
        move = target if type(target) is Move else Move(target)
        self.validate(move.state)
        _check(move.fault is None or _label(move.fault), 'invalid transition fault')
        return move

    def blocked(self, state):
        result = self.can_stop(state)
        _check(type(result) is bool, 'can_stop must return a boolean')
        return not result


@dataclass(frozen=True)
class Failure:
    kind: str
    label: str


@dataclass(frozen=True)
class StateVisit:
    state: State
    depth: int
    parent: tuple[State, str] | None
    failure: Failure | None


@dataclass(frozen=True)
class EdgeVisit:
    source: State
    action: str
    target: State
    depth: int
    failure: Failure | None


@dataclass(frozen=True)
class Trace:
    states: tuple[State, ...]
    actions: tuple[str, ...]
    failure: Failure


@dataclass(frozen=True)
class Result:
    status: str
    limits: Limits
    depth: int
    max_transition_depth: int
    states: int
    transitions: int
    attempts: int
    queue_peak: int
    cutoff: str | None = None
    trace: Trace | None = None

    def __bool__(self):
        raise TypeError('inspect status explicitly: closed, violation or unknown')


def _law(kind, name):
    if name is None:
        return None
    _check(_label(name), 'a law must return None or a nonempty failure label')
    return Failure(kind, name)


def _edge(model, before, action, move):
    if move.fault is not None:
        return Failure('step', move.fault)
    if field := model.outside(move.state):
        return Failure('outside', field)
    return _law('edge', model.edge(before, action, move.state))


DEADLOCK = Failure('deadlock', 'no enabled action')


def _trace(parents, state, failure, last=None):
    states = [state]
    actions = []
    while parents[state] is not None:
        state, action = parents[state]
        actions.append(action)
        states.append(state)
    states.reverse()
    actions.reverse()
    if last:
        action, target = last
        states.append(target)
        actions.append(action)
    return Trace(tuple(states), tuple(actions), failure)


def explore(
    model: Model,
    limits: Limits,
    *,
    on_state: Callable[[StateVisit], None] | None = None,
    on_edge: Callable[[EdgeVisit], None] | None = None,
) -> Result:
    """Breadth-first search. A cutoff never certifies closure.

    First probe for deadlocks in *every* state of the current level. Only
    then report violations one edge deeper. Remember the first enabled
    transition, so even that edge is evaluated just once per state.

    Optional observers see the checked prefix, including a failed law. Emit
    an edge before inserting its target, even on a revisit. A probe that
    only determines whether a depth boundary is open is not a transition.
    Callbacks cannot change the verdict by returning a value. Exceptions
    abort the traversal. Only a closed result certifies a complete stream.
    """
    _check(isinstance(limits, Limits) and isinstance(model, Model), 'expected a model and limits')
    _check(all(f is None or callable(f) for f in (on_state, on_edge)), 'expected callable observers')
    parents = {}
    pending = deque()
    depth = transitions = attempts = peak = edge_depth = 0

    def result(status, *, cutoff=None, trace=None):
        return Result(
            status,
            limits,
            len(trace.actions) if trace else depth,
            edge_depth,
            len(parents),
            transitions,
            attempts,
            peak,
            cutoff,
            trace,
        )

    def insert(state, source, distance):
        nonlocal peak
        if len(parents) >= limits.states:
            return result('unknown', cutoff='states')
        if len(pending) >= limits.queue:
            return result('unknown', cutoff='queue')
        parents[state] = source
        pending.append(state)
        peak = max(peak, len(pending))
        fault = _law('invariant', model.invariant(state))
        if on_state is not None:
            on_state(StateVisit(state, distance, source, fault))
        if fault is not None:
            return result('violation', trace=_trace(parents, state, fault))
        return None

    for state in model.initial:
        if (stopped := insert(state, None, 0)) is not None:
            return stopped

    while pending:
        first = []
        for state in pending:
            for i, action in enumerate(model.actions):
                if attempts >= limits.attempts:
                    return result('unknown', cutoff='attempts')
                attempts += 1
                move = model.advance(state, action)
                if move is not None:
                    first.append((i, move))
                    break
            else:
                if model.blocked(state):
                    return result('violation', trace=_trace(parents, state, DEADLOCK))
                first.append(None)
        if depth == limits.depth and any(x is not None for x in first):
            return result('unknown', cutoff='depth')

        for probe in first:
            state = pending.popleft()
            if probe is None:
                continue
            start, saved = probe
            for i in range(start, len(model.actions)):
                action = model.actions[i]
                if i == start:
                    move = saved
                else:
                    if attempts >= limits.attempts:
                        return result('unknown', cutoff='attempts')
                    attempts += 1
                    move = model.advance(state, action)
                    if move is None:
                        continue
                transitions += 1
                edge_depth = depth + 1
                target = move.state
                # Check an incoming edge even if its destination was seen
                # earlier, including self-loops and edges back to a root.
                fault = _edge(model, state, action, move)
                if on_edge is not None:
                    on_edge(EdgeVisit(state, action, target, edge_depth, fault))
                if fault is not None:
                    return result('violation', trace=_trace(parents, state, fault, (action, target)))
                if target not in parents:
                    if (stopped := insert(target, (state, action), edge_depth)) is not None:
                        return stopped
        if pending:
            depth += 1
    return result('closed')


def replay(model: Model, trace: Trace) -> None:
    """Recompute all steps and the reported failure. Raises on any discrepancy."""
    _check(
        isinstance(trace, Trace)
        and type(trace.states) is tuple
        and type(trace.actions) is tuple
        and len(trace.states) == len(trace.actions) + 1,
        'invalid trace shape',
    )
    _check(
        isinstance(trace.failure, Failure) and _label(trace.failure.kind) and _label(trace.failure.label),
        'invalid failure',
    )
    for s in trace.states:
        model.validate(s)
    state = trace.states[0]
    _check(state in model.initial, 'unknown initial state')
    fault = _law('invariant', model.invariant(state))
    for action, expected in zip(trace.actions, trace.states[1:], strict=True):
        _check(
            fault is None and _label(action) and action in model.actions,
            'trace continues after failure or unknown action',
        )
        move = model.advance(state, action)
        _check(move is not None and move.state == expected, 'disabled or different transition')
        fault = _edge(model, state, action, move) or _law('invariant', model.invariant(expected))
        state = expected
    if (
        fault is None
        and all(model.advance(state, a) is None for a in model.actions)
        and model.blocked(state)
    ):
        fault = DEADLOCK
    _check(fault == trace.failure, 'failure did not reproduce')
