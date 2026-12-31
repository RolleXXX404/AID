"""Bounded execution of one command sequence and reduction from its initial state."""

from __future__ import annotations

from dataclasses import dataclass

from library.finite import Failure, Limits, Model, Trace, _check, _edge, _law, replay
from library.finite_graph import Route


@dataclass(frozen=True)
class Execution:
    status: str
    route: Route
    attempts: int
    failure: Failure | None = None
    cutoff: str | None = None

    def __bool__(self):
        raise TypeError('inspect status explicitly: executed, violation, disabled or unknown')


def execute(model: Model, limits: Limits, commands: tuple[str, ...], *, initial: int = 0) -> Execution:
    """Stop at a disabled action, first failed law or budget. Never assert closure."""
    _check(isinstance(model, Model) and isinstance(limits, Limits), 'expected a model and limits')
    _check(type(initial) is int and 0 <= initial < len(model.initial), 'invalid initial state index')
    alphabet = set(model.actions)
    _check(
        type(commands) is tuple and all(type(x) is str and x in alphabet for x in commands),
        'expected a tuple of action labels from the model',
    )
    state = model.initial[initial]
    states = [state]
    unique = {state}
    attempts = 0

    def finish(status, *, failure=None, cutoff=None):
        return Execution(
            status, Route(tuple(states), commands[: len(states) - 1]), attempts, failure, cutoff
        )

    if fault := _law('invariant', model.invariant(state)):
        return finish('violation', failure=fault)
    for i, action in enumerate(commands):
        if i >= limits.depth:
            return finish('unknown', cutoff='depth')
        if attempts >= limits.attempts:
            return finish('unknown', cutoff='attempts')
        move = model.advance(state, action)
        attempts += 1
        if move is None:
            return finish('disabled')
        if fault := _edge(model, state, action, move):
            states.append(move.state)
            return finish('violation', failure=fault)
        state = move.state
        if state not in unique:
            if len(unique) >= limits.states:
                return finish('unknown', cutoff='states')
            unique.add(state)
        states.append(state)
        if fault := _law('invariant', model.invariant(state)):
            return finish('violation', failure=fault)
    return finish('executed')


def _deletions(route):
    # The last command must cause the same failure. Try removing loops
    # first. Validate every proposal by fresh execution, even on a loop.
    n = len(route.actions) - 1
    if n <= 0:
        return
    last = {s: i for i, s in enumerate(route.states[:-1])}
    loops = set()
    for i in range(n):
        j = last[route.states[i]]
        if j > i:
            loops.add((i, j))
            yield i, j
    size = n
    while True:
        for i in range(0, n, size):
            j = min(n, i + size)
            if (i, j) not in loops:
                yield i, j
        if size == 1:
            return
        size = (size + 1) // 2


def reduce_failure(
    model: Model, limits: Limits, commands: tuple[str, ...], budget: int, *, initial: int = 0
):
    """Keep the last command and failure. Local excludes all earlier single deletions.

    A budget cut while executing a candidate cannot certify its rejection.
    Count candidate executions and their transitions separately.
    """
    _check(type(budget) is int and budget >= 0, 'expected a nonnegative reduction budget')
    best = execute(model, limits, commands, initial=initial)
    _check(
        best.status == 'violation' and best.route.actions == commands,
        'expected the first violation at the end of the sequence',
    )
    attempts = accepted = steps = 0

    def finish(status, cutoff=None):
        replay(model, Trace(best.route.states, best.route.actions, best.failure))
        stats = dict(status=status, attempts=attempts, accepted=accepted, step_attempts=steps)
        if cutoff:
            stats['cutoff'] = cutoff
        return best, stats

    if not budget:
        return finish('skipped')
    while True:
        for start, end in _deletions(best.route):
            if attempts >= budget:
                return finish('unknown', 'shrink_budget')
            actions = best.route.actions
            shorter = actions[:start] + actions[end:]
            trial = execute(model, limits, shorter, initial=initial)
            attempts += 1
            steps += trial.attempts
            if trial.status == 'unknown':
                return finish('unknown', trial.cutoff)
            if (
                trial.status == 'violation'
                and trial.failure == best.failure
                and trial.route.actions == shorter
            ):
                best = trial
                accepted += 1
                break
        else:
            return finish('local')
