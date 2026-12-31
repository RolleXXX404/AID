"""Optional, single-pass recording and analysis of a finite AID state graph.

Only a complete traversal returns a graph. No input from a saved graph or
distance table is trusted by the search. No transition is evaluated again.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from types import MappingProxyType

from library.finite import EdgeVisit, Limits, Model, ModelError, Result, State, StateVisit, explore


@dataclass(frozen=True)
class Route:
    states: tuple[State, ...]
    actions: tuple[str, ...]


@dataclass(frozen=True)
class Policy:
    """A goal can accept a state with enabled actions. None is an unavailable choice."""

    goal: Callable[[State], bool]
    choose: Callable[[State], str | None]

    def __post_init__(self):
        if not callable(self.goal) or not callable(self.choose):
            raise ModelError('expected a policy with a goal and an action selector')


@dataclass(frozen=True)
class Recovery:
    # The longest recovery, one cycle, or the state with an unavailable choice.
    status: str
    witness: Route
    distances: Mapping[State, int] | None = None
    unavailable: str | None = None

    def histogram(self) -> dict[int, int]:
        if self.distances is None:
            raise ModelError('no total recovery function')
        return dict(sorted(Counter(self.distances.values()).items()))


@dataclass(frozen=True)
class Graph:
    """Visits in discovery order. Parallel labels between two states are distinct."""

    visits: Mapping[State, StateVisit]
    outgoing: Mapping[State, Mapping[str, State]] | None
    recovery: Recovery | None

    def path(self, state: State) -> Route:
        if type(state) is not tuple or not all(type(v) is int for v in state) or state not in self.visits:
            raise ModelError('expected a visited state')
        states = [state]
        actions = []
        while (parent := self.visits[state].parent) is not None:
            state, action = parent
            states.append(state)
            actions.append(action)
        return Route(tuple(reversed(states)), tuple(reversed(actions)))

    def cycle(self) -> Route | None:
        """One directed cycle in the unrestricted graph, not necessarily the shortest."""
        if self.outgoing is None:
            raise ModelError('full adjacency was not requested')
        done = set()
        for start in self.visits:
            if start in done:
                continue
            states = [start]
            actions = []
            active = {start: 0}
            stack = [iter(self.outgoing[start].items())]
            while stack:
                edge = next(stack[-1], None)
                if edge is None:
                    stack.pop()
                    last = states.pop()
                    del active[last]
                    done.add(last)
                    if actions:
                        actions.pop()
                    continue
                label, target = edge
                if target in active:
                    first = active[target]
                    return Route((*states[first:], target), (*actions[first:], label))
                if target not in done:
                    active[target] = len(states)
                    states.append(target)
                    actions.append(label)
                    stack.append(iter(self.outgoing[target].items()))
        return None


def _recovery(visits, chosen, successor):
    # A vertex has at most one policy edge. Memoize lengths while walking
    # backwards from a goal or another already-solved vertex.
    distances = {s: 0 for s in visits if s not in chosen}
    for state in visits:
        position = {}
        path = []
        while state not in distances:
            if state not in successor:
                return Recovery('unavailable', Route((state,), ()), unavailable=chosen[state])
            if state in position:
                loop = path[position[state] :]
                return Recovery('cycle', Route((*loop, state), tuple(chosen[s] for s in loop)))
            position[state] = len(path)
            path.append(state)
            state = successor[state]
        n = distances[state]
        for s in reversed(path):
            n += 1
            distances[s] = n
    # Use BFS order to break ties, independently of dictionary insertion
    # order during backward propagation.
    state = max(visits, key=distances.__getitem__)
    states = [state]
    actions = []
    while distances[state]:
        actions.append(chosen[state])
        state = successor[state]
        states.append(state)
    return Recovery('terminates', Route(tuple(states), tuple(actions)), MappingProxyType(distances))


def collect(
    model: Model, limits: Limits, *, edges: bool = True, policy: Policy | None = None
) -> tuple[Result, Graph | None]:
    """Record each admitted state and optionally the adjacency or a single policy.

    With edges=False this retains O(states) data, even for many actions.
    On cutoff or violation the result stays authoritative. No incomplete
    index or policy histogram can be mistaken for a closed model.
    """
    if type(edges) is not bool or policy is not None and not isinstance(policy, Policy):
        raise ModelError('invalid graph options')
    visits = {}
    links = {} if edges else None
    chosen = {}
    successor = {}

    def visit(event: StateVisit):
        state = event.state
        visits[state] = event
        if links is not None:
            links[state] = {}
        if policy is not None and event.failure is None:
            done = policy.goal(state)
            if type(done) is not bool:
                raise ModelError('expected a boolean goal')
            if not done:
                label = policy.choose(state)
                if label is not None and (
                    type(label) is not str or not label.strip() or not label.isprintable()
                ):
                    raise ModelError('expected an action label or None')
                chosen[state] = label

    def connect(edge: EdgeVisit):
        if links is not None:
            links[edge.source][edge.action] = edge.target
        if policy is not None and chosen.get(edge.source) == edge.action:
            successor[edge.source] = edge.target

    result = explore(
        model, limits, on_state=visit, on_edge=connect if edges or policy is not None else None
    )
    if result.status != 'closed':
        return result, None
    adjacency = (
        None if links is None else MappingProxyType({s: MappingProxyType(row) for s, row in links.items()})
    )
    resolution = None if policy is None else _recovery(visits, chosen, successor)
    return result, Graph(MappingProxyType(visits), adjacency, resolution)
