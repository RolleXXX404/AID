"""Small, deterministic rewrites of fully checked AID graphs."""
from __future__ import annotations

from flow import Block, Compute, Graph, Ref
from syntax import Node, Procedure


def fuse_guards(proc: Procedure, graph: Graph) -> Graph:
    """Recognize the exact pure prefix in the source; flowcheck validates the edit."""
    if not proc.body or proc.body[0].op != 'guard':
        return graph
    count = 2 if proc.body[0].args[0].op == 'in' else 3
    prefix = proc.body[:count]
    if len(prefix) != count or any(stmt.op != 'guard' for stmt in prefix):
        return graph
    returns = set()
    for stmt in prefix:
        failure = stmt.args[1]
        if (len(failure) != 1 or failure[0].op != 'return'
                or failure[0].args[0].op != 'lit'):
            return graph
        returns.add(failure[0].args[0].args[0])
    if len(returns) != 1:
        return graph

    # A name is a scalar parameter here: the prefix starts at function entry.
    conditions = tuple(stmt.args[0] for stmt in prefix)
    match conditions[:-1]:
        case (Node(_, 'in', (Node(a, 'name'), 1, limit)),):
            pass
        case (Node(_, '>=', (Node(a, 'name'), Node(_, 'lit', (1,)))),
              Node(_, '<=', (Node(b, 'name'), Node(_, 'lit', (limit,))))):
            if a.s != b.s:
                return graph
        case _:
            return graph
    match conditions[-1]:
        case Node(_, '==', (Node(_, '&', (Node(c, 'name'),
                              Node(_, '-', (Node(d, 'name'), Node(_, 'lit', (1,)))))),
                            Node(_, 'lit', (0,)))):
            if a.s != c.s or a.s != d.s or limit <= 0 or limit.bit_count() != 1:
                return graph
        case _:
            return graph

    index, ty = next((i, ty) for i, (name, ty) in enumerate(proc.params) if name.s == a.s)
    if ty.kind != 'int' or ty.domain or proc.returns:
        return graph
    args = Ref(f'p{index}', ty.width), Ref(limit, ty.width)
    last = 2 * (count - 1)
    branch = graph.blocks[last].end
    predicate = Compute(prefix[0].t, 'bounded_pow2', branch.condition, args)
    return Graph((Block('entry', (predicate,), branch), *graph.blocks[last + 1:]))
