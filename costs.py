"""Static upper bounds by source location. No iteration of a counted loop here."""

from collections import Counter
from math import prod

from flow import Compute, Repeat, Step, Walk
from syntax import MAX_CALL_DEPTH, MAX_STEPS, Note


def graph_sites(graph):
    """Keep lexical copies distinct from multiplicities of runtime loops."""
    factors = []
    for block in graph.blocks:
        for inst in block.instructions:
            if isinstance(inst, Walk):
                factors.append(inst.maximum)
                yield inst.token, None, tuple(factors)
            elif isinstance(inst, Compute) and inst.op == 'call':
                yield inst.token, inst.resource, tuple(factors)
        if isinstance(block.end, (Repeat, Step)):
            factors.pop()
    if factors:
        raise ValueError('incomplete counted region')


def lines(sites, earlier):
    rows = []
    for (at, callee, factors), copies in Counter(sites).items():
        unit_calls, unit_steps = (0, 1) if callee is None else earlier(callee)
        repetitions = copies * prod(factors)
        rows.append(
            (
                at,
                dict(
                    line=at.line,
                    column=at.col,
                    callee=callee,
                    copies=copies,
                    factors=list(factors),
                    unit_calls=unit_calls,
                    unit_steps=unit_steps,
                    calls=repetitions * unit_calls,
                    steps=repetitions * unit_steps,
                ),
            )
        )
    return sorted(rows, key=lambda item: (item[0].line, item[0].col))


class Charges:
    """Diagnostics for a partially checked definition. Limits are enforced separately."""

    def __init__(self):
        self.sites = []

    def call(self, token):
        self.sites.append((token, token.s, ()))

    def close(self, start, count):
        for i in range(start, len(self.sites)):
            token, callee, factors = self.sites[i]
            self.sites[i] = token, callee, (count, *factors)

    def notes(self, functions):
        """One heaviest path. Each descendant is already included in its parent."""
        sites = self.sites
        prefix = []

        def cost(name):
            entry = functions[name]
            return 1 + entry.budget[1], entry.steps

        for _ in range(MAX_CALL_DEPTH + 1):
            rows = lines(sites, cost)
            if not rows:
                break
            token, row = max(rows, key=lambda item: item[1]['calls'])
            if not row['calls']:
                break
            callee = row['callee']
            if row['copies'] != 1:
                prefix.append(row['copies'])
            prefix.extend(row['factors'])
            multiplier = ' * '.join(map(str, prefix)) if prefix else '1'
            total = prod(prefix) * row['unit_calls']
            formula = f'{multiplier} * (1 + {row["unit_calls"] - 1}) = {total}'
            yield Note(token, f'{callee} contributes {formula} calls')
            sites = graph_sites(functions[callee].graph)


def report(module, selected=None):
    """Read back the accepted graph, including verified earlier callees."""
    from flowcheck import call_budget

    if selected is not None:
        selected = module.resolve(selected)
    budgets = {}
    steps = {}
    output = []
    for name, proc in module.procs.items():
        graph = module.graphs[name]
        depth, work = call_budget(graph, budgets, proc.call_limit)
        entries = lines(graph_sites(graph), lambda fn: (1 + budgets[fn][1], steps[fn]))
        rows = [row for _, row in entries]
        budgets[name] = depth, work
        steps[name] = sum(r['steps'] for r in rows)
        if sum(r['calls'] for r in rows) != work or steps[name] > MAX_STEPS:
            raise ValueError('inconsistent operation counts')
        if selected is not None and name != selected:
            continue
        for row in rows:
            if row['callee'] is not None:
                row['callee'] = module.source_name(row['callee'])
        output.append(
            dict(
                procedure=module.source_name(name),
                profile='compute' if proc.compute else 'default',
                depth=depth,
                calls=work,
                steps=steps[name],
                limits=dict(
                    depth=MAX_CALL_DEPTH, calls=proc.call_limit, walk=proc.walk_limit, steps=MAX_STEPS
                ),
                sites=rows,
            )
        )
    if not output:
        raise ValueError('no matching procedure')
    return output
