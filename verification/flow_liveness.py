#!/usr/bin/env python3
"""Compare the bounded SSA state with retention of all scalar facts on the same CFG."""

from collections import Counter
from dataclasses import replace
from pathlib import Path
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]

from check import compile_with_proofs
from flow import Branch, Change, Checked, Compute, Jump, Phi, Ref, ScalarPhi, Stage, Store
from flowcheck import InvalidGraph, Verifier, verify_graph
from syntax import AidError
from test_before import order_cases
from test_history import history_cases
from test_retry_facts import edge_cases
from verification.postconditions import cases as protocols
from verification.retry_contracts import masks
from verification.system_contracts import cases as systems


def compile_case(source):
    try:
        module, proofs = compile_with_proofs(source)
        return ('OK', module.ir, proofs), module
    except AidError as ex:
        cause = getattr(ex, 'counterexample', {}).get('cause')
        return (ex.code, ex.token.line, ex.token.col, cause), None


def block_edits(block):
    boundary = {'<': '<=', '>': '>=', '<=': '<', '>=': '>', '==': '!=', '!=': '=='}
    instructions = block.instructions

    def edit(j, *new):
        return replace(block, instructions=(*instructions[:j], *new, *instructions[j + 1 :]))

    end = block.end
    if isinstance(end, Branch):
        yield replace(block, end=replace(end, yes=end.no, no=end.yes))
    elif isinstance(end, Checked):
        yield replace(block, end=replace(end, success=end.failure, failure=end.success))
    elif isinstance(end, Jump):
        yield replace(block, end=replace(end, target='entry'))
    for j, op in enumerate(instructions):
        if isinstance(op, (Phi, ScalarPhi)) and len(op.incoming) > 1:
            yield edit(j, replace(op, incoming=op.incoming[:-1]))
            new = tuple(
                (label, value)
                for (label, _), (_, value) in zip(op.incoming, reversed(op.incoming), strict=True)
            )
            yield edit(j, replace(op, incoming=new))
        if isinstance(op, Compute):
            if op.op in ('is', '!is'):
                yield edit(j, replace(op, op='!is' if op.op == 'is' else 'is'))
            if op.op in boundary:
                yield edit(j, replace(op, op=boundary[op.op]))
            if op.op == '&' and type(op.args[1].key) is int:
                yield edit(j, replace(op, args=(op.args[0], Ref(0, op.args[1].width))))
        if isinstance(op, (Stage, Store, Change)):
            yield edit(j)


def edits(graph):
    for i, block in enumerate(graph.blocks):
        for changed in block_edits(block):
            yield replace(graph, blocks=(*graph.blocks[:i], changed, *graph.blocks[i + 1 :]))


def structural(proc, graph, target, helpers):
    # A structural pass on an edited graph does not authorize emission.
    try:
        verifier = Verifier(proc, target, helpers)
        verifier.verify(graph)
        return 'accepted', verifier.budget
    except (InvalidGraph, AidError) as ex:
        return 'rejected', str(ex)


def compare(tag, cases):
    counts = Counter()
    for i, (src, status) in enumerate(cases, 1):
        actual, module = compile_case(src)
        with patch('flowcheck.last_scalar_uses', return_value=None):
            reference, _ = compile_case(src)
        if actual != reference or reference[0] != status:
            raise ValueError(f'{tag} source {i}: expected {status}, got {actual[0]}, {reference[0]}\n{src}')
        counts['sources'] += 1
        if module is None:
            continue
        counts['accepted'] += 1
        helpers = {}
        for name, proc in module.procs.items():
            graph = module.graphs[name]
            if any(isinstance(b.end, Jump) for b in graph.blocks):
                for j, changed in enumerate(edits(graph), 1):
                    result = structural(proc, changed, module.target, helpers)
                    with patch('flowcheck.last_scalar_uses', return_value=None):
                        previous = structural(proc, changed, module.target, helpers)
                    if result != previous:
                        raise ValueError(
                            f'{tag} source {i}, {name} edit {j}: {result} vs {previous}\n{src}'
                        )
                    counts['edits_' + result[0]] += 1
            if proc.internal:
                helpers[name] = verify_graph(proc, graph, module.target, helpers)
    print(f'PASS {tag}: {dict(counts)}', flush=True)
    return counts


if __name__ == '__main__':
    total = Counter()
    for generate in (edge_cases, masks, systems, protocols, history_cases, order_cases):
        total += compare(generate.__module__, generate())
    print('PASS SSA retention:', dict(total))
