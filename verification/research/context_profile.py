"""Diagnostics for the shared terms of generated entry-free proof queries.

Measure the formula, never the truth of a claim. This code is not imported
by either compiler. Only accept the single-line definitions of AID's encoder.
"""

import re
from time import perf_counter_ns

from objectinfo import require
from solver_bridge import definitions
from verification.proof_cases import split_query


def costs(header):
    # Unlike the production check, follow every definition so the report
    # can identify the maximum. Bound the size of every diagnostic integer.
    cap = (1 << 63) - 1
    terms = list(definitions(header.decode('ascii')))
    require(terms, 'no word or predicate definitions')
    result = dict(definitions=len(terms))
    for op in ('ite', 'or'):
        weights = {}
        direct = 0
        for name, body in terms:
            require(name not in weights, 'repeated definition')
            refs = re.findall(r'[A-Za-z0-9_]+', body)
            count = refs.count(op)
            direct += count
            weights[name] = min(cap, count + sum(weights.get(child, 0) for child in refs))
        where = max(weights, key=weights.get)
        result[op] = dict(direct=direct, expanded=weights[where], capped=weights[where] == cap, name=where)
    return result


def expressions(lib, header, index):
    """Report Z3_goal_num_exprs on the input assertion, before any tactic."""
    task = header + f'(assert (not claim{index}))\n'.encode()
    cfg = lib.Z3_mk_config()
    ctx = lib.Z3_mk_context(cfg)
    lib.Z3_del_config(cfg)
    try:
        expressions = lib.Z3_parse_smtlib2_string(ctx, task, 0, None, None, 0, None, None)
        require(expressions, 'missing parsed assertions')
        lib.Z3_ast_vector_inc_ref(ctx, expressions)
        require(lib.Z3_ast_vector_size(ctx, expressions) == 1, 'expected a single assertion')
        goal = lib.Z3_mk_goal(ctx, True, False, False)
        require(goal, 'missing goal')
        lib.Z3_goal_inc_ref(ctx, goal)
        lib.Z3_goal_assert(ctx, goal, lib.Z3_ast_vector_get(ctx, expressions, 0))
        count = lib.Z3_goal_num_exprs(ctx, goal)
        lib.Z3_goal_dec_ref(ctx, goal)
        lib.Z3_ast_vector_dec_ref(ctx, expressions)
        return count
    finally:
        lib.Z3_del_context(ctx)


def previous_first(lib, query):
    """A timing control in a separate context. UNKNOWN is a reported failure."""
    header, checks = split_query(query)
    cfg = lib.Z3_mk_config()
    ctx = lib.Z3_mk_context(cfg)
    lib.Z3_del_config(cfg)
    try:
        require(lib.Z3_eval_smtlib2_string(ctx, header) == b'', 'unexpected header reply')
        start = perf_counter_ns()
        reply = lib.Z3_eval_smtlib2_string(ctx, checks[0])
        elapsed = perf_counter_ns() - start
        require(reply and reply.strip() in (b'unknown', b'unsat'), 'unexpected historical reply')
        return dict(claim=1, status=reply.decode('ascii').strip(), ns=elapsed)
    finally:
        lib.Z3_del_context(ctx)
