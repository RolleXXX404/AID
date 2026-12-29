"""Local Z3 preprocessing measurements. No result from this module authorizes emission."""

import ctypes as C
from math import ceil
import re
from statistics import median
from time import perf_counter_ns

from objectinfo import require
from solver_bridge import CHAIN_CHECK, TIMEOUT_MS
from verification.proof import z3_api
from verification.proof_cases import split_query


def api():
    lib = z3_api()
    p, s, u, b = C.c_void_p, C.c_char_p, C.c_uint, C.c_bool
    for name, out, *args in [
        ('parse_smtlib2_string', p, p, s, u, p, p, u, p, p),
        ('mk_goal', p, p, b, b, b),
        ('ast_vector_size', u, p, p),
        ('ast_vector_get', p, p, p, u),
        ('goal_assert', None, p, p, p),
        ('goal_num_exprs', u, p, p),
        ('goal_to_string', s, p, p),
        ('mk_tactic', p, p, s),
        ('mk_params', p, p),
        ('mk_string_symbol', p, p, s),
        ('params_set_uint', None, p, p, p, u),
        ('tactic_apply_ex', p, p, p, p, p),
        ('tactic_try_for', p, p, p, u),
        ('apply_result_get_num_subgoals', u, p, p),
        ('apply_result_get_subgoal', p, p, p, u),
    ] + [
        (kind + '_' + verb + '_ref', None, p, p)
        for kind in ('ast_vector', 'goal', 'params', 'tactic', 'apply_result')
        for verb in ('inc', 'dec')
    ]:
        fn = getattr(lib, 'Z3_' + name)
        fn.restype = out
        fn.argtypes = args
    return lib


PREPROCESS = ('simplify', 'solve-eqs', 'elim-uncnstr', 'simplify', 'ctx-simplify', 'solve-eqs')


def passes(lib, data, index):
    """Measure each preprocessor on the actual goal returned by its predecessor."""
    head, parts = split_query(data)
    require(1 <= index <= len(parts) and CHAIN_CHECK.encode() in parts[index - 1], 'wrong strategy')
    task = head + f'(assert (not claim{index - 1}))\n'.encode()
    cfg = lib.Z3_mk_config()
    ctx = lib.Z3_mk_context(cfg)
    lib.Z3_del_config(cfg)
    require(ctx, 'could not create profiling context')
    refs = []

    def hold(kind, item):
        require(item is not None, kind)
        getattr(lib, f'Z3_{kind}_inc_ref')(ctx, item)
        refs.append((kind, item))
        return item

    def snapshot(step, goal, ns):
        goalstring = lib.Z3_goal_to_string(ctx, goal)
        require(goalstring and b'...' not in goalstring, 'truncated goal')
        words = sorted(set(x.decode() for x in re.findall(rb'\bm\d+_\d+\b', goalstring)))
        return dict(
            step=step, bytes=len(goalstring), terms=lib.Z3_goal_num_exprs(ctx, goal), words=words, ns=ns
        )

    try:
        expressions = hold(
            'ast_vector', lib.Z3_parse_smtlib2_string(ctx, task, 0, None, None, 0, None, None)
        )
        goal = hold('goal', lib.Z3_mk_goal(ctx, True, False, False))
        require(lib.Z3_ast_vector_size(ctx, expressions) > 0, 'missing initial assertions')
        for i in range(lib.Z3_ast_vector_size(ctx, expressions)):
            lib.Z3_goal_assert(ctx, goal, lib.Z3_ast_vector_get(ctx, expressions, i))
        rows = [snapshot('initial', goal, None)]
        for stage in PREPROCESS:
            params = hold('params', lib.Z3_mk_params(ctx))
            tactic = hold('tactic', lib.Z3_mk_tactic(ctx, stage.encode()))
            if stage == 'ctx-simplify':
                lib.Z3_params_set_uint(ctx, params, lib.Z3_mk_string_symbol(ctx, b'max_steps'), 5000)
            tactic = hold('tactic', lib.Z3_tactic_try_for(ctx, tactic, TIMEOUT_MS))
            start = perf_counter_ns()
            result = lib.Z3_tactic_apply_ex(ctx, tactic, goal, params)
            elapsed = perf_counter_ns() - start
            hold('apply_result', result)
            require(lib.Z3_apply_result_get_num_subgoals(ctx, result) == 1, 'expected a single goal')
            goal = hold('goal', lib.Z3_apply_result_get_subgoal(ctx, result, 0))
            rows.append(snapshot(stage, goal, elapsed))
        return rows
    finally:
        for kind, item in reversed(refs):
            getattr(lib, f'Z3_{kind}_dec_ref')(ctx, item)
        lib.Z3_del_context(ctx)


def profile(query, claim, rounds=24):
    lib = api()
    runs = [passes(lib, query, claim) for _ in range(rounds + 2)]
    result = []
    for group in zip(*runs, strict=True):
        records = [item.copy() for item in group]
        times = [r.pop('ns') for r in records][2:]
        row = records[0]
        require(all(r == row for r in records), 'unstable goal shape')
        if times[0] is not None:
            row.update(median_ns=median(times), p95_ns=sorted(times)[ceil(0.95 * rounds) - 1])
        result.append(row)
    return result
