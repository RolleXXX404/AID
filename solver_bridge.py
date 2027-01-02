"""Z3 C API adapter for AID bit-vectors and explicit floating profiles."""

from __future__ import annotations

import ctypes as C
import re
import sys
from time import perf_counter_ns

TIMEOUT_MS = 5000
FP_CHECK = '(check-sat-using (then simplify fpa2bv simplify solve-eqs qfbv))'
# After an imported symbolic prefix, each static position has a separate
# implication. Let one query split its at most eight possible failures.
FP_MEMBER_CHECK = (
    '(check-sat-using (then (or-else split-clause skip) simplify propagate-values solve-eqs '
    'simplify fpa2bv simplify solve-eqs qfbv))'
)
# Propagate equality of rounded words first. An undecided propositional
# abstraction falls through to the complete IEEE equations in the same check.
LEGACY_POINT_CHECK = (
    '(check-sat-using (or-else (then simplify bit-blast sat fail-if-undecided) '
    '(then (or-else split-clause skip) simplify solve-eqs propagate-values propagate-bv-bounds simplify '
    'fpa2bv simplify solve-eqs ackermannize_bv simplify bit-blast sat)))'
)
FP_POINT_CHECK = (
    '(check-sat-using (or-else (then simplify bit-blast sat fail-if-undecided) '
    '(then (or-else split-clause skip) simplify propagate-values solve-eqs propagate-values '
    'propagate-bv-bounds simplify fpa2bv simplify solve-eqs ackermannize_bv simplify bit-blast sat)))'
)
FP_CAST_CHECK = (
    '(check-sat-using (then simplify (or-else (then sat-preprocess fail-if-undecided) skip) '
    'ctx-simplify aig simplify ctx-simplify fpa2bv simplify solve-eqs ackermannize_bv simplify bit-blast sat))'
)


class SolverError(RuntimeError):
    pass


class Infeasible(SolverError):
    pass


class Unknown(SolverError):
    """The solver returned UNKNOWN. None denotes the single entry check."""

    def __init__(self, index, reason=None):
        self.index = index
        self.reason = reason
        where = 'entry feasibility' if index is None else f'claim {index + 1}'
        super().__init__(f'unknown on {where}' + (f' ({reason})' if reason else ''))


# These are the scalar headers emitted by the compilers. Only inspect the
# header of each line, never try to parse a term or an external SMT dialect.
_WORD = re.compile(
    r'^\((?:declare-const ([a-z][a-z0-9_]*)|define-fun ([a-z][a-z0-9_]*) \(\)) '
    r'(?:\(_ BitVec (32|64)\)|Bool(?=[) ]))',
    re.MULTILINE,
)
_ITEM = re.compile(r'\s*\(\s*([a-z][a-z0-9_]*)\s+(?:#x([0-9a-fA-F]+)|(true|false))\s*\)')


def decode_model(program, names, model):
    """Consume one complete get-value response with the actual SMT word widths."""
    expected = set(names)
    widths = {}
    for match in _WORD.finditer(program):
        key = match[1] or match[2]
        if key in expected:
            if key in widths:
                raise SolverError('duplicate counterexample declaration')
            widths[key] = int(match[3] or 1)
    if not names or len(expected) != len(names) or widths.keys() != expected:
        raise SolverError('invalid counterexample declarations')
    if not (model.startswith('(') and model.endswith(')')):
        raise SolverError('malformed counterexample list')
    values = {}
    cursor = 1
    while match := _ITEM.match(model, cursor):
        key, digits, truth = match.groups()
        if key in values or widths.get(key) != (1 if truth else 4 * len(digits)):
            raise SolverError('unexpected, repeated or incorrectly sized counterexample value')
        values[key] = int(truth == 'true') if truth else int(digits, 16)
        cursor = match.end()
    if model[cursor:-1].strip() or cursor >= len(model) or values.keys() != expected:
        raise SolverError('incomplete or malformed counterexample')
    return values


# Fixed strategy for nonliteral products with double-width overflow checks.
# Phase selection only affects search. No input bits are fixed by assertions.
PRODUCT_CHECK = (
    '(check-sat-using (then simplify propagate-values solve-eqs (using-params smt :phase_selection 0)))'
)
BOUNDED_CONTEXT = '(check-sat-using (then (using-params ctx-simplify :max-steps 5000) solve-eqs qfbv))'
DIVISION_CHECK = '(check-sat-using (then simplify (using-params ctx-simplify :max-steps 5000) solve-eqs qfbv))'
# Simplify reconverging Boolean paths before bit-blasting word products.
# This tactic is selected before the first check. It never retries UNKNOWN.
PRODUCT_JOINS = '(check-sat-using (then (using-params simplify :elim-and true) aig qfbv))'
# The only claims concern loop entry and preservation. Word arithmetic
# may enter through coverage alone. Keep the full query, including exits.
INDUCTION_DIVISION = '(check-sat-using (then simplify solve-eqs smt))'
MATRIX_EXTREMA = '(check-sat-using (then (using-params simplify :bv-sort-ac true) solve-eqs qfbv))'
CHAIN_CHECK = (
    '(check-sat-using (then simplify solve-eqs elim-uncnstr simplify '
    '(using-params ctx-simplify :max-steps 5000) solve-eqs qfbv))'
)
CONTEXT_CHECK = '(check-sat-using (then ctx-simplify solve-eqs qfbv))'
FLAT_CHECK = '(check-sat-using (then simplify solve-eqs qfbv))'
SPLIT_CHECK = (
    '(check-sat-using (then simplify (using-params simplify :elim-and true) '
    '(or-else split-clause skip) simplify solve-eqs qfbv))'
)
_DENSE_SELECTS = 512
_MIN_CLAIMS = 8
_SYMBOL = re.compile(r'[A-Za-z0-9_]+')
_PRODUCT_DEPTH = 16
_PRODUCT_OR_COUNT = 32


def definitions(program):
    """Names occur after their dependencies in generated SMT-LIB."""
    for line in program.splitlines():
        if line.startswith('(define-fun '):
            name, _, body = line.removeprefix('(define-fun ').partition(' ')
            yield name, body


def repeated_signed_division(program):
    """Identical full definition bodies, including width and signed opcode.

    Only select a tactic. The operands and every guard remain in the query.
    """
    if '(bvsrem ' not in program and '(bvsdiv ' not in program:
        return False
    seen = set()
    for _, body in definitions(program):
        term = body.removeprefix('() (_ BitVec ').partition(') ')[2]
        if body.startswith('() (_ BitVec ') and term.startswith(('(bvsrem ', '(bvsdiv ')):
            if body in seen:
                return True
            seen.add(body)
    return False


def long_product(program):
    """Measure dependent definitions containing multiplication, not their total."""
    if program.count('(bvmul ') < _PRODUCT_DEPTH:
        return False
    depth = {}
    for name, body in definitions(program):
        parents = (depth.get(s, 0) for s in _SYMBOL.findall(body))
        value = max(parents, default=0) + int('(bvmul ' in body)
        if value >= _PRODUCT_DEPTH:
            return True
        if value:
            depth[name] = value
    return False


def multiplies_difference(program):
    """A constant minus a computed word later feeds a product."""
    if '(bvsub (_ bv' not in program or '(bvmul ' not in program:
        return False
    differences = set()
    for name, body in definitions(program):
        if '(bvmul ' in body and not differences.isdisjoint(_SYMBOL.findall(body)):
            return True
        # A let binding may give an existing term another name. Follow only
        # exact word aliases, never an expression that happens to refer to it.
        alias = re.fullmatch(r'\(\) \(_ BitVec \d+\) ([A-Za-z0-9_]+)\)', body)
        if '(bvsub (_ bv' in body or (alias and alias[1] in differences):
            differences.add(name)
    return False


def large_context(program):
    """Estimate repeated visits to selections and joins in the shared DAG.

    The encoder writes each definition on one line after its dependencies.
    In a chain of diamonds the reachability predicate can double at every
    join even when the previous scalar appears only once. Give each kind
    its own budget. This is only a tactic hint, never a proof result.
    """
    weights = {}
    for name, body in definitions(program):
        selects = joins = 0
        for symbol in _SYMBOL.findall(body):
            if symbol == 'ite':
                selects += 1
            elif symbol == 'or':
                joins += 1
            elif symbol in weights:
                a, b = weights[symbol]
                selects += a
                joins += b
            if selects > 1024 or joins > 1024:
                return True
        if selects or joins:
            weights[name] = selects, joins
    return False


def check_command(program):
    if program.startswith('(set-logic QF_FPBV)'):
        if any(f'; aid: {tag}\n' in program for tag in ('fp pointwise', 'guarded FP loop', 'scalar quotients')):
            return FP_POINT_CHECK
        # A guard can decide an exit before the product or its conversion
        # is evaluated. Discard partial Boolean preprocessing: conversion
        # goals still need the exact FP/BV terms. One solver request/budget.
        if '(fp.mul ' in program and ('(_ fp.to_ubv ' in program or '(_ fp.to_sbv ' in program):
            return FP_CAST_CHECK
        if '; aid: fp prefix members\n' in program:
            return FP_MEMBER_CHECK
        return FP_CHECK
    # Only the optional matrix checker emits this marker. Canonicalize
    # commutative BV operations before comparing clamped products.
    if '; aid: matrix clamped products\n' in program:
        return MATRIX_EXTREMA
    # Keep the optional Rust experiment's exported command on the C adapter.
    if '; aid: external prefix experiment\n' in program:
        return '(check-sat-using qfbv)'
    # Constant projections have already discarded disjoint sites. Repeated
    # contextual visits to the remaining guards are expensive on long histories.
    if '; aid: indexed history\n' in program and '; aid: symbolic product\n' not in program:
        return '(check-sat-using qfbv)'
    # Contextual simplification propagates the selected branch into nested
    # scalar phis before bit-blasting word-sized sums. Keep QF_BV and timeout.
    scalar = '; aid: scalar joins\n' in program
    if scalar or '; aid: event order\n' in program:
        if (scalar and '; aid: induction only\n' in program and '; aid: event order\n' not in program
                and '; aid: symbolic product\n' not in program and '(bvsdiv ' in program
                and '(bvmul ' in program):
            return INDUCTION_DIVISION
        large = large_context(program)
        # A long sequence of independent joins can also be costly even
        # when explicit sharing has avoided an exponential expansion.
        if (
            scalar
            and '(bvmul ' in program
            and '; aid: symbolic product\n' not in program
            and (large or program.count('(or ') >= _PRODUCT_OR_COUNT)
        ):
            return PRODUCT_JOINS
        # A dense event history can be expensive well before either expanded
        # path counter exceeds 1024. Bound preprocessing, not the proof.
        if large or ('; aid: event order\n' in program and program.count('(ite ') >= 64):
            return BOUNDED_CONTEXT
        # Repeated contextual visits to the same exit selections dominate
        # dense integer record updates. Products and histories keep their
        # existing strategies. This changes neither claims nor assumptions.
        if (
            scalar and '; aid: event order\n' not in program
            and '(bvmul ' not in program
            and program.count('(define-fun claim') >= _MIN_CLAIMS
            and program.count('(ite ') >= _DENSE_SELECTS
        ):
            return FLAT_CHECK
        return CONTEXT_CHECK
    if '; aid: symbolic product\n' in program:
        return PRODUCT_CHECK
    # Bounded contextual simplification can eliminate common scale factors
    # and equal operands before bit-blasting unsigned division.
    if '(bvudiv ' in program and '(bvmul ' in program:
        return DIVISION_CHECK
    if long_product(program):
        return CHAIN_CHECK
    if multiplies_difference(program):
        return '(check-sat-using (then simplify solve-eqs simplify qfbv))'
    if repeated_signed_division(program):
        return DIVISION_CHECK
    return '(check-sat)'


def plan_command(program, width):
    """Choose one tactic before solving, using the widest actual group."""
    basic = check_command(program)
    if width <= 1 or not program.startswith('(set-logic QF_BV)'):
        return basic
    claims = program.count('(define-fun claim')
    if claims < _MIN_CLAIMS:
        return basic
    # A split is internal to one check on the full refutation. If no clause
    # can be split, skip is the identity tactic. qfbv still has to decide it.
    if basic == CHAIN_CHECK:
        return SPLIT_CHECK
    if basic == '(check-sat)' and program.count('(ite ') >= max(_DENSE_SELECTS, 32 * claims):
        return SPLIT_CHECK
    if (
        width >= 6 and basic == BOUNDED_CONTEXT
        and '; aid: event order\n' in program and '; aid: scalar joins\n' not in program
        and not large_context(program)
        and any(body.count('(ite ') >= 8 for _, body in definitions(program))
    ):
        return SPLIT_CHECK
    return basic


def widest(windows):
    return max((stop - start for start, stop in windows), default=1) if windows else 1


def version():
    lib = C.CDLL('libz3.so.4')
    lib.Z3_get_full_version.argtypes = []
    lib.Z3_get_full_version.restype = C.c_char_p
    return lib.Z3_get_full_version().decode('ascii')


def strategy(program, mode='default'):
    if mode == 'default':
        return check_command(program)
    if mode == 'simplify':
        if program.startswith('(set-logic QF_FPBV)'):
            return '(check-sat-using (then simplify fpa2bv simplify bit-blast sat))'
        return '(check-sat-using (then simplify solve-eqs simplify qfbv))'
    raise SolverError('unsupported solver strategy')


def solve(program, count, names, *, mode='default', timings=None):
    """Check all obligations in source order. No positive result on solver errors."""
    return _check(program, range(count), names, mode=mode, timings=timings)


def groups(count, leading, size):
    """Partition a checked list, keeping all call requirements separate."""
    if (
        any(type(n) is not int for n in (count, leading, size))
        or not 1 <= size <= 8
        or count < 1
        or not 0 <= leading <= count
    ):
        raise SolverError('invalid proof grouping')
    if size == 1 or count - leading < 2:
        return None
    return tuple((i, i + 1) for i in range(leading)) + tuple(
        (i, min(i + size, count)) for i in range(leading, count, size)
    )


def shared_premises(program, stop):
    """Only factor a common guard that already protects every claim.

    The encoder emits exactly one definition per line. A marker on its
    own cannot introduce an assumption into an ordinary claim.
    """
    if '; aid: scoped premises\n' not in program or '(define-fun premises () Bool ' not in program:
        return False
    count = 0
    for line in program.splitlines():
        if line.startswith('(define-fun claim'):
            if not line.startswith(f'(define-fun claim{count} () Bool (=> premises '):
                return False
            count += 1
    return count >= stop > 0


def selector(first, stop, *, shared=False):
    if stop == first + 1:
        return f'claim{first}'
    group = '(and ' + ' '.join(f'claim{i}' for i in range(first, stop)) + ')'
    # Each member is H => Ci. The group's only possible failures satisfy
    # H already. Make H available to value propagation before disjunction.
    return f'(=> premises {group})' if shared else group


def refutation(first, stop, check, shared):
    if check == FP_MEMBER_CHECK and stop - first > 1:
        # De Morgan, including the complete definedness and coverage of
        # each claim. No global selection of one ordinal for all members.
        return '(or ' + ' '.join(f'(not claim{i})' for i in range(first, stop)) + ')'
    return f'(not {selector(first, stop, shared=shared)})'


def grouped_queries(program, windows, *, command=None):
    check = command if command is not None else plan_command(program, widest(windows))
    shared = shared_premises(program, windows[-1][1])
    return program + ''.join(
        f'(push 1)\n(assert {refutation(a, b, check, shared)})\n{check}\n(pop 1)\n' for a, b in windows
    )


def solve_grouped(program, count, names, size, leading, *, timings=None):
    """Return a physical query index. Only singleton checks can diagnose a clause."""
    windows = groups(count, leading, size)
    if windows is None:
        return solve(program, count, names, timings=timings)
    return _check(program, range(len(windows)), names, windows=windows, timings=timings)


def solve_span(program, first, stop, names):
    """After group SAT, locate the first failing member in a fresh context."""
    return _check(program, range(first, stop), names)


def replay_claim(program, index, names):
    """Reproduce one already rejected claim. Never used to authorize emission."""
    return _check(program, range(index, index + 1), names)


def _check(program, indices, names, *, mode='default', timings=None, windows=None):
    if (
        not indices
        or indices.start < 0
        or not names
        or any(type(name) is not str or not re.fullmatch('[a-z][a-z0-9_]*', name) for name in names)
        or len(set(names)) != len(names)
    ):
        raise SolverError('invalid postcondition query')
    try:
        lib = C.CDLL('libz3.so.4')
        ptr, string = C.c_void_p, C.c_char_p
        handler_type = C.CFUNCTYPE(None, ptr, C.c_int)
        for key, restype, *args in [
            ('mk_config', ptr),
            ('del_config', None, ptr),
            ('mk_context', ptr, ptr),
            ('del_context', None, ptr),
            ('set_error_handler', None, ptr, handler_type),
            ('eval_smtlib2_string', string, ptr, string),
        ]:
            fn = getattr(lib, 'Z3_' + key)
            fn.argtypes, fn.restype = args, restype
    except (AttributeError, OSError) as exc:
        raise SolverError('postconditions require libz3.so.4 with the Z3 C API') from exc

    errors = []
    handler = handler_type(lambda _ctx, code: errors.append(code))
    cfg = lib.Z3_mk_config()
    ctx = lib.Z3_mk_context(cfg)
    lib.Z3_del_config(cfg)
    if not ctx:
        raise SolverError('Z3 context creation failed')

    def request(text):
        output = lib.Z3_eval_smtlib2_string(ctx, text.encode('ascii'))
        if errors or output is None:
            raise SolverError('Z3 rejected the generated query')
        try:
            answer = output.decode('ascii').strip()
        except UnicodeDecodeError as exc:
            raise SolverError('invalid solver response encoding') from exc
        if '(error' in answer:
            raise SolverError('Z3 reported an error')
        return answer

    def unknown(index):
        # Ask the same context before pop. The diagnostic must survive a
        # missing reason, and this never re-executes the original query.
        try:
            response = request('(get-info :reason-unknown)')
        except SolverError:
            return Unknown(index)
        match = re.fullmatch(r'\(:reason-unknown\s+"([ -~]{1,256})"\)', response)
        reason = match[1] if match and match[1] != 'no reason given' else None
        return Unknown(index, reason)

    def timed(text, phase, command, index=None):
        begin = perf_counter_ns()
        try:
            answer = request(text)
        except SolverError:
            timings.append(dict(phase=phase, status='error', ns=perf_counter_ns() - begin, command=command))
            raise
        info = dict(
            phase=phase,
            command=command,
            ns=perf_counter_ns() - begin,
            bytes=len(text),
            status=answer if answer in ('sat', 'unsat', 'unknown') else 'invalid',
        )
        if index is not None:
            info['claim'] = index + 1
        timings.append(info)
        return answer

    try:
        lib.Z3_set_error_handler(ctx, handler)
        initial = (
            timed(program, 'entry', next(line for line in program.splitlines() if '(check-sat' in line))
            if timings is not None and '(check-sat' in program
            else request(program)
        )
        if '(check-sat' in program:
            if initial == 'unsat':
                raise Infeasible('unsatisfiable precondition')
            if initial == 'unknown':
                why = unknown(None)
                if timings is not None and why.reason:
                    timings[-1]['reason_unknown'] = why.reason
                raise why
            if initial != 'sat':
                raise SolverError('inconclusive entry feasibility check')
        elif initial:
            raise SolverError('unexpected solver output before assertions')
        # Use the same command for the entire plan, including leading calls
        # and a short final group. A SAT refinement gets a fresh singleton plan.
        check = plan_command(program, widest(windows)) if windows else strategy(program, mode)
        shared = windows is not None and shared_premises(program, windows[-1][1])
        for index in indices:
            term = f'(not claim{index})' if windows is None else refutation(*windows[index], check, shared)
            command = f'(push 1) (assert {term}) {check}'
            status = timed(command, 'claim', check, index) if timings is not None else request(command)
            if status == 'sat':
                if windows is not None and windows[index][1] - windows[index][0] > 1:
                    return index, None
                model = request(f'(get-value ({" ".join(names)}))')
                return index, decode_model(program, names, model)
            if status == 'unknown':
                why = unknown(index)
                if timings is not None and why.reason:
                    timings[-1]['reason_unknown'] = why.reason
                raise why
            if status != 'unsat':
                raise SolverError(f'inconclusive postcondition check: {status!r}')
            if request('(pop 1)'):
                raise SolverError('unexpected solver output after assertion')
    finally:
        lib.Z3_del_context(ctx)
    return None


if __name__ == '__main__':
    # The Rust compiler creates the formula itself, then uses just this adapter.
    # No AID text is parsed, compiled, or evaluated by the adapter.
    task = sys.stdin.readline().split()
    names = sys.stdin.readline().split()
    program = sys.stdin.read()
    try:
        if len(task) == 1:
            answer = solve(program, int(task[0]), names)
        elif len(task) == 2 and task[0] == 'replay':
            answer = replay_claim(program, int(task[1]), names)
        elif len(task) == 3 and task[0] == 'span':
            answer = solve_span(program, int(task[1]), int(task[2]), names)
        elif len(task) == 4 and task[0] == 'group':
            answer = solve_grouped(program, int(task[3]), names, int(task[1]), int(task[2]))
        else:
            sys.exit('invalid solver operation')
    except Infeasible:
        print('infeasible')
        sys.exit(0)
    except Unknown as exc:
        print('unknown', 'entry' if exc.index is None else exc.index, exc.reason or '')
        sys.exit(0)
    except SolverError as exc:
        sys.exit(str(exc))
    if answer is None:
        print('unsat')
    else:
        index, model = answer
        if model is None:
            print('group', index)
        else:
            print('sat', index, *(f'{name}={value}' for name, value in model.items()))
