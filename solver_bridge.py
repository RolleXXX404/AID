"""Small Z3 C API adapter for compiler-generated QF_BV. Also embedded by aidc-rs."""

from __future__ import annotations

import ctypes as C
import re
import sys


class SolverError(RuntimeError):
    pass


class Infeasible(SolverError):
    pass


def check_command(program):
    # Contextual simplification propagates the selected branch into nested
    # scalar phis before bit-blasting word-sized sums. Keep QF_BV and timeout.
    if '; aid: scalar joins\n' in program or '; aid: event order\n' in program:
        return '(check-sat-using (then ctx-simplify solve-eqs qfbv))'
    return '(check-sat)'


def version():
    lib = C.CDLL('libz3.so.4')
    lib.Z3_get_full_version.argtypes = []
    lib.Z3_get_full_version.restype = C.c_char_p
    return lib.Z3_get_full_version().decode('ascii')


def solve(program, count, names):
    """Check all obligations in source order. No positive result on solver errors."""
    return _check(program, range(count), names)


def replay_claim(program, index, names):
    """Reproduce one already rejected claim. Never used to authorize emission."""
    return _check(program, range(index, index + 1), names)


def _check(program, indices, names):
    if not indices or indices.start < 0 or any(not re.fullmatch('[a-z][a-z0-9_]*', name) for name in names):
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
        answer = output.decode('ascii').strip()
        if '(error' in answer:
            raise SolverError('Z3 reported an error')
        return answer

    try:
        lib.Z3_set_error_handler(ctx, handler)
        initial = request(program)
        if '(check-sat)' in program:
            if initial == 'unsat':
                raise Infeasible('unsatisfiable precondition')
            if initial != 'sat':
                raise SolverError('inconclusive entry feasibility check')
        elif initial:
            raise SolverError('unexpected solver output before assertions')
        for index in indices:
            status = request(f'(push 1) (assert (not claim{index})) {check_command(program)}')
            if status == 'sat':
                model = request(f'(get-value ({" ".join(names)}))')
                entries = re.findall(r'\(([a-z][a-z0-9_]*)\s+#x([0-9a-fA-F]+)\)', model)
                if (
                    len(entries) != len(names)
                    or {k for k, _ in entries} != set(names)
                    or not all(len(v) in (8, 16) for _, v in entries)
                ):
                    raise SolverError('incomplete counterexample')
                return index, {key: int(value, 16) for key, value in entries}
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
    if len(task) == 1:
        run = solve
    elif len(task) == 2 and task[0] == 'replay':
        run = replay_claim
    else:
        sys.exit('invalid solver operation')
    count = int(task[-1])
    names = sys.stdin.readline().split()
    try:
        answer = run(sys.stdin.read(), count, names)
    except Infeasible:
        print('infeasible')
        sys.exit(0)
    except SolverError as exc:
        sys.exit(str(exc))
    if answer is None:
        print('unsat')
    else:
        index, model = answer
        print('sat', index, *(f'{name}={value}' for name, value in model.items()))
