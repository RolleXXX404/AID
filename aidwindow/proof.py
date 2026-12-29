"""All logical indices of a finite window, at every admitted pitch."""

from hashlib import sha256
from time import perf_counter_ns

from postcheck import word
import solver_bridge


def obligations(shape, bits, *, mask=None):
    if (
        bits not in (32, 64)
        or shape.width not in (32, 64)
        or not 1 <= shape.words <= 64
        or shape.columns < 1
        or shape.columns & (shape.columns - 1)
    ):
        raise ValueError('unsupported window proof shape')
    stride = shape.maximum_pitch(bits)
    cap = ((1 << (bits - 1)) - 1) // (shape.width // 8)
    base = shape.columns
    lines = [
        '(set-logic QF_BV)',
        f'(set-option :timeout {solver_bridge.TIMEOUT_MS})',
        f'(declare-const pitch (_ BitVec {bits}))',
        f'(assert (bvuge pitch {word(base, bits)}))',
        f'(assert (bvule pitch {word(stride, bits)}))',
        '(check-sat)',
    ]
    # The input proof bounds the logical index before any truncation. Model
    # every such u64, covering zero-extension of the corresponding u32 too.
    clauses = []
    for i in range(shape.words):
        row, col = divmod(i, base)
        narrow = f'((_ extract {bits - 1} 0) {word(i, 64)})'
        r = f'(bvlshr {narrow} {word(base.bit_length() - 1, bits)})'
        c = f'(bvand {narrow} {word(base - 1 if mask is None else mask, bits)})'
        addr = f'(bvadd (bvmul {r} pitch) {c})'
        ideal = (
            f'(bvadd (bvmul {word(row, 2 * bits)} ((_ zero_extend {bits}) pitch)) {word(col, 2 * bits)})'
        )
        lines.append(f'(define-fun pos{i} () (_ BitVec {bits}) {addr})')
        clauses += [
            f'(= {narrow} {word(i, bits)})',
            f'(= ((_ zero_extend {bits}) pos{i}) {ideal})',
            f'(bvult pos{i} {word(cap, bits)})',
        ]
        if i:
            clauses.append(f'(bvult pos{i - 1} pos{i})')
        if col == base - 1:
            lines.append(f'(define-fun claim{row} () Bool (and {" ".join(clauses)}))')
            clauses = []
    return '\n'.join(lines) + '\n'


def prove(shape, bits):
    query = obligations(shape, bits)
    mode = 'simplify'
    command = solver_bridge.strategy(query, mode)
    checks = []
    start = perf_counter_ns()
    model = solver_bridge.solve(query, shape.rows, ['pitch'], mode=mode, timings=checks)
    elapsed = perf_counter_ns() - start
    if model is not None:
        raise ValueError('window addressing is not equivalent to row-major coordinates')
    if [c['status'] for c in checks] != ['sat'] + ['unsat'] * shape.rows:
        raise solver_bridge.SolverError('incomplete window proof transcript')
    script = query + ''.join(
        f'(push 1)\n(assert (not claim{i}))\n{command}\n(pop 1)\n' for i in range(shape.rows)
    )
    return script, dict(
        address_bits=bits,
        rows=shape.rows,
        columns=shape.columns,
        width=shape.width,
        max_pitch=shape.maximum_pitch(bits),
        claims=shape.rows,
        checks=checks,
        bytes=len(script),
        sha256=sha256(script.encode('ascii')).hexdigest(),
        solver_ns=elapsed,
    )
