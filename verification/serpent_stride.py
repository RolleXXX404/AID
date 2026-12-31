"""Finite coverage of the cell scan, separate from the safety of a returned cell."""

import argparse
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import TARGETS, emit_bundle
from check import compile_with_proofs
from library.finite import Field, Limits, Model, explore, replay
from model import run
from objectinfo import require
from proof_profile import Session
from verification.c11 import exercise
from verification.frontend import checked_ir
from verification.native import native_target
from verification.serpent import application

N = 384
UPDATE = 'if c >= 247 { c -= 247; } else { c += 137; }'


def forms(root):
    original, _ = application(root)
    prefix = original[: original.index('fn steer(')]
    occupied = original[original.index('fn occupied(') : original.index('fn randomStep(')]
    search = original[original.index('fn place(') : original.index('fn speed(')]
    require(search.count(UPDATE) == 1 and search.count('seed % CELLS') == 1, 'different scan')
    for label, step, advance in [
        ('conditional', 137, UPDATE),
        ('modulo', 137, 'c = (c + 137) % CELLS;'),
        ('short-cycle', 138, UPDATE.replace('137', '138').replace('247', '246')),
    ]:
        functions = prefix + occupied + search.replace(UPDATE, advance)
        entry = (
            """
proc probe(w:loan Garden,size:u32,seed:u32,avoid:u32,a:u32,b:u32,guard_cell:u32)->u32
    uses[read(w)] {
    return place(&w,size,seed,avoid,a,b,guard_cell);
}

proc next_cell(start:u32)->u32 uses[]
    ensures [start<CELLS=>result<CELLS, start>=CELLS=>result==VOID] {
    guard start < CELLS else return VOID;
    let mut c = start;
    """
            + advance
            + """
    return c;
}
"""
        )
        yield label, step, functions + entry


def traversal(module, step):
    # Evaluate the one-step AID code once per input, never during replay.
    # This is the complete domain of the position, not a random sample.
    next_cell = tuple(run(module, 'next_cell', [i])['result'] for i in range(N))
    require(all(v == (i + step) % N for i, v in enumerate(next_cell)), 'wrong one-step transition')
    full = (1 << N) - 1

    def advance(state, _):
        initial, pos, seen = state
        if seen == full:
            return None
        return initial, next_cell[pos], seen | (1 << pos)

    def law(state):
        initial, pos, seen = state
        if seen == full:
            return 'wrong final position' if pos != initial else None
        return 'repeated too early' if (seen >> pos) & 1 else None

    bound = N * (N + 1)
    model = Model(
        (Field('initial', 0, N), Field('cell', 0, N), Field('seen', 0, 1 << N)),
        tuple((i, i, 0) for i in range(N)),
        ('visit',),
        advance,
        invariant=law,
        can_stop=lambda state: state[2] == full,
    )
    result = explore(model, Limits(N, bound, bound, N))
    period = N // gcd(step, N)
    record = dict(
        step=step,
        status=result.status,
        depth=result.depth,
        states=result.states,
        transitions=result.transitions,
        attempts=result.attempts,
        peak=result.queue_peak,
        period=period,
    )
    if period == N:
        require(
            result.status == 'closed'
            and result.depth == N
            and result.states == bound
            and result.transitions == N * N,
            'did not exhaust every starting position',
        )
    else:
        require(
            result.status == 'violation'
            and result.trace.failure.label == 'repeated too early'
            and result.depth == period,
            'wrong counterexample',
        )
        replay(model, result.trace)
        record['positions'] = [s[1] for s in result.trace.states]
    print('PASS', json.dumps(record, separators=(',', ':')), flush=True)


def check(label, step, text, folder, mode):
    print('Checking', label, flush=True)
    for target in TARGETS:
        if mode == 'model' and target != 'aarch64':
            continue
        module, ps = compile_with_proofs(text, target)
        require(next(p.conditions for p in ps if p.procedure == 'place') == 7, 'scan proofs lost')
        ir = checked_ir(text, module, True)
        if target == 'aarch64' and mode != 'machine':
            print('PASS both', label, [(p.procedure, p.conditions) for p in ps], flush=True)
            traversal(module, step)
        if mode == 'model':
            continue
        divisor = gcd(step, N)
        header = interface(module, 'target-c') + f'\nenum {{ Step={step}, Divisor={divisor} }};\n'
        (folder / 'board.h').write_text(header, encoding='ascii')
        obj = emit_bundle(ir, target, 3, no_builtins=True)['obj']
        path = folder / 'scan.o'
        path.write_bytes(obj)
        exercise(folder, target, [path], True, native_target(), driver=Path(__file__).with_suffix('.c'))
        found = N * N // divisor
        print(
            'PASS',
            target,
            label,
            'O3, one vacancy',
            found,
            'found',
            N * N - found,
            'missed,',
            6 * N,
            'blocked, object',
            len(obj),
            sha256(obj).hexdigest(),
            flush=True,
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--mode', choices=('all', 'model', 'machine'), default='all')
    args = parser.parse_args()
    with Session(), TemporaryDirectory() as work:
        for label, step, text in forms(args.source):
            check(label, step, text, Path(work), args.mode)


if __name__ == '__main__':
    main()
