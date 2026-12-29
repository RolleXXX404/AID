"""Replay old and new proofs on exactly the same admitted target IR.

The two encodings are measured in isolation. No earlier result is used to
approve compilation. A timeout is recorded with its original query number.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
from time import perf_counter_ns

from objectinfo import require
import solver_bridge

from .compiler import compile_matrix
from .ir import Interpreter
from .proof import Obligations
from .ranges import Ranges
from .timing import summary

HERE = Path(__file__).parent


class Earlier(Obligations):
    """The pre-normalization rule on dad9274, for timing only."""

    def extremum(self, width, pred, x, y):
        return self.define(width, f'(ite ({pred} {x} {y}) {x} {y})')

    def prove(self):
        return self.finish()


def run(program, count, names):
    start = perf_counter_ns()
    try:
        witness = solver_bridge.solve(program, count, names)
    except solver_bridge.Unknown as error:
        return dict(
            status='unknown',
            query=error.index + 1 if error.index is not None else None,
            reason=error.reason,
            ns=perf_counter_ns() - start,
        )
    elapsed = perf_counter_ns() - start
    require(witness is None, 'unexpected difference from the exact clamped law')
    return dict(status='unsat', ns=elapsed)


def measure(item, rounds):
    spec = item.spec
    ir = item.selected.target_ir
    old = Interpreter(spec, 'aarch64')
    old.q = Earlier(spec)
    old.ranges = Ranges(old.q)
    original = old.check(ir)
    proof = item.selected.after
    count = len(proof.clauses)
    require(tuple(old.q.claims) == proof.clauses, 'obligations changed')
    current = proof.script.split('(push 1)\n', 1)[0]
    require(
        solver_bridge.check_command(original) == '(check-sat)'
        and solver_bridge.check_command(current) == solver_bridge.MATRIX_EXTREMA,
        'unexpected strategy',
    )
    fields = list(old.q.names)
    result = dict(
        target_ir_sha256=sha256(ir.encode()).hexdigest(), level=item.selected.opt, claims=proof.clauses
    )
    cases = [('before', original), ('after', current)]
    for name, program in cases:
        strategy = solver_bridge.check_command(program)
        script = program + ''.join(
            f'(push 1)\n(assert (not claim{i}))\n{strategy}\n(pop 1)\n' for i in range(count)
        )
        if name == 'after':
            require(script == proof.script, 'new artifact mismatch')
        result[name] = dict(
            strategy=strategy,
            sha256=sha256(script.encode('ascii')).hexdigest(),
            bytes=len(script),
            samples=[],
        )
    for i in range(-1, rounds):
        for name, program in cases if i % 2 == 0 else reversed(cases):
            info = run(program, count, fields)
            if i >= 0:
                result[name]['samples'].append(info)
            else:
                result[name]['warmup'] = info
            print(f'{item.selected.schedule} {i} {name} {info}', flush=True)
    for name, _ in cases:
        record = result[name]
        samples = record['samples']
        record['completed'] = sum(s['status'] == 'unsat' for s in samples)
        record['wall_ns'] = summary([v['ns'] for v in samples])
        if name == 'after':
            require(
                record['completed'] == rounds and record['warmup']['status'] == 'unsat',
                'inconclusive optimized run',
            )
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', type=Path, required=True)
    parser.add_argument('--rounds', type=int, default=10)
    args = parser.parse_args()
    require(
        args.rounds >= 1 and not args.json.exists() and not args.json.is_symlink(),
        'choose positive rounds and a new path',
    )
    producer = (HERE / 'cases/transform.aid').read_text()
    consumer = (HERE / 'pipelines/bias.aid').read_text()
    results = {}
    for mode in ('serial', 'tile'):
        verified = compile_matrix(
            producer, then=consumer, schedule=mode, opt=2, target='aarch64', strict=True
        )
        results[mode] = measure(verified, args.rounds)
    with args.json.open('x') as out:
        json.dump(
            dict(z3=solver_bridge.version(), timeout_ms=solver_bridge.TIMEOUT_MS, results=results),
            out,
            indent=2,
            sort_keys=True,
        )
        out.write('\n')


if __name__ == '__main__':
    main()
