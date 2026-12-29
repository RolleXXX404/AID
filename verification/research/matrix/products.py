"""Replay the three generated AID status claims of a minimum of four products."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
from statistics import median
from math import ceil
import subprocess

from check import compile_with_proofs
from objectinfo import require
import solver_bridge
from verification.frontend import RUST
from verification.proof import z3_api
from verification.proof_cases import split_query, timed_replay

from .compiler import compile_matrix
from .execute import execute

# Captured before changing the tactic, including every push/assert/check/pop.
BEFORE = {
    'python': '595e889841ff0cf40ff4e76351e2f0b7d1f030bb6e320b56d6213c30e4f10bc3',
    'rust': 'abf9def87dbd7dd73971184f52b79ed111049eb8fc0b09db88b5a2afa25964be',
}


def stage(frontend, query, old_runs):
    earlier = query.replace(solver_bridge.PRODUCT_JOINS.encode(), solver_bridge.BOUNDED_CONTEXT.encode())
    require(sha256(earlier).hexdigest() == BEFORE[frontend], 'baseline formula or claim sequence changed')
    require(query.count(solver_bridge.PRODUCT_JOINS.encode()) == 3, 'expected three exact checks')
    lib = z3_api()
    previous = []
    for _ in range(old_runs):
        try:
            previous.append(dict(status='unsat', ns=timed_replay(lib, *split_query(earlier))))
        except ValueError as ex:
            if 'unknown' not in str(ex):
                raise
            previous.append(dict(status='unknown', message=str(ex)))
    header, parts = split_query(query)
    times = [timed_replay(lib, header, parts) for _ in range(26)][2:]
    total = [sum(row) for row in times]
    print(
        frontend,
        'identical obligations',
        len(earlier),
        '->',
        len(query),
        'bytes,',
        f'sum of three checks median {median(total) / 1e6:.3f} ms p95 {sorted(total)[ceil(0.95 * len(total)) - 1] / 1e6:.3f} ms',
        flush=True,
    )
    return dict(
        previous_bytes=len(earlier),
        previous_sha256=BEFORE[frontend],
        previous=previous,
        bytes=len(query),
        sha256=sha256(query).hexdigest(),
        median_ns=median(total),
        p95_ns=sorted(total)[ceil(0.95 * len(total)) - 1],
        raw_ns=times,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--previous', type=int, default=0, help='historical timing controls per encoding')
    parser.add_argument('--json', type=Path)
    args = parser.parse_args()
    require(0 <= args.previous <= 32, 'control budget must be between 0 and 32')
    source = (
        (Path(__file__).parent / 'cases/matmul.aid').read_text(encoding='ascii').replace('sum(k:', 'min(k:')
    )
    program = compile_matrix(source, profile='neon', opt=3, strict=True)
    baseline = program.baseline.source
    require(baseline.count('if ') == 48, 'expected 48 conditional updates')
    _, (proof,) = compile_with_proofs(baseline)
    rs = subprocess.check_output(
        [RUST, 'prove', '-', '--target', 'aarch64', '--format', 'smt2'], input=baseline.encode(), timeout=60
    )
    rows = {
        key: stage(key, query, args.previous)
        for key, query in [('python', proof.query.encode()), ('rust', rs)]
    }
    result = execute(
        program,
        dict(
            a=[[255] * 4 for _ in range(4)],
            b=[[3] * 4 for _ in range(4)],
            product=[[0] * 4 for _ in range(4)],
        ),
    )
    require(result == dict(stores=16, result=0, outputs=dict(product=[[765] * 4] * 4)), 'bad minimum')
    if args.json:
        with args.json.open('x') as out:
            json.dump(
                dict(
                    version=solver_bridge.version(),
                    warmup=2,
                    rounds=24,
                    rows=rows,
                    target=program.selected.after.summary(),
                ),
                out,
                indent=2,
            )
            out.write('\n')
    print('PASS 48 joins, Python and Rust status checks, scalar and NEON translation, exact outputs')
    print('exit 0')


if __name__ == '__main__':
    main()
