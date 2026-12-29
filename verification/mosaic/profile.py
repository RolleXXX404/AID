"""Profile the two independent mos_pack formulas under the same Z3 adapter."""

from pathlib import Path
import argparse
import json
import subprocess
from time import perf_counter_ns

from check import compile_with_proofs
from objectinfo import require
from proof_profile import Session
import solver_bridge
from verification.frontend import RUST
from verification.lumen import output, stats, digest
from verification.mosaic import case
from verification.proof import z3_api
from verification.proof_cases import split_query, timed_replay


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mosaic', type=Path)
    parser.add_argument('--json', type=Path, required=True)
    parser.add_argument('--rounds', type=int, default=3)
    args = parser.parse_args()
    require(args.rounds > 0, 'need positive rounds')
    output(args.json, args.mosaic)
    text = case(args.mosaic)('aid/pixels.aid')
    with Session(reuse=False) as session:
        module, proofs = compile_with_proofs(text)
    (primary,) = [item for item in proofs if item.procedure == 'mos_pack']
    report = session.report(module, [primary])
    positions = report['passes'][0]['checks']
    require(len(positions) == 136, 'wrong claim count')
    native = subprocess.check_output(
        [RUST, 'prove', '-', '--proc', 'mos_pack', '--format', 'smt2'], input=text.encode(), timeout=300
    )
    queries = {'python': primary.query.encode(), 'rust': native}
    chunks = {k: split_query(q) for k, q in queries.items()}
    for head, checks in chunks.values():
        require(
            len(checks) == len(positions) and b'(set-option :timeout 5000)' in head,
            'different proof envelope',
        )
    lib = z3_api()
    samples = {k: [] for k in queries}
    total = {k: [] for k in queries}
    for i in range(args.rounds):
        for name in queries if i % 2 == 0 else reversed(queries):
            start = perf_counter_ns()
            row = timed_replay(lib, *chunks[name])
            total[name].append(perf_counter_ns() - start)
            samples[name].append(row)
            print('PASS', name, i + 1, len(row), 'UNSAT', total[name][-1], 'ns', flush=True)
    data = dict(
        z3=solver_bridge.version(), source_sha256=digest(text.encode()), rounds=args.rounds, encodings={}
    )
    for key, query in queries.items():
        by_claim = []
        for i, col in enumerate(zip(*samples[key], strict=True)):
            spot = {
                k: positions[i][k] for k in ('line', 'column', 'condition', 'family') if k in positions[i]
            }
            by_claim.append(dict(**spot, **stats(col), samples_ns=col, check_bytes=len(chunks[key][1][i])))
        data['encodings'][key] = dict(
            bytes=len(query),
            sha256=digest(query),
            claims=by_claim,
            totals_ns=total[key],
            **stats(total[key]),
        )
        top = max(by_claim, key=lambda c: c['median'])
        print(
            f'PASS {key} {len(query)} bytes, slowest median: #{top["condition"]} {top["median"]} ns',
            flush=True,
        )
    with args.json.open('x') as out:
        json.dump(data, out, sort_keys=True, indent=2)
        out.write('\n')


if __name__ == '__main__':
    main()
