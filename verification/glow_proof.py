"""Replay the exact two water assertions under two fixed, independent Z3 plans."""

import argparse
from hashlib import sha256
import json
from math import ceil
from pathlib import Path
from statistics import median
import subprocess

from check import compile_with_proofs
from objectinfo import require
from solver_bridge import CONTEXT_CHECK, INDUCTION_DIVISION
from verification.arithmetic.claim_cost import measure
from verification.frontend import RUST
from verification.glow_run import SHORE


OLD = {
    'python': '4cbe785252d987ffc787b9c753d3d15899ea2f302cb32cb6846148ea89f36b9d',
    'rust': 'b36a347217c3872767db690d21069808720567a3a2e4a3c43cdadc51792822f8',
}


def source(folder):
    raw = (folder / 'shore.aid').read_bytes()
    require(sha256(raw).hexdigest() == SHORE, 'expected the pinned Glow shore.aid')
    return raw


def pair(frontend, raw):
    require(raw.count(INDUCTION_DIVISION.encode()) == 2, 'missing water checks')
    require(
        raw.count(b'(check-sat') == 2 and raw.count(b'(set-option :timeout 5000)') == 1,
        'wrong proof budget',
    )
    original = raw.replace(b'; aid: induction only\n', b'').replace(
        INDUCTION_DIVISION.encode(), CONTEXT_CHECK.encode()
    )
    # Refuse to synthesize a control from any different formula. These hashes
    # are from the complete, successful exports of both previous frontends.
    require(sha256(original).hexdigest() == OLD[frontend], 'control obligations changed')
    return {'control': original, 'candidate': raw}


def replay(frontend, scripts, samples):
    stats = {
        label: dict(
            queries=2,
            bytes=len(raw),
            sha256=sha256(raw).hexdigest(),
            command=next(line.decode() for line in raw.splitlines() if line.startswith(b'(check-sat')),
            status='pending',
            samples_ms=[],
        )
        for label, raw in scripts.items()
    }
    for i in range(samples + 2):
        order = list(stats) if i % 2 == 0 else reversed(stats)
        for label in order:
            row = stats[label]
            if row['status'] == 'replay_unknown':
                continue
            ms = measure(scripts[label], row)
            if ms is not None and i >= 2:
                row['samples_ms'].append(round(ms, 3))
    for row in stats.values():
        if row['status'] == 'replay_unknown':
            continue
        series = row['samples_ms']
        require(len(series) == samples, 'incomplete sample series')
        row.update(
            status='proved',
            median_ms=round(median(series), 3),
            p95_ms=sorted(series)[ceil(0.95 * samples) - 1],
        )
    print(
        json.dumps(dict(frontend=frontend, procedure='water', warmups=2, **stats), sort_keys=True),
        flush=True,
    )
    return all(r['status'] == 'proved' for r in stats.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('glow', type=Path)
    parser.add_argument('--samples', type=int, default=5)
    args = parser.parse_args()
    require(1 <= args.samples <= 100, 'expected 1..100 timings')
    raw = source(args.glow)
    _, proofs = compile_with_proofs(raw.decode('utf-8'))
    require(len(proofs) == 12 and sum(p.conditions for p in proofs) == 32, 'missing Glow claims')
    rs = subprocess.check_output(
        [RUST, 'prove', '-', '--proc', 'water', '--format', 'smt2'], input=raw, timeout=120
    )
    (py,) = (p.query.encode() for p in proofs if p.procedure == 'water')
    print(
        json.dumps(
            dict(
                sha256=SHORE,
                python_smt_bytes=sum(len(p.query) for p in proofs),
                conditions=32,
                z3=subprocess.check_output(['z3', '-version'], text=True, timeout=10).strip(),
            )
        ),
        flush=True,
    )
    results = [
        replay(tag, pair(tag, script), args.samples) for tag, script in [('python', py), ('rust', rs)]
    ]
    return int(not all(results))


if __name__ == '__main__':
    raise SystemExit(main())
