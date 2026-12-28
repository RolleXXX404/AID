#!/usr/bin/env python3
"""Measure a fresh proof CLI and exact exported SMT per source and front end."""

import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
from math import ceil
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
import tempfile
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]

from test_before import LIMITS, SNAPSHOT, ORDER_AB, FRAME, ORDERED_FRAME, source, bounded
from verification.frontend import RUST
from verification.bench_native import output
import solver_bridge


def programs():
    yield 'snapshot-3', ORDER_AB
    yield 'snapshot-4', SNAPSHOT
    yield 'framegate-9', source('FrameGate')
    yield 'framegate-19', FRAME
    yield 'framegate-20', ORDERED_FRAME
    for limit in LIMITS:
        yield f'{limit}-plain', bounded(limit, ordered=False)
        yield f'{limit}-before', bounded(limit)


def summary(samples):
    return {
        'median_ms': median(samples) / 1e6,
        'p95_ms': sorted(samples)[ceil(len(samples) * 0.95) - 1] / 1e6,
    }


def trial(cmd, path):
    start = perf_counter_ns()
    try:
        p = subprocess.run(
            [*cmd, 'prove', path, '--format', 'smt2'], cwd=ROOT, capture_output=True, timeout=60
        )
    except subprocess.TimeoutExpired:
        return {'result': 'UNKNOWN', 'reason': 'process limit'}
    elapsed = perf_counter_ns() - start
    if p.returncode or p.stderr:
        return {
            'result': 'UNKNOWN',
            'reason': p.stderr.decode(errors='replace').splitlines()[0].replace(str(path), 'input')
            if p.stderr
            else 'failed CLI',
            'ns': elapsed,
        }
    q = p.stdout
    if not q.startswith(b'(set-logic QF_BV)') or not q.count(b'(check-sat'):
        raise ValueError('missing QF_BV proof')
    return {
        'result': 'proved',
        'ns': elapsed,
        'bytes': len(q),
        'queries': q.count(b'(check-sat'),
        'sha256': sha256(q).hexdigest(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--rounds', type=int, default=20)
    parser.add_argument('-o', '--output', type=Path, required=True)
    args = parser.parse_args()
    if not 2 <= args.rounds <= 256 or args.output.exists() or args.output.is_symlink():
        parser.error('specify a new output file and 2..256 rounds')
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    tools = {'python': [sys.executable, '-B', ROOT / 'aidc.py'], 'rust': [RUST]}
    results = {}
    info = dict(
        utc=datetime.now(timezone.utc).isoformat(),
        revision=output('git', 'rev-parse', 'HEAD'),
        dirty=bool(output('git', 'status', '--porcelain')),
        host=platform.machine(),
        cpu=sorted(os.sched_getaffinity(0)),
        rounds=args.rounds,
        warmup=1,
        python=platform.python_version(),
        rustc=output('rustc', '--version'),
        libz3=solver_bridge.version(),
        z3=output('z3', '--version'),
        measurements=results,
    )
    unknown = 0
    with tempfile.TemporaryDirectory(prefix='aid-order-cost-') as tmp:
        jobs = []
        for name, src in programs():
            path = Path(tmp) / f'{name}.aid'
            path.write_text(src, encoding='ascii')
            for lang, cmd in tools.items():
                key = f'{name}/{lang}'
                jobs.append((key, cmd, path))
                results[key] = dict(
                    source_sha256=sha256(src.encode()).hexdigest(), samples_ns=[], failures=[]
                )
        for r in range(args.rounds + 1):
            # Reverse both source and compiler order every other round.
            for key, cmd, path in jobs[:: 1 if r % 2 else -1]:
                rec = results[key]
                sample = trial(cmd, path)
                if sample['result'] != 'proved':
                    rec['failures'].append(dict(round=r, **sample))
                    unknown += 1
                    continue
                for field in ('bytes', 'queries', 'sha256'):
                    if rec.setdefault(field, sample[field]) != sample[field]:
                        raise ValueError(f'non-reproducible proof {key}')
                if r:
                    rec['samples_ns'].append(sample['ns'])
            print(f'round {r}/{args.rounds} unknown={unknown}', flush=True)
    for name, row in results.items():
        if row['samples_ns']:
            row.update(summary(row['samples_ns']))
        row['status'] = 'UNKNOWN' if row['failures'] else 'proved'
        print(
            name,
            row.get('bytes'),
            row.get('queries'),
            row.get('median_ms'),
            row.get('p95_ms'),
            row['status'],
        )
    with args.output.open('x', encoding='utf-8') as file:
        json.dump(info, file, indent=2)
        file.write('\n')
    if unknown:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
