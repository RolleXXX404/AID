#!/usr/bin/env python3
"""Measure four proof encodings on the same checked graphs. Optional research."""

import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from check import compile_source
from verification.order_cost import summary
from verification.research.bounded_all import LIMITS, MODES, Rule, evaluate, specimen


def output(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True, timeout=15).strip()


def measure(args):
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    jobs = []
    rows = {}
    for n in LIMITS:
        module = compile_source(specimen(n))
        for mode in MODES:
            key = f'{n}/{mode}'
            jobs.append((key, module, Rule('s', n, 'v>6'), mode))
            rows[key] = dict(samples=[])
    info = dict(
        format='aid.prefix.cost',
        version=1,
        utc=datetime.now(timezone.utc).isoformat(),
        revision=output('git', 'rev-parse', 'HEAD'),
        dirty=bool(output('git', 'status', '--porcelain')),
        prototype=sha256(Path(__file__).with_name('bounded_all.py').read_bytes()).hexdigest(),
        python=platform.python_version(),
        z3=output('z3', '--version'),
        host=platform.machine(),
        cpu=sorted(os.sched_getaffinity(0)),
        rounds=args.rounds,
        warmup=1,
        solver_ms=5000,
        wall_s=args.budget,
        strategy=args.strategy,
        measurements=rows,
    )
    for r in range(args.rounds + 1):
        for key, module, rule, mode in jobs[:: 1 if r % 2 else -1]:
            result = evaluate(module, 'sample', [rule], mode, args.strategy, args.budget)
            row = rows[key]
            for field in ('bytes', 'queries', 'sha256'):
                value = result.pop(field)
                if row.setdefault(field, value) != value:
                    raise RuntimeError(f'{key}: changed formula')
            if r:
                row['samples'].append(result)
            else:
                row['warmup'] = result
            print(
                f'round={r} {key} {result["status"]} {row["bytes"]} B {row["queries"]} queries '
                f'{result["total_ns"] / 1e6:.3f} ms',
                flush=True,
            )
    for key, row in rows.items():
        items = row['samples']
        row['proved'] = sum(m['status'] == 'proved' for m in items)
        row['unknown'] = sum(m['status'] == 'UNKNOWN' for m in items)
        row['rejected'] = sum(m['status'] == 'rejected' for m in items)
        row['status'] = (
            'proved'
            if row['proved'] == args.rounds and row['warmup']['status'] == 'proved'
            else 'not_proved'
        )
        for part in ('build', 'solve', 'total'):
            row[part] = summary([m[part + '_ns'] for m in items])
    info['end_utc'] = datetime.now(timezone.utc).isoformat()
    return info


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--rounds', type=int, default=20)
    parser.add_argument('--budget', type=int, default=300, help='seconds per full solver process')
    parser.add_argument('--strategy', choices=('qfbv', 'compiler'), default='qfbv')
    parser.add_argument('-o', '--output', type=Path, required=True)
    args = parser.parse_args()
    if not 2 <= args.rounds <= 200 or not 1 <= args.budget <= 1800:
        parser.error('2..200 rounds and 1..1800 seconds per full formula')
    if args.output.exists() or args.output.is_symlink():
        parser.error('choose a new output file')
    report = measure(args)
    with args.output.open('x', encoding='utf-8') as file:
        json.dump(report, file, indent=2)
        file.write('\n')
    sys.exit(0 if all(row['status'] == 'proved' for row in report['measurements'].values()) else 2)
