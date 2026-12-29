#!/usr/bin/env python3
"""Measure complete fresh processes for explicit prefix experiments, including source verification."""

import argparse
from dataclasses import asdict
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))

from objectinfo import require
from verification.order_cost import summary
from verification.research.bounded_all import LIMITS, Rule, specimen
from verification.research.prefix_cost import output
from verification.research.test_prefix_parity import RUST, rust_args


def cases():
    for n in LIMITS:
        yield str(n), specimen(n), 'sample', [Rule('s', n, 'v>6')], 0
    rows = json.loads((HERE / 'framegate-rules.json').read_text(encoding='ascii'))
    yield (
        'framegate',
        (HERE / 'FrameGatePrefix.aid').read_text(encoding='ascii'),
        'queue_frame',
        [Rule(**v) for v in rows],
        14,
    )


def measure(command, dst, row):
    started = perf_counter_ns()
    try:
        proc = subprocess.run(command, capture_output=True, timeout=60)
    except subprocess.TimeoutExpired:
        return {'status': 'UNKNOWN', 'reason': 'process limit'}
    elapsed = perf_counter_ns() - started
    if proc.returncode or proc.stderr:
        return {
            'status': 'UNKNOWN' if proc.returncode == 2 else 'failed',
            'code': proc.returncode,
            'ns': elapsed,
        }
    doc = json.loads(proc.stdout)
    data = dst.read_bytes()
    require(
        doc['status'] == 'proved'
        and data.startswith(b'(set-logic QF_BV)\n')
        and data.count(b'(check-sat-using qfbv)') == doc['queries'] == data.count(b'(check-sat')
        and doc['bytes'] == len(data),
        'invalid exported query',
    )
    for key, value in [
        ('sha256', sha256(data).hexdigest()),
        ('bytes', len(data)),
        ('queries', doc['queries']),
    ]:
        require(row.setdefault(key, value) == value, f'changed {key} between rounds')
    return {'status': 'proved', 'ns': elapsed}


def benchmark(args):
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    items = {}
    report = dict(
        format='aid.prefix.cli',
        version=1,
        utc=datetime.now(timezone.utc).isoformat(),
        revision=output('git', 'rev-parse', 'HEAD'),
        dirty=bool(output('git', 'status', '--porcelain')),
        host=platform.machine(),
        cpu=sorted(os.sched_getaffinity(0)),
        python=platform.python_version(),
        rustc=output('rustc', '--version'),
        z3=output('z3', '--version'),
        rounds=args.rounds,
        warmup=1,
        wall_seconds=60,
        solver_ms=5000,
        measurements=items,
    )
    with tempfile.TemporaryDirectory(prefix='aid-prefix-cost-') as name:
        work = Path(name)
        jobs = []
        for label, source, proc, rules, base in cases():
            src = work / f'{label}.aid'
            src.write_text(source, encoding='ascii')
            rule_file = src.with_suffix('.json')
            settings = [asdict(r) for r in rules]
            rule_file.write_text(json.dumps(settings), encoding='ascii')
            for backend in ('python-suffix', 'rust-forward'):
                key = f'{label}/{backend}'
                items[key] = dict(
                    source_sha256=sha256(src.read_bytes()).hexdigest(),
                    rules=settings,
                    base_claims=base,
                    samples=[],
                )
                jobs.append((key, backend, src, proc, rules, rule_file))
        for r in range(args.rounds + 1):
            for key, backend, src, proc, rules, rule_file in jobs[:: 1 if r % 2 else -1]:
                dest = work / (key.replace('/', '-') + f'-{r}.smt2')
                cmd = (
                    [
                        sys.executable,
                        '-B',
                        HERE / 'bounded_all.py',
                        src,
                        '--proc',
                        proc,
                        '--rules',
                        rule_file,
                        '--mode',
                        'suffix',
                        '--smt2',
                        dest,
                    ]
                    if backend == 'python-suffix'
                    else [RUST, '--smt2', dest, src, proc, *rust_args(rules)]
                )
                row = items[key]
                sample = measure(cmd, dest, row)
                if r:
                    row['samples'].append(sample)
                else:
                    row['warmup'] = sample
                print(f'round={r} {key} {sample["status"]} {sample.get("ns", 0) / 1e6:.2f} ms', flush=True)
    for row in items.values():
        times = [s['ns'] for s in row['samples'] if s['status'] == 'proved']
        row['proved'] = len(times)
        row['status'] = (
            'proved' if len(times) == args.rounds and row['warmup']['status'] == 'proved' else 'not_proved'
        )
        if row['status'] == 'proved':
            row.update(summary(times))
    report['end_utc'] = datetime.now(timezone.utc).isoformat()
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--rounds', type=int, default=20)
    parser.add_argument('-o', '--output', type=Path, required=True)
    args = parser.parse_args()
    if not 2 <= args.rounds <= 200 or args.output.exists() or args.output.is_symlink():
        parser.error('specify 2..200 measured rounds and a new output file')
    report = benchmark(args)
    with args.output.open('x', encoding='utf-8') as file:
        json.dump(report, file, indent=2)
        file.write('\n')
    sys.exit(0 if all(row['status'] == 'proved' for row in report['measurements'].values()) else 2)
