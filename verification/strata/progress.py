"""Observe an unchanged Strata scheduler and reproduce the first round trip from reset."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

from objectinfo import require
from verification.handoff.report import finish, options
from verification.native import native_target
from verification.strata import MANIFEST, case
from verification.strata.c_bindings import prepare
from verification.strata.ticks import conditions, verify_trace


def native(read, work):
    reference = json.loads(read('reports/stress.json'))
    runs = [v for curve in reference['curves'] for v in curve['samples']]
    require(
        len(runs) == 90 and all(v['start'] == 0 and v['ticks'] == 10000 for v in runs),
        'unexpected density experiment',
    )
    objects = prepare(work, read, native_target(), {})
    for path in ('hub.c', 'hub.h'):
        (work / path).write_bytes(read(f'engine/{path}', binary=True))
    subprocess.run(
        [
            'cc',
            '-std=c11',
            '-O2',
            '-Wall',
            '-Wextra',
            '-Werror',
            '-I.',
            '-no-pie',
            'hub.c',
            Path(__file__).with_suffix('.c'),
            *objects,
            '-o',
            'observe',
        ],
        cwd=work,
        check=True,
        timeout=60,
    )
    inputs = ''.join(f'{r["bots"]} {r["seed"]} {r["layout"]}\n' for r in runs)
    result = subprocess.run(
        [work / 'observe'], cwd=work, input=inputs.encode(), stdout=subprocess.PIPE, check=True, timeout=600
    )
    records = [json.loads(line) for line in result.stdout.splitlines()]
    samples = [r for r in records if 'witness' not in r]
    (witness,) = [r for r in records if r.get('witness')]
    for baseline, sample in zip(runs, samples, strict=True):
        require(
            sample['n'] == baseline['bots']
            and all(
                baseline[k] == sample[k]
                for k in ('layout', 'seed', 'moves', 'blocked', 'conflicts', 'max_wait', 'deliveries')
            ),
            'observed execution differs from the original scheduler',
        )
        require(
            sample['started'] == sample['deliveries'] + sample['unfinished']
            and 0 < sample['p50'] <= sample['p95'] <= 10000
            and 0
            <= sample['roundtrips']
            <= sample['nondecreasing']
            <= sample['cargo_moves']
            <= sample['moves'],
            'inconsistent cargo metrics',
        )
    return samples, witness


def aggregate(samples):
    summary = []
    for layout, count in sorted({(x['layout'], x['n']) for x in samples}):
        rows = [x for x in samples if (x['layout'], x['n']) == (layout, count)]
        require(len(rows) == 3 and {x['seed'] for x in rows} == {42, 1729, 4294967295}, 'unexpected seeds')
        stats = {
            k: median(r[k] for r in rows)
            for k in (
                'deliveries',
                'unfinished',
                'oldest',
                'p50',
                'p95',
                'cargo_moves',
                'stationary',
                'nondecreasing',
                'roundtrips',
            )
        }
        ratio = median(100 * r['nondecreasing'] / r['cargo_moves'] for r in rows)
        summary.append(dict(layout=layout, n=count, away_percent=round(ratio, 3), **stats))
    return summary


def model(read):
    with TemporaryDirectory() as work:
        samples, witness = native(read, Path(work))
    history, choices = verify_trace(read, witness)
    focus = witness['id']
    left, right = (tick['actors'][focus] for tick in history)
    stamps = conditions(read, left)
    totals = {
        key: sum(x[key] for x in samples)
        for key in ('deliveries', 'unfinished', 'cargo_moves', 'stationary', 'nondecreasing', 'roundtrips')
    }
    totals['transitions'] = sum(x['n'] for x in samples) * 10000
    print(f'PASS 90 native series, original counters matched, {totals}', flush=True)
    stats = aggregate(samples)
    for row in stats:
        if row['n'] in (128, 384):
            print(row, flush=True)
    print(
        f'PASS {choices} decisions since reset, all 16 rows at ticks 16, 17, 18; robot {focus}', flush=True
    )
    print(
        f'{left["source"]} -> {left["accepted"]} -> {right["accepted"]}, '
        f'distance {left["inputs"][-1]} -> {left["distance"]} -> {right["distance"]}',
        flush=True,
    )
    print(
        'PASS conditional decrease, stronger unconditional claim rejected by Python and Rust at the observed input',
        flush=True,
    )
    return dict(
        format='aid.strata.progress',
        version=1,
        manifest=MANIFEST,
        ticks_per_run=10000,
        samples=samples,
        medians=stats,
        totals=totals,
        trace=witness,
        decisions=history,
        queries=stamps,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('project', type=Path)
    options(parser)
    args = parser.parse_args()
    finish(args, model(case(args.project)))


if __name__ == '__main__':
    main()
