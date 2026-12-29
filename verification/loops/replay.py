"""Recompute both published loop experiments without executing any compiled program."""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from objectinfo import require
from verification.bench_native import summary
from verification.frontend import ROOT
from verification.loops import compile_cost, measure

LOGS = ROOT / 'verification/logs'


def runtime(data, profile):
    cases = data[profile]
    require(
        tuple(data['modes']) == measure.MODES and tuple(data['labels']) == measure.LABELS,
        'unexpected variant order',
    )
    require(data['warmup'] == 7 and data['rounds'] % 14 == 0 and data['rounds'] > 0, 'unbalanced run order')
    count = data['iterations']
    first, second = cases['layouts']
    require(set(cases['functions']) == set(data['sources']), 'function list changed')
    for layout, bias in ((first, 0), (second, 32)):
        symbols = layout['symbols']
        for name, versions in cases['functions'].items():
            for mode, label in zip(measure.MODES, measure.LABELS, strict=True):
                sym = symbols[label + '_' + name]
                expected = versions[mode]
                require(
                    sym['address'] % 128 == bias
                    and sym['sha256'] == expected['sha256']
                    and sym['bytes'] == expected['code'],
                    'layout or measured symbol mismatch',
                )
        require(set(layout['data']) == set(measure.TASKS), 'missing workload')
        for name, record in layout['data'].items():
            rows = record['blocks_ns']
            require(
                len(rows) == data['rounds']
                and all(len(row) == len(measure.MODES) and min(row) > 0 for row in rows),
                'missing measurement',
            )
            calculated = summary(rows, count, measure.PAIRS)
            require(all(record[key] == val for key, val in calculated.items()), f'bad block summary {name}')

    def order(layout):
        return sorted(layout['symbols'], key=lambda name: layout['symbols'][name]['address'])

    require(order(first) == order(second)[::-1], 'link order did not reverse')
    require(measure.compare(cases['layouts'], count) == cases['summary'], 'bad aggregate statistics')
    return len(measure.TASKS) * 2 * data['rounds']


def compilation(data, profile):
    require(
        data['source_sha256'] == sha256(compile_cost.program().encode()).hexdigest(), 'cost fixture changed'
    )
    require(
        data['warmup'] == 4 and data['rounds'] % 4 == 0 and data['rounds'] > 0, 'unbalanced compiler run'
    )
    for language in ('python', 'rust'):
        times = data[profile][language]
        rows = times['blocks_ns']
        require(set(rows) == set(compile_cost.MODES), 'missing compilation mode')
        for values in rows.values():
            require(len(values) == data['rounds'], 'missing compiler run')
            for record in values:
                require(
                    record['check'] + record['raw'] == record['frontend'] and min(record.values()) > 0,
                    'bad frontend duration',
                )
                if language == 'python':
                    require(
                        record['frontend'] + record['llvm'] == record['object'], 'bad compilation duration'
                    )
        require(compile_cost.summarize(rows, rows['expand']) == times['summary'], 'bad compiler statistics')
    return 2 * data['rounds']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--logs', type=Path, default=LOGS)
    args = parser.parse_args()
    blocks = builds = 0
    identity = None
    for series in ('', '-repeat'):

        def load(label):
            file = args.logs / f'2026-12-29-loops-{label}{series}.json'
            return json.loads(file.read_text(encoding='utf-8'))

        timings = load('native')
        compiler = load('compile')
        require(
            timings['case'] == measure.MANIFEST
            and timings['ark'] == measure.ARK
            and timings['vesper'] == measure.VESPER,
            'wrong external manifest',
        )
        require(
            all(compiler[key] == timings[key] for key in ('cpu', 'target', 'llvm', 'level')),
            'unmatched CPU or toolchain',
        )
        for profile in ('default', 'neon'):
            blocks += runtime(timings, profile)
            builds += compilation(compiler, profile)
            result = timings[profile]['summary']['prefix64']['auto']
            print(
                f'{profile} prefix64 auto {result["full_over_mode"]:.3f}x, wins {result["wins_by_layout"]}'
            )
        keys = [
            timings['sources'],
            *[
                item
                for p in ('default', 'neon')
                for item in (timings[p]['functions'], compiler[p]['artifacts'])
            ],
        ]
        require(identity is None or keys == identity, 'source, code or IR changed between repetitions')
        identity = keys
    print(f'PASS {blocks} seven-way runtime blocks and {builds} four-way compilation blocks')
    print('exit 0')


if __name__ == '__main__':
    main()
