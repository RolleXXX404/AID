"""Recompute the archived SIMD tables offline, without the external projects."""

import argparse
import csv
import json
from pathlib import Path
from statistics import median

from objectinfo import require
from verification.bench_native import summary
from verification.vector.dispatch import MANIFEST, sha, stats, summarize
from verification.vector.kernels import ARK, VESPER, ORDER, PAIRS, TESTS, combined


def dispatch(root, data, level):
    record = data[level]
    samples = 0
    checks = {}
    for reference in ('rust', 'aid_default'):
        measurement = record['comparisons'][reference]
        rows = []
        for i in (0, 1):
            name = f'{level}-{reference}-{i}.csv'
            contents = (root / name).read_bytes()
            require(sha(contents) == data['raw_sha256'][name], f'checksum mismatch in {name}')
            rows.extend(csv.DictReader(contents.decode('ascii').splitlines()))
            symbols = measurement['layouts'][i]['symbols']
            for task in ('pick', 'deliver'):
                left, right = (symbols[prefix + '_' + task] for prefix in ('aid', 'rust'))
                require(left['address'] % 64 == right['address'] % 64, 'alignment mismatch')
                require((left['address'] < right['address']) == (i == 0), 'wrong layout')
                for impl, prefix, entry in (
                    ('aid', 'aid', left),
                    (reference, 'rust' if reference == 'rust' else 'aid', right),
                ):
                    original = record[impl]['functions'][prefix + '_' + task]
                    require(
                        all(entry[key] == original[key] for key in ('sha256', 'bytes')),
                        'wrong linked function',
                    )
        actual = summarize(rows, data['pairs'], data['scale'])
        require(json.loads(json.dumps(actual)) == measurement['runtime'], 'runtime summary mismatch')
        samples += len(rows)
        for task, row in actual.items():
            require(checks.setdefault(task, row['checksum']) == row['checksum'], 'different input results')
            if task.endswith('pipeline'):
                print(
                    f'{level} {reference:11} {task:16} {row["aid_ns"]["median"]:.3f} vs '
                    f'{row["reference_ns"]["median"]:.3f} ns, {row["reference_over_aid"]["median"]:.3f}x, '
                    f'{row["aid_wins"]}/{row["pairs"]} {row["winner"]}'
                )
    return samples


def compilation(data):
    for name in ('cli', 'backend'):
        times = data['O2_emission'][name]
        rows = times['blocks_ns']
        require(
            len(rows) == data['pairs'] and all(len(r) == 2 and min(r) > 0 for r in rows),
            'bad compiler blocks',
        )
        for side, values in zip(('base_ms', 'simd_ms'), zip(*rows, strict=True), strict=True):
            require(stats([v / 1e6 for v in values]) == times[side], 'compile time mismatch')
        require(median(b / a for a, b in rows) == times['simd_over_base'], 'compilation ratio mismatch')
        require(sum(b < a for a, b in rows) == times['simd_faster'], 'compilation wins mismatch')


def kernels(data, level):
    record = data[level]
    require(
        tuple(data['order']) == ORDER and tuple(map(tuple, data['pairs'])) == PAIRS, 'bad variant names'
    )
    for layout in record['layouts']:
        for name in TESTS:
            measured = layout['results'][name]
            rows = measured['blocks_ns']
            require(
                len(rows) == data['rounds'] and all(len(r) == 4 and min(r) > 0 for r in rows), 'bad blocks'
            )
            rebuilt = summary(rows, data['iterations'], PAIRS)
            require(all(measured[k] == v for k, v in rebuilt.items()), f'summary mismatch in {name}')
    require(combined(record['layouts'], data['iterations']) == record['summary'], 'kernel timing mismatch')
    return len(TESTS) * 2 * data['rounds']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    folder = parser.parse_args().directory

    def load(name):
        return json.loads((folder / name).read_text(encoding='utf-8'))

    timings, objects, arrays = map(load, ('summary.json', 'objects.json', 'kernels.json'))
    require(
        objects['manifest'] == timings['manifest'] == MANIFEST
        and arrays['ark'] == ARK
        and arrays['vesper'] == VESPER,
        'unexpected source manifest',
    )
    require(objects['source_sha256'] == timings['source_hashes']['dispatch.aid'], 'case changed')
    require(
        timings['host'] == objects['target'] == arrays['target']
        and timings['cpu'] == objects['cpu'] == arrays['cpu']
        and objects['profile'] == timings['profile'],
        'mixed measurement environments',
    )
    compilation(objects)
    samples = blocks = 0
    for level in ('O2', 'O3'):
        target = objects[level][objects['target']]
        for profile, name in ((objects['profile'], 'aid'), ('base', 'aid_default')):
            timed = timings[level][name]
            require(
                timed['sha256'] == target[profile]['sha256']
                and all(value == target[profile][key] for key, value in timed.items()),
                'timed object differs from inspected object',
            )
        samples += dispatch(folder, timings, level)
        blocks += kernels(arrays, level)
    print(
        f'PASS {samples} dispatch pairs, {blocks} kernel blocks, {2 * objects["pairs"]} compilation pairs'
    )
    print('exit 0')


if __name__ == '__main__':
    main()
