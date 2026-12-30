"""Time the third CGLS step in one trusted local Scan module per precision and target."""

import argparse
import json
from pathlib import Path
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

from objectinfo import require

HERE = Path(__file__).parent


def summarize(raw):
    row = json.loads(raw)
    require(
        row['modes'] == ['strips', 'forward', 'advance'] and row['calls'] == [225026, 114435, 1],
        'different workload or call count',
    )
    require(row['iteration'] == 3 and row['views'] == 96, 'wrong solver snapshot')
    times = row['times']
    require(
        len(times) == 3 and all(len(series) == 40 and min(series) > 0 for series in times),
        'incomplete sample series',
    )
    if row['profile'] == 'node':
        require(
            row['checkedViews'] == [1, 3, 95, 96, 128, 129, 255, 256]
            and row['steps'] == sum(row['stopAt']),
            'incomplete state checks',
        )
    print(json.dumps(row, separators=(',', ':')), flush=True)
    stats = [(median(s), sorted(s)[37]) for s in times]
    print(
        'PASS',
        row['profile'],
        row['precision'],
        'median/p95 us',
        *(f'{m:.3f}/{p95:.3f}' for m, p95 in stats),
        f'vs strips {stats[0][0] / stats[2][0]:.3f}x',
        f'vs forward {stats[1][0] / stats[2][0]:.3f}x',
        flush=True,
    )


def check(directory, temp, precision):
    folder = directory / 'build' / ('native-' + precision)
    for bundle in (directory / 'build' / precision, folder):
        subprocess.run(['sha256sum', '-c', '--quiet', 'SHA256SUMS'], cwd=bundle, check=True, timeout=60)
    fixture = temp / (precision + '.bin')
    # Fresh fixture, same state, same order of the three schedules in both hosts.
    result = subprocess.check_output(
        ['node', HERE / 'scan_solver.mjs', directory, precision, fixture], cwd=directory, timeout=240
    )
    summarize(result)
    exe = temp / ('step-' + precision)
    flags = ['-DSINGLE'] if precision == 'f32' else []
    subprocess.run(
        [
            'cc',
            '-std=c11',
            '-O3',
            '-Wall',
            '-Wextra',
            '-Werror',
            '-ffp-contract=off',
            '-fno-fast-math',
            *flags,
            '-I',
            folder,
            HERE / 'scan_solver.c',
            folder / 'module.o',
            '-lm',
            '-o',
            exe,
        ],
        check=True,
        timeout=60,
    )
    summarize(subprocess.check_output([exe, fixture], timeout=150))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--reverse', action='store_true', help='time f64 before f32')
    args = parser.parse_args()
    with TemporaryDirectory(prefix='aid-step-') as name:
        for precision in ('f64', 'f32') if args.reverse else ('f32', 'f64'):
            check(args.directory.resolve(), Path(name), precision)


if __name__ == '__main__':
    main()
