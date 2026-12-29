"""Repeat Lumen's frame benchmark with host-native objects in both link orders."""

import argparse
import csv
import json
import os
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory

from aidllvm import version
from objectinfo import elf_sections, require
from verification.lumen import case, digest, output, report, stats
from verification.lumen.builds import build
from verification.lumen.execution import CFLAGS, run
from verification.native import native_target

SLOTS = ('expand', 'keep', 'group4')
SYMBOLS = ('over16', 'fork16', 'diff16', 'flat16')


def text(data, target):
    (segment,) = [s for s in elf_sections(data, target) if s.name == '.text']
    return segment.read(data)


def sensors(cpu):
    sample = {}
    for path in Path('/sys/class/thermal').glob('thermal_zone*'):
        try:
            label = (path / 'type').read_text().strip()
            if label.startswith(('cpuss-', 'cpu-', 'x86_pkg_temp')):
                sample[path.name + '_' + label + '_mC'] = int((path / 'temp').read_text())
        except (OSError, ValueError):
            pass
    try:
        sample['kHz'] = int(Path(f'/sys/devices/system/cpu/cpu{cpu}/cpufreq/scaling_cur_freq').read_text())
    except (OSError, ValueError):
        pass
    return sample


def link(folder, target, modes, reverse):
    inputs = []
    for label, mode in zip(SLOTS, modes, strict=True):
        src = folder / mode / 'artifacts' / target / 'raster.o'
        dst = folder / f'{label}.o'
        run(folder, 'objcopy', *[f'--redefine-sym={k}={label}_{k}' for k in SYMBOLS], src, dst)
        require(
            text(src.read_bytes(), target) == text(dst.read_bytes(), target), 'code changed when renaming'
        )
        inputs.append(dst)
    if reverse:
        inputs.reverse()
    exe = folder / ('-'.join(modes) + ('-reverse' if reverse else '-direct'))
    run(folder, 'cc', *CFLAGS, '-DLOOP_BENCH', 'bench.c', *inputs, '-o', exe)
    return exe


def summarize(modes, lines):
    rows = list(csv.DictReader(lines.splitlines()))
    require(len(rows) == 90, 'incomplete frame sample')
    times = {m: [] for m in modes}
    for r in range(30):
        block = rows[r * 3 : r * 3 + 3]
        require({t['profile'] for t in block} == set(SLOTS), 'missing frame profile')
        for j, t in enumerate(block):
            require(
                int(t['round']) == r + 1 and int(t['position']) == j + 1 and int(t['frames']) == 48,
                'bad sample order',
            )
            require(int(t['ns']) > 0, 'nonpositive timing')
            times[modes[SLOTS.index(t['profile'])]].append(int(t['ns']))
    for slot in SLOTS:
        for i in range(3):
            require(sum(r['profile'] == slot for r in rows[i::3]) == 10, 'position imbalance')
    info = {}
    for mode, samples in times.items():
        ratios = [base / value for base, value in zip(times['expand'], samples, strict=True)]
        info[mode] = dict(
            microseconds_per_frame=stats([t / 48000 for t in samples]),
            speedup=median(ratios),
            wins=sum(r > 1 for r in ratios),
            raw_ns=samples,
        )
    return info


def measure(read, cpu, folder, path):
    target = native_target()
    meta = json.loads(read(f'artifacts/{target}/checks.json'))['modules']['raster']
    variants = build(read, folder, target, meta['profile'], target, 'raster', meta)
    for mode in variants:
        obj = (folder / mode / 'artifacts' / target / 'raster.o').read_bytes()
        variants[mode]['sha256'] = digest(obj)
    require(
        meta['sha256']
        == variants['expand']['sha256']
        == variants['auto']['sha256']
        == variants['16']['sha256'],
        'different controls, repeat all policies',
    )
    (folder / 'bench.c').write_bytes(read('tests/bench.c', binary=True))
    tasks = []
    for modes in [('expand', 'keep', '4'), ('expand', '2', '8')]:
        for reverse in [False, True]:
            tasks.append((modes, reverse, link(folder, target, modes, reverse)))
    records = []
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'wrong CPU')
    for modes, reverse, exe in tasks:
        before = sensors(cpu)
        rows = run(folder, exe)
        after = sensors(cpu)
        data = summarize(modes, rows.decode('ascii'))
        records.append(dict(modes=modes, reverse=reverse, before=before, after=after, times=data))
        print(
            'reverse' if reverse else 'direct',
            'us/frame',
            ' '.join(f'{m}={x["microseconds_per_frame"]["median"]:.3f}' for m, x in data.items()),
        )
    report(
        path,
        host=target,
        cpu=cpu,
        llvm=version(),
        profile=meta['profile'],
        variants=variants,
        warmup=12,
        rounds=30,
        batch=48,
        runs=records,
    )
    print('PASS 4 sessions, 360 batches x 48 frames, over16 + fork16, equal buffers')
    print('exit 0')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lumen', type=Path)
    parser.add_argument('--cpu', type=int, required=True)
    parser.add_argument('--json', type=Path)
    args = parser.parse_args()
    require(args.cpu in os.sched_getaffinity(0), 'CPU unavailable')
    output(args.json, args.lumen)
    with TemporaryDirectory(prefix='aid-frame-time-') as tmp:
        measure(case(args.lumen), args.cpu, Path(tmp), args.json)


if __name__ == '__main__':
    main()
