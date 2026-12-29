"""Paired host comparison of two separate calls and their proved fusion."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
from statistics import median
import tempfile

from aidllvm import SIMD_DEFAULTS, version
from objectinfo import require
from verification.lumen.bench import sensors
from verification.lumen.execution import run
from verification.native import native_target
from verification.vector.checks import CFLAGS

from .compiler import build
from .fusion_cross import HERE, source
from .timing import summary


def generate(folder, target, profile, lanes, schedule):
    def law(name):
        return source(name).replace('Lane=32', f'Lane={lanes}')

    objects = []
    headers = []
    stats = {}
    pairs = [
        ('floor', {}),
        ('ceiling', {}),
        ('floor', dict(then=law('ceiling'), against=law('clip'))),
    ]
    for key, extra in pairs:
        checked, files = build(
            law(key),
            schedule=schedule,
            strict=True,
            target=target,
            profile=profile,
            opt=3,
            require_simd=bool(profile),
            **extra,
        )
        name = checked.spec.law.name
        meta = json.loads(files['report.json'])
        fn = meta['object']['functions'][0]
        headers.append(files['module.h'])
        objects.append(name + '.o')
        (folder / objects[-1]).write_bytes(files['module.o'])
        stats[name] = dict(
            text=fn['bytes'],
            instructions=fn['instructions'],
            vector_math=checked.selected.vector_ops,
            decision=checked.decision,
            sha256=sha256(files['module.o']).hexdigest(),
        )
    (folder / 'entrypoints.h').write_bytes(b'\n'.join(headers))
    return objects, stats


def measure(folder, items, args, lanes):
    run(
        folder,
        'cc',
        *CFLAGS,
        '-I.',
        '-no-pie',
        '-fno-tree-vectorize',
        f'-DREPS={args.calls}',
        f'-DPAIRS={args.pairs}',
        f'-DLANES={lanes}',
        HERE / 'fusion_timing.c',
        *items,
        '-o',
        'measure',
    )
    start = sensors(args.cpu)
    output = run(folder, folder / 'measure').splitlines()
    end = sensors(args.cpu)
    rows = []
    for line in output:
        n, a, b = map(int, line.split())
        require(n == len(rows) and min(a, b) > 0, 'incomplete sample')
        rows.append((a, b))
    require(len(rows) == args.pairs, 'incomplete paired measurement')
    return dict(
        pairs_ns=rows,
        separate=summary([a / args.calls for a, b in rows]),
        fused=summary([b / args.calls for a, b in rows]),
        median_ratio=median(a / b for a, b in rows),
        fused_faster=sum(a > b for a, b in rows),
        start=start,
        end=end,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cpu', type=int, required=True)
    parser.add_argument('--pairs', type=int, default=40)
    parser.add_argument('--calls', type=int, default=131072)
    parser.add_argument('--json', type=Path, required=True)
    parser.add_argument('--sweep', action='store_true', help='also measure 4, 8, 16 and 64 words on scalar')
    args = parser.parse_args()
    require(1 <= args.pairs <= 4096 and 64 <= args.calls <= 2**26, 'invalid measurement size')
    require(not args.json.exists() and not args.json.is_symlink(), 'choose a new report file')
    os.sched_setaffinity(0, {args.cpu})
    target = native_target()
    report = dict(
        cpu=args.cpu,
        target=target,
        llvm=version(),
        warmup=4,
        calls=args.calls,
        pairs=args.pairs,
        results={},
    )
    with tempfile.TemporaryDirectory() as work:
        choices = [('tile', 32, None), ('auto', 32, None), ('auto', 32, SIMD_DEFAULTS[target])]
        if args.sweep:
            choices.extend(('auto', n, None) for n in (4, 8, 16, 64))
        for schedule, lanes, profile in choices:
            folder = Path(work)
            items, stats = generate(folder, target, profile, lanes, schedule)
            key = f'{schedule}-{profile or "scalar"}-{lanes}'
            results = report['results'][key] = dict(objects=stats)
            for label, order in [('direct', items), ('reverse', items[::-1])]:
                result = results[label] = measure(folder, order, args, lanes)
                print(
                    f'PASS {key} {label} separate={result["separate"]} fused={result["fused"]} paired_ratio={result["median_ratio"]:.3f} faster={result["fused_faster"]}/{args.pairs}',
                    flush=True,
                )
    with args.json.open('x') as out:
        json.dump(report, out, sort_keys=True, indent=2)
        out.write('\n')


if __name__ == '__main__':
    main()
