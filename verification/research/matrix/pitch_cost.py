"""Local native cost of a pitched transpose versus a contiguous input with explicit packing."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory

from aidllvm import resolve_simd, version
from aidwindow import bindings
from objectinfo import require
from verification.lumen import digest, stats, output
from verification.lumen.execution import run
from verification.native import native_target
from verification.proof import z3_api
from .variable import HERE, build


def measure(work, lib, target, profile, width, rounds, reverse):
    info, meta = build(work, lib, target, profile, 3, width)
    (work / 'surfaces.h').write_text(bindings.unsafe_header(info), encoding='ascii')
    run(
        work,
        'cc',
        '-std=c11',
        '-O3',
        '-Wall',
        '-Wextra',
        '-Werror',
        '-fno-lto',
        '-no-pie',
        '-I.',
        f'-DROUNDS={rounds}',
        f'-DREVERSE={int(reverse)}',
        f'-DWORD=uint{width}_t',
        f'-DWINDOW=aid_window_from_surface{width}',
        f'-DFLAT=from_surface{width}',
        HERE / 'pitch_cost.c',
        f'view{width}.o',
        f'flat{width}.o',
        '-o',
        'timer',
    )
    samples = run(work, work / 'timer', timeout=300).decode('ascii').splitlines()
    require(len(samples) == 4 * rounds, 'incomplete timing run')
    results = []
    for pitch in (8, 13, 31, 64):
        pairs = []
        for line in samples:
            p, first, reps, baseline, candidate = map(int, line.split())
            if p == pitch:
                require(
                    first == (len(pairs) + reverse) % 2 and reps == 262144 and min(baseline, candidate) > 0,
                    'incomplete timing pair',
                )
                pairs.append(dict(first=first, calls=reps, flat_ns=baseline, pitched_ns=candidate))
        require(len(pairs) == rounds, 'missing pitch')
        flat = [v['flat_ns'] / v['calls'] for v in pairs]
        pitched = [v['pitched_ns'] / v['calls'] for v in pairs]
        ratios = [a / b for a, b in zip(flat, pitched, strict=True)]
        result = dict(
            pitch=pitch,
            flat=stats(flat),
            pitched=stats(pitched),
            median_ratio=median(ratios),
            wins=sum(v > 1 for v in ratios),
            pairs=pairs,
        )
        print(
            f'{profile or "scalar"} u{width} pitch={pitch}: {median(flat):.2f} -> {median(pitched):.2f} ns, '
            f'{median(ratios):.3f}x, {result["wins"]}/{rounds}',
            flush=True,
        )
        results.append(result)
    return dict(
        word_bits=width,
        profile=profile,
        object_sha256=meta['object_sha256'],
        reference_sha256=digest((work / f'flat{width}.o').read_bytes()),
        results=results,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', required=True, type=Path)
    parser.add_argument('--rounds', type=int, default=20)
    parser.add_argument('--reverse', action='store_true', help='reverse the profile and pair order')
    args = parser.parse_args()
    require(4 <= args.rounds <= 100 and not args.rounds % 4, 'need 4..100 pairs, multiple of four')
    output(args.json)
    lib = z3_api()
    target = native_target()
    active = sorted(os.sched_getaffinity(0))
    with TemporaryDirectory() as name:
        work = Path(name)
        shapes = [(profile, bits) for profile in (None, resolve_simd(target, 'auto')) for bits in (32, 64)]
        if args.reverse:
            shapes.reverse()
        data = [
            measure(work, lib, target, profile, bits, args.rounds, args.reverse) for profile, bits in shapes
        ]
        cc = run(work, 'cc', '-dumpfullversion').decode('ascii').strip()
    require(active == sorted(os.sched_getaffinity(0)), 'CPU affinity changed during measurement')
    with args.json.open('x') as out:
        json.dump(
            dict(
                host=target,
                affinity=active,
                llvm=version(),
                cc=cc,
                rounds=args.rounds,
                reverse=args.reverse,
                builds=data,
            ),
            out,
            indent=2,
            sort_keys=True,
        )
        out.write('\n')


if __name__ == '__main__':
    main()
