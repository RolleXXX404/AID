"""Host-only paired timings and replay of each translation validation script."""

import argparse
from hashlib import sha256
import json
from math import ceil
import os
from pathlib import Path
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

from aidllvm import SIMD_DEFAULTS, version
from objectinfo import require
import solver_bridge
from verification.lumen.bench import sensors, text
from verification.native import native_target
from verification.proof import z3_api
from verification.proof_cases import split_query, timed_replay

from .compiler import build

HERE = Path(__file__).parent
NAMES = ('transform', 'matmul')
MODES = ('serial', 'serial_simd', 'tile', 'tile_simd')
AUTO_MODES = ('serial', 'tile_simd', 'tile', 'auto_simd')
PATHS = ('success', 'early', 'last')


def summary(values):
    return dict(median=median(values), p95=sorted(values)[ceil(len(values) * 0.95) - 1])


def generate(work, target, profile, opt, extent=None, modes=MODES):
    objects = []
    stats = {}
    scripts = {}
    for name in NAMES:
        src = (HERE / 'cases' / (name + '.aid')).read_text()
        if extent:
            src = src.replace('=3' if name == 'transform' else '=4', f'={extent}')
        stats[name] = {}
        for slot, mode in zip('abcd', modes, strict=True):
            simd = profile if mode.endswith('_simd') else None
            check, files = build(
                src, target=target, profile=simd, schedule=mode.split('_')[0], opt=opt, strict=True
            )
            data = files['module.o']
            obj = work / f'{slot}_{name}.o'
            (work / 'one.o').write_bytes(data)
            subprocess.run(
                ['objcopy', f'--redefine-sym={name}={slot}_{name}', str(work / 'one.o'), obj],
                check=True,
                timeout=30,
            )
            require(text(obj.read_bytes(), target) == text(data, target), 'timing changed machine code')
            objects.append(obj)
            meta = json.loads(files['report.json'])
            code = meta['object']['functions'][0]
            stats[name][mode] = dict(
                text=code['bytes'],
                sha256=sha256(data).hexdigest(),
                instructions=code['instructions'],
                vector_math=check.selected.vector_ops,
                opcodes=meta['simd']['functions'][name]['packed_opcodes'] if simd else {},
            )
            if slot == 'd':
                for label, item in [
                    ('base', check.baseline.before),
                    ('raw', check.selected.before),
                    ('target', check.selected.after),
                ]:
                    scripts[f'{name}_{label}'] = item.script.encode()
    return objects, stats, scripts


def frame_rows(raw, reps, rounds, modes=MODES):
    samples = {name: {p: [] for p in PATHS} for name in NAMES}
    for line in raw.splitlines():
        task, path, r, *timings = map(int, line.split())
        require(0 <= task < len(NAMES) and 0 <= path < len(PATHS), 'unexpected task')
        group = samples[NAMES[task]][PATHS[path]]
        require(r == len(group) and len(timings) == 4 and min(timings) > 0, 'bad sample')
        group.append(timings)
    result = {}
    for name, paths in samples.items():
        result[name] = {}
        for p, rows in paths.items():
            require(len(rows) == rounds, 'incomplete sample')
            summary_ns = {
                k: summary([i / reps for i in col])
                for k, col in zip(modes, zip(*rows, strict=True), strict=True)
            }
            speedups = {}
            for key, base, candidate in [('scalar', 0, 2), ('simd', 1, 3), ('packed_vs_scalar', 0, 3)]:
                speedups[key] = dict(
                    ratio=median(r[base] / r[candidate] for r in rows),
                    wins=sum(r[base] > r[candidate] for r in rows),
                )
            result[name][p] = dict(ns_per_call=summary_ns, speedups=speedups, raw_ns=rows)
            print(
                name,
                p,
                ' '.join(f'{k}={summary_ns[k]["median"]:.3f}' for k in modes),
                f'paired={speedups["simd"]["ratio"]:.3f}x',
                flush=True,
            )
    return result


def repeat(scripts, rounds):
    lib = z3_api()
    times = {key: [] for key in scripts}
    groups = [(key, *split_query(script)) for key, script in scripts.items()]
    for r in range(-2, rounds):
        for delta in range(len(groups)):
            key, head, checks = groups[(r + delta) % len(groups)]
            elapsed = timed_replay(lib, head, checks)
            if r >= 0:
                times[key].append(elapsed)
    result = {}
    for name, script in scripts.items():
        rows = times[name]
        result[name] = dict(
            bytes=len(script),
            sha256=sha256(script).hexdigest(),
            queries=len(rows[0]),
            sum_ns=summary([sum(t) for t in rows]),
            raw_ns=rows,
        )
        stats = result[name]
        print(
            name,
            stats['bytes'],
            'bytes',
            stats['queries'],
            'queries',
            f'median={stats["sum_ns"]["median"] / 1e6:.3f} p95={stats["sum_ns"]["p95"] / 1e6:.3f} ms',
        )
    return result


def measure(args, work):
    host = native_target()
    profile = SIMD_DEFAULTS[host]
    modes = AUTO_MODES if args.compare_auto else MODES
    objects, stats, scripts = generate(work, host, profile, args.opt, args.extent, modes)
    targets = []
    for label, items in [('direct', objects), ('reverse', objects[::-1])]:
        exe = work / label
        subprocess.run(
            [
                'cc',
                '-O2',
                '-Wall',
                '-Wextra',
                '-Werror',
                '-std=c11',
                '-fno-lto',
                '-no-pie',
                f'-DREPS={args.reps}',
                f'-DSETS={args.sets}',
                *([f'-DEXTENT={args.extent}'] if args.extent else []),
                HERE / 'timing.c',
                *items,
                '-o',
                exe,
            ],
            check=True,
            timeout=60,
        )
        targets.append(exe)
    print(host, profile, 'O' + str(args.opt), args.sets * 24, 'blocks of 4,', args.reps, 'calls per sample')
    for name in NAMES:
        print(name, 'text', *(stats[name][m]['text'] for m in modes), 'bytes')
    os.sched_setaffinity(0, {args.cpu})
    require(os.sched_getaffinity(0) == {args.cpu}, 'cannot pin requested CPU')
    runs = []
    for exe in targets:
        before = sensors(args.cpu)
        raw = subprocess.check_output([exe], timeout=300)
        after = sensors(args.cpu)
        print(exe.name, flush=True)
        data = frame_rows(raw, args.reps, 24 * args.sets, modes)
        runs.append(dict(link=exe.name, results=data, before=before, after=after))
    queries = repeat(scripts, args.proofs)
    result = dict(
        host=host,
        profile=profile,
        level=args.opt,
        llvm=version(),
        z3=solver_bridge.version(),
        modes=modes,
        reps=args.reps,
        rounds=24 * args.sets,
        cpu=args.cpu,
        code=stats,
        runs=runs,
        proofs=queries,
        proof_rounds=args.proofs,
        proof_warmups=2,
    )
    if args.extent:
        result['extent'] = args.extent
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cpu', type=int, required=True)
    parser.add_argument('--json', type=Path)
    parser.add_argument('--compare-auto', action='store_true', help='time tile vs auto in the SIMD profile')
    parser.add_argument('-O', type=int, dest='opt', choices=[2, 3], default=3)
    parser.add_argument('--reps', type=int, default=131072)
    parser.add_argument('--sets', type=int, default=2)
    parser.add_argument('--proofs', type=int, default=24)
    parser.add_argument('--extent', type=int, choices=range(1, 9), help='use this side for both kernels')
    args = parser.parse_args()
    require(args.cpu in os.sched_getaffinity(0), 'CPU unavailable')
    require(
        64 <= args.reps <= 1 << 24
        and args.reps % 64 == 0
        and 1 <= args.sets <= 16
        and 1 <= args.proofs <= 256,
        'invalid sampling budget',
    )
    with TemporaryDirectory(prefix='aid-matrix-time-') as tmp:
        result = measure(args, Path(tmp))
    if args.json:
        with args.json.open('x') as out:
            json.dump(result, out, indent=2)
            out.write('\n')
    print('exit 0')


if __name__ == '__main__':
    main()
