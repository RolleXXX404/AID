"""Separate alias metadata from NEON on a native AArch64 Linux host."""

import argparse
from hashlib import sha256
import json
from math import ceil
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

from aidllvm import emit_bundle, version
from audit import closed
from check import compile_source
from objectinfo import inspect_elf, require
from verification.bench_native import link, run
from verification.frontend import ROOT, checked_ir
from verification.proof_cases import reader
from simd import machine_evidence

ARK = '5a06e07e3ebcacaa7c7977ff827559a2f8d18190ffca26fa77fc207cefbc0664'
VESPER = 'd04e49231d1b6315bec0a64a3d06b981fd098afa6f013f43eb869a8162f4aa72'
ORDER = ('base', 'exclusive', 'isa', 'simd')
SYMBOLS = ('mix8', 'bias7', 'convert16', 'stripe')
PAIRS = ((0, 3), (0, 1), (1, 3), (2, 3))
TESTS = tuple(
    name + offset + consume for consume in ('', '_late') for name in SYMBOLS for offset in ('', '+word')
)


def sources(ark, vesper):
    image = reader(vesper, VESPER)('aid/terrain.aid')
    parity = reader(ark, ARK)('aid/weave.aid')
    return '\n'.join(
        [
            image[image.index('fn rgba(') : image.index('// Coordinates')],
            parity[parity.index('proc stripe(') :],
            (ROOT / 'examples/systems/simd.aid').read_text(encoding='ascii'),
        ]
    )


def variants(work, text, opt):
    module = compile_source(text, 'aarch64')
    raw = checked_ir(text, module, True)
    alias = checked_ir(text, module, True, simd='neon')
    require(alias.replace('ptr noalias', 'ptr') == raw, 'uncontrolled IR change')
    paths, records = {}, {}
    for label in ORDER:
        ir = alias if label in ('exclusive', 'simd') else raw
        profile = 'neon' if label in ('isa', 'simd') else None
        obj = emit_bundle(ir, 'aarch64', opt, simd=profile)['obj']
        closed(obj)
        path = work / (label + '.o')
        path.write_bytes(obj)
        paths[label] = [path]
        evidence = {}

        def observe(name, decoded):
            evidence[name] = machine_evidence('aarch64', decoded)

        meta, _ = inspect_elf(obj, 'aarch64', {}, simd=profile, inspect_code=observe)
        rows = {
            r['name']: dict(bytes=r['bytes'], sha256=r['sha256'], **evidence[r['name']])
            for r in meta['functions']
            if r['global_symbol']
        }
        require(set(rows) == set(SYMBOLS), 'unexpected benchmark functions')
        if label == 'simd':
            require(all(r['packed_opcodes'] for r in rows.values()), 'no packed instructions')
        if not profile:
            require(not any(r['vector_instructions'] for r in rows.values()), 'baseline uses vectors')
        records[label] = rows
    return paths, records


def combined(layouts, count):
    summary = {}
    for task in TESTS:
        left, right = [r['results'][task] for r in layouts]
        require(left['checksum'] == right['checksum'], 'layout changed the checksum')
        blocks = left['blocks_ns'] + right['blocks_ns']
        timings = {}
        for name, column in zip(ORDER, zip(*blocks, strict=True), strict=True):
            timings[name] = dict(
                median=median(column) / count, p95=sorted(column)[ceil(len(column) * 0.95) - 1] / count
            )
        ratios = [r['median_ratios'][0] for r in (left, right)]
        wins = [r['wins'][0] for r in (left, right)]
        size = len(blocks) // 2
        if min(ratios) >= 1.05 and min(wins) >= size * 0.75:
            winner = 'simd'
        elif max(ratios) <= 1 / 1.05 and all(
            sum(b[0] < b[3] for b in r['blocks_ns']) >= size * 0.75 for r in (left, right)
        ):
            winner = 'base'
        else:
            winner = 'unclear'
        summary[task] = dict(
            ns=timings,
            winner=winner,
            ratios=ratios,
            wins=wins,
            base_over_simd=median(row[0] / row[3] for row in blocks),
        )
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ark', required=True, type=Path)
    parser.add_argument('--vesper', required=True, type=Path)
    parser.add_argument('--cpu', required=True, type=int)
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--rounds', type=int, default=32)
    parser.add_argument('--iterations', type=int, default=524288)
    args = parser.parse_args()
    require(platform.machine() == 'aarch64' and platform.system() == 'Linux', 'AArch64 Linux only')
    require(
        8 <= args.rounds <= 256 and args.rounds % 8 == 0 and 1 <= args.iterations <= 2**27, 'bad workload'
    )
    os.sched_setaffinity(0, {args.cpu})
    require(os.sched_getaffinity(0) == {args.cpu}, 'CPU mismatch')
    text = sources(args.ark, args.vesper)
    info = dict(
        llvm=version(),
        cpu=args.cpu,
        kernel=platform.release(),
        target='aarch64',
        compiler=subprocess.check_output(['cc', '--version'], text=True, timeout=30).splitlines()[0],
        ark=ARK,
        vesper=VESPER,
        source_sha256=sha256(text.encode()).hexdigest(),
        order=ORDER,
        pairs=PAIRS,
        rounds=args.rounds,
        iterations=args.iterations,
    )
    with TemporaryDirectory(prefix='aid-vector-native-') as tmp:
        work = Path(tmp)
        for opt in (2, 3):
            paths, records = variants(work, text, opt)
            layouts = []
            for reverse in (False, True):
                exe, addresses = link(
                    work, paths, records, reverse, driver=Path(__file__).resolve().with_suffix('.c')
                )
                results = run(exe, args.rounds, args.iterations, TESTS, ORDER, PAIRS)
                layouts.append(dict(addresses=addresses, results=results))
            info[f'O{opt}'] = dict(
                symbols=records, layouts=layouts, summary=combined(layouts, args.iterations)
            )
    with args.out.open('x') as out:
        json.dump(info, out, indent=2)
        out.write('\n')
    print('exit 0')


if __name__ == '__main__':
    main()
