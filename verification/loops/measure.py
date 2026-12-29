"""Paired native timings and size costs of lowering finite AID loops.

Only consumes source from the optional, digest-pinned external examples.
Run from the repository root with python3 -B -m verification.loops.measure.
"""

import argparse
from hashlib import sha256
import json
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
from simd import machine_evidence
from verification.bench_native import run
from verification.frontend import checked_ir
from verification.vector.dispatch import MANIFEST, read_case, stats
from verification.vector.kernels import ARK, VESPER, sources
from verification.vector.linked import check_link

HERE = Path(__file__).resolve().parent
MODES = ('expand', 'auto', 'keep', '2', '4', '8', '16')
LABELS = ('full', 'automatic', 'single', 'two', 'four', 'eight', 'sixteen')
TASKS = (
    'sum64',
    'scan64',
    'prefix64',
    'poll_first',
    'poll_exhausted',
    'pick_dense',
    'pick_mixed',
    'convert16',
    'stripe',
)
PAIRS = tuple((0, i) for i in range(1, len(MODES)))


def inputs(args):
    examples = sources(args.ark, args.vesper)
    arrays = (HERE / 'arrays.aid').read_text(encoding='ascii')
    sample = (HERE.parent / 'sample.aid').read_text(encoding='ascii')
    require(sample.count('limit 4 ') == 1, 'sample changed')
    return {
        'convert16': examples[: examples.index('proc stripe(')],
        'stripe': examples[examples.index('proc stripe(') : examples.index('// Word-aligned')],
        'aid_pick': read_case(args.case)['dispatch.aid'].decode().split('proc aid_deliver', 1)[0],
        'prefix64': arrays[: arrays.index('proc scan64(')],
        'scan64': arrays[arrays.index('proc scan64(') : arrays.index('proc sum64(')],
        'sum64': arrays[arrays.index('proc sum64(') : arrays.index('// Nested')],
        'sample': sample.replace('limit 4 ', 'limit 256 '),
    }


def emit(work, source, profile, level):
    objects = []
    records = {}
    for name, text in source.items():
        module = compile_source(text, loops='keep')
        require(list(module.exports) == [name], 'unexpected input')
        results = {}
        for label, mode in zip(LABELS, MODES, strict=True):
            raw = checked_ir(text, module, True, simd=profile, loops=mode)
            edges = {}
            output = emit_bundle(raw, 'aarch64', level, simd=profile, loop_counts=edges)
            obj = output['obj']
            closed(obj)
            decoded = {}

            def inspect(symbol, instructions):
                decoded[symbol] = machine_evidence('aarch64', instructions)

            meta, _ = inspect_elf(obj, 'aarch64', {}, simd=profile, inspect_code=inspect)
            [symbol] = [s for s in meta['functions'] if s['global_symbol']]
            require(symbol['name'] == name and symbol['offset'] == 0, 'unexpected function placement')
            results[mode] = dict(
                sha256=symbol['sha256'],
                raw=len(raw),
                ir=len(output['ir']),
                code=symbol['bytes'],
                tables=sum(s['bytes'] for s in meta['sections'] if s['name'].startswith('.rodata')),
                edges=[edges[key][name] for key in ('raw', 'target')],
                **decoded[name],
            )
            (work / 'in.o').write_bytes(obj)
            path = work / (label + '_' + name + '.o')
            subprocess.run(
                ['objcopy', '--redefine-sym', f'{name}={path.stem}', work / 'in.o', path],
                check=True,
                timeout=60,
            )
            objects.append(path)
        records[name] = results
    return objects, records


def link(work, objects, records, reverse):
    bias = 32 if reverse else 0
    inputs = objects[::-1] if reverse else objects
    layout = 'SECTIONS { .measured ALIGN(128) : {\n'
    for obj in inputs:
        layout += f'. = ALIGN(128) + {bias}; {obj.name}(.text .text.*)\n'
    layout += '} } INSERT BEFORE .text;\n'
    (work / 'place.ld').write_text(layout)
    exe = work / 'bench'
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
            '-Wl,--no-relax,-T,place.ld,-z,noexecstack',
            HERE / 'measure.c',
            *[p.name for p in inputs],
            '-o',
            exe,
        ],
        cwd=work,
        check=True,
        timeout=60,
    )
    verified = check_link(exe, objects, 'aarch64')
    for label, mode in zip(LABELS, MODES, strict=True):
        for name, results in records.items():
            entry = verified[label + '_' + name]
            require(
                entry['address'] % 128 == bias and entry['sha256'] == results[mode]['sha256'],
                'unaligned or changed code',
            )
    addresses = [verified[p.stem]['address'] for p in inputs]
    require(addresses == sorted(set(addresses)), 'wrong order')
    return exe, verified


def compare(layouts, iterations):
    result = {}
    for task in TASKS:
        left, right = [item['data'][task] for item in layouts]
        require(left['checksum'] == right['checksum'], 'different result between layouts')
        rows = left['blocks_ns'] + right['blocks_ns']
        timings = {}
        for i, mode in enumerate(MODES):
            ratios = [median(r[0] / r[i] for r in one['blocks_ns']) for one in (left, right)]
            wins = [sum(r[i] < r[0] for r in one['blocks_ns']) for one in (left, right)]
            timings[mode] = dict(
                ns=stats([r[i] / iterations for r in rows]),
                full_over_mode=median(r[0] / r[i] for r in rows),
                ratio_by_layout=ratios,
                wins_by_layout=wins,
            )
        result[task] = timings
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case', required=True, type=Path)
    parser.add_argument('--ark', required=True, type=Path)
    parser.add_argument('--vesper', required=True, type=Path)
    parser.add_argument('--cpu', type=int, required=True)
    parser.add_argument('--rounds', type=int, default=28)
    parser.add_argument('--iterations', type=int, default=65536)
    parser.add_argument('--out', required=True, type=Path)
    args = parser.parse_args()
    require(platform.system() == 'Linux' and platform.machine() == 'aarch64', 'AArch64 Linux only')
    require(
        14 <= args.rounds <= 140
        and args.rounds % 14 == 0
        and 1024 <= args.iterations <= 1048576
        and args.iterations % 1024 == 0,
        'bad sample size',
    )
    os.sched_setaffinity(0, {args.cpu})
    require(os.sched_getaffinity(0) == {args.cpu}, 'unexpected CPU')
    source = inputs(args)
    info = dict(
        target='aarch64',
        kernel=platform.release(),
        cpu=args.cpu,
        llvm=version(),
        level=2,
        cc=subprocess.check_output(['cc', '--version'], text=True, timeout=30).splitlines()[0],
        case=MANIFEST,
        ark=ARK,
        vesper=VESPER,
        sources={k: sha256(v.encode()).hexdigest() for k, v in source.items()},
        modes=MODES,
        labels=LABELS,
        rounds=args.rounds,
        iterations=args.iterations,
        warmup=7,
    )
    with TemporaryDirectory(prefix='aid-measure-loops-') as tmp:
        work = Path(tmp)
        for profile in (None, 'neon'):
            name = profile or 'default'
            print('compiling', name, flush=True)
            objects, records = emit(work, source, profile, 2)
            layouts = []
            for reverse in (False, True):
                exe, checked = link(work, objects, records, reverse)
                data = run(exe, args.rounds, args.iterations, TASKS, MODES, PAIRS)
                layouts.append(dict(symbols=checked, data=data))
            info[name] = dict(functions=records, layouts=layouts, summary=compare(layouts, args.iterations))
    with args.out.open('x') as out:
        json.dump(info, out, sort_keys=True, indent=2)
        out.write('\n')
    print('exit 0')


if __name__ == '__main__':
    main()
