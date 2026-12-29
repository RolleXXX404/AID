#!/usr/bin/env python3
"""Measure the same bounded retry bodies across the local CFG change on native AArch64."""

import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
from math import ceil
import os
from pathlib import Path
import platform
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from aidllvm import emit, version
from check import compile_source
from objectinfo import require
from verification.bench_native import link, output, run
from verification.frontend import checked_ir
from verification.retry_sizes import BASE, RETRY, WEAK, original, without_contracts
from verification.size import measure

TASKS = ('cq_empty', 'cq_ready', 'cq_mixed', 'attempts_first', 'attempts_mixed', 'offer_ready')
FUNCTIONS = ('try_offer', 'attempts', 'observe_cq')
DRIVER = Path(__file__).with_suffix('.c')
TARGET = 'aarch64'


def objects(work, rust):
    observer = (ROOT / 'examples/systems/observe.aid').read_text(encoding='ascii')
    helpers, body = observer.split('proc observe_cq', 1)
    pairs = [(WEAK, RETRY), (helpers + 'proc observe_cq' + without_contracts(body), observer)]
    historical = original([(TARGET, source) for source, _ in pairs])
    paths = {'old': [], 'new': []}
    inputs = []
    for i, ((source, contract), before) in enumerate(zip(pairs, historical, strict=True)):
        after = checked_ir(source, compile_source(source, TARGET), rust)
        strong = checked_ir(contract, compile_source(contract, TARGET), rust)
        require(after == strong, 'history changed the benchmark IR')
        inputs.append(
            dict(
                source=sha256(source.encode()).hexdigest(), annotated=sha256(contract.encode()).hexdigest()
            )
        )
        for label, ir in [('old', before), ('new', after)]:
            obj = work / f'{label}-{i}.o'
            obj.write_bytes(emit(ir, TARGET, 'obj', 2))
            paths[label].append(obj)
    functions = {label: measure(rows, FUNCTIONS) for label, rows in paths.items()}
    require(
        functions['old']['try_offer']['sha256'] == functions['new']['try_offer']['sha256'],
        'the byte-identical control changed',
    )
    return paths, functions, inputs


def prepare(work, paths, functions):
    binaries = {}
    # Cross the placement of the functions with the two call sites. Compare
    # the harness against itself on both generations of the code, too.
    for key, left, right, reverse in [
        ('old-old', 'old', 'old', False),
        ('forward', 'old', 'new', False),
        ('swapped', 'new', 'old', False),
        ('reverse', 'old', 'new', True),
        ('reverse-swapped', 'new', 'old', True),
        ('new-new', 'new', 'new', True),
    ]:
        out = work / key
        out.mkdir()
        sources = {'first': paths[left], 'second': paths[right]}
        records = {'first': functions[left], 'second': functions[right]}
        binary, locations = link(out, sources, records, reverse, driver=DRIVER)
        binaries[key] = (binary, locations, [left, right])
    return binaries


def benchmark(args):
    with tempfile.TemporaryDirectory(prefix='aid-retry-time-') as name:
        work = Path(name)
        paths, functions, inputs = objects(work, args.rust)
        binaries = prepare(work, paths, functions)
        os.sched_setaffinity(0, {args.cpu})
        report = dict(
            format='aid.retry.host',
            version=1,
            revision=output('git', 'rev-parse', 'HEAD'),
            dirty=bool(output('git', 'status', '--porcelain')),
            baseline=BASE,
            utc=datetime.now(timezone.utc).isoformat(),
            host=platform.machine(),
            llvm=version(),
            level=2,
            cc=output('cc', '--version').splitlines()[0],
            driver_sha256=sha256(DRIVER.read_bytes()).hexdigest(),
            inputs=inputs,
            functions=functions,
            cpu=sorted(os.sched_getaffinity(0)),
            frontends=['python', 'rust'] if args.rust else ['python'],
            warmup=8,
            blocks=args.blocks,
            iterations=args.iterations,
            measurements={},
        )
        for key, (binary, locations, order) in binaries.items():
            print(key, flush=True)
            ratio = (1, 0) if order == ['new', 'old'] else (0, 1)
            data = run(binary, args.blocks, args.iterations, TASKS, ('first', 'second'), (ratio,))
            for row in data.values():
                row['p95_ns_per_iteration'] = [
                    sorted(column)[ceil(len(column) * 0.95) - 1] / args.iterations
                    for column in zip(*row['blocks_ns'], strict=True)
                ]
            report['measurements'][key] = dict(
                order=order,
                ratio_indices=ratio,
                addresses=locations,
                exe_sha256=sha256(binary.read_bytes()).hexdigest(),
                samples=data,
            )
        for task in TASKS:
            checksums = {record['samples'][task]['checksum'] for record in report['measurements'].values()}
            require(len(checksums) == 1, f'{task}: mismatched outputs')
        report['end_utc'] = datetime.now(timezone.utc).isoformat()
        return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cpu', type=int, required=True)
    parser.add_argument('--blocks', type=int, default=64)
    parser.add_argument('--iterations', type=int, default=524288)
    parser.add_argument('--rust', action='store_true')
    parser.add_argument('-o', '--output', type=Path, required=True)
    args = parser.parse_args()
    if platform.machine() != TARGET or sys.platform != 'linux':
        parser.error('requires a native AArch64 Linux host')
    if not 4 <= args.blocks <= 512 or args.blocks % 2 or args.cpu not in os.sched_getaffinity(0):
        parser.error('choose an available CPU and an even block count from 4..512')
    if not 2048 <= args.iterations <= 2**28 or args.iterations % 2048:
        parser.error('iterations must be a multiple of 2048 up to 2^28')
    if args.output.exists() or args.output.is_symlink():
        parser.error('choose a new output file')
    report = benchmark(args)
    with args.output.open('x', encoding='utf-8') as file:
        json.dump(report, file, indent=2)
        file.write('\n')
