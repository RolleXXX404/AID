#!/usr/bin/env python3
"""Measure sharing inside the LLVM backend and reuse across a series of edits."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
import tempfile
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import aidllvm
import bundle
from check import compile_source
from incremental import ObjectSession

TARGET = 'aarch64'
LEVEL = 2
WARM_UP = 4


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT, text=True).strip()


def split(ir, target, opt):
    """The three independent invocations used by the original build command."""
    return {kind: aidllvm.emit(ir, target, kind, opt) for kind in ('obj', 'ir', 'asm')}


def measure_pairs(label, rounds, prepare, left, right, check=lambda a, b: a == b):
    samples = []
    for i in range(-WARM_UP, rounds):
        arg = prepare(i)
        durations, results = [0, 0], [None, None]
        for j in ((0, 1) if i % 2 == 0 else (1, 0)):
            fn = (left, right)[j]
            start = perf_counter_ns()
            results[j] = fn(arg)
            durations[j] = perf_counter_ns() - start
        if not check(*results):
            raise ValueError(f'{label}: mismatch on iteration {i}')
        if i >= 0:
            samples.append(durations)
    return samples


def paired(label, rounds, prepare, left, right, check=lambda a, b: a == b):
    samples = measure_pairs(label, rounds, prepare, left, right, check)
    a, b = zip(*samples)
    ratio = median(x/y for x, y in samples)
    wins = sum(x > y for x, y in samples)
    # A descriptive threshold, never part of correctness or normal test pass/fail.
    clear = ratio >= 1.05 and wins * 4 >= 3 * rounds
    print(f'{label:24} {median(a)/1e6:9.3f} {median(b)/1e6:9.3f}  {ratio:6.3f}x  '
          f'{wins}/{rounds}  {"gain" if clear else "inconclusive"}', flush=True)
    return dict(pairs_ns=samples, median_ns=[median(a), median(b)], wins=wins,
                median_ratio=ratio, clear_gain=clear)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pairs', type=int, default=32)
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--output', type=Path, help='save paired samples in a new JSON file')
    options = parser.parse_args()
    if options.pairs < 8 or options.pairs % 2:
        parser.error('use an even number of pairs >= 8')
    if options.output and options.output.exists():
        parser.error('output already exists')
    if options.cpu is not None:
        os.sched_setaffinity(0, {options.cpu})
    # Preserve the seven-module workload as new examples are added.
    paths = [ROOT / 'examples' / f'{name}.aid' for name in
             ('completion', 'ipc', 'memory', 'notify', 'queue', 'ring', 'wire/msg_info')]
    names = [str(path.relative_to(ROOT / 'examples')) for path in paths]
    sources = [path.read_text(encoding='utf-8') for path in paths]
    report = dict(utc=datetime.now(timezone.utc).isoformat(), revision=git('rev-parse', 'HEAD'),
                  dirty=bool(git('status', '--porcelain')), host=platform.machine(),
                  llvm=aidllvm.version(), python=platform.python_version(), opt=LEVEL, target=TARGET,
                  affinity=sorted(os.sched_getaffinity(0)), warmup=WARM_UP, pairs=options.pairs,
                  sources={n: sha256(s.encode()).hexdigest() for n, s in zip(names, sources, strict=True)})
    results = report['results'] = {}
    print(f'{report["host"]} -> {TARGET} O{LEVEL}, LLVM {report["llvm"]}, {len(names)} modules')
    print('Median wall milliseconds     base   changed   paired ratio   wins')
    irs = [compile_source(source, TARGET).ir for source in sources]

    def products(fn):
        return [fn(ir, TARGET, LEVEL) for ir in irs]

    results['backend'] = paired('three outputs, all IR', options.pairs, lambda i: None,
                                lambda _: products(split), lambda _: products(aidllvm.emit_bundle))

    # Include source checks, audit, nm, writing and renaming. Compare all files
    # after timing. Both arms use the same code and compiler identity in report.json.
    queue = sources[names.index('queue.aid')]
    with tempfile.TemporaryDirectory(prefix='aid-full-') as tmp:
        def full(i, shared):
            emitter = bundle.emit_bundle
            try:
                bundle.emit_bundle = aidllvm.emit_bundle if shared else split
                path = Path(tmp) / f'{i}-{shared}'
                bundle.build(compile_source(queue, TARGET), queue.encode(), path, LEVEL, True)
                return path
            finally:
                bundle.emit_bundle = emitter

        def files(path):
            return {p.name: p.read_bytes() for p in path.iterdir()}

        results['bundle'] = paired('queue build --closed', options.pairs, lambda i: i,
                                   lambda i: full(i, False), lambda i: full(i, True),
                                   lambda a, b: files(a) == files(b))

    for changing in (False, True):
        base, cached = ObjectSession(max_entries=0), ObjectSession()
        for src in sources:
            cached.compile(src, TARGET, LEVEL)
        def edit(i):
            batch = sources.copy()
            if changing:
                j = names.index('memory.aid')
                batch[j] = batch[j].replace('return 0;', f'return {1000+i};', 1)
            return batch

        def objects(session, batch, hits):
            output = [session.compile(text, TARGET, LEVEL) for text in batch]
            if sum(item.reused for item in output) != hits:
                raise ValueError('unexpected cache hits')
            return [(item.data, item.symbols) for item in output]

        label = 'one edit' if changing else 'unchanged'
        results[label] = paired(label, options.pairs, edit,
                                lambda batch: objects(base, batch, 0),
                                lambda batch: objects(cached, batch, len(batch) - int(changing)))
    if options.output:
        with options.output.open('x', encoding='utf-8') as file:
            json.dump(report, file, indent=2)
            file.write('\n')


if __name__ == '__main__':
    main()
