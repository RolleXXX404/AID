#!/usr/bin/env python3
"""Measure the cost of checking and reporting the same contracts in warm Python.

The reference path repeats the original reporting pass. Both paths check each
graph again before lowering. Every timed comparison checks resulting data.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
from statistics import median
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from check import compile_source, compile_with_proofs
from lower import emit_with_proofs
from postcheck import Obligations
import solver_bridge
from verification.bench_build import WARM_UP, git, measure_pairs, paired


def repeated(module):
    return tuple(
        Obligations(p, module.graphs[name]).check() for name, p in module.procs.items() if p.ensures
    )


def reports(texts, *, extra, lower):
    results = []
    for src in texts:
        if lower:
            m = compile_source(src)
            if extra:
                ir, proofs = m.ir, repeated(m)
            else:
                ir, proofs = emit_with_proofs(m.procs, m.graphs, m.target)
        else:
            ir = None
            if extra:
                proofs = repeated(compile_source(src))
            else:
                _, proofs = compile_with_proofs(src)
        results.append((ir, [(p.summary(), p.query) for p in proofs]))
    return results


def without_contract(source):
    start = source.index('    ensures [')
    end = source.index('] {', start)
    return source[:start] + source[end + 1 :]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pairs', type=int, default=24)
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--output', type=Path)
    opt = parser.parse_args()
    if opt.pairs < 8 or opt.pairs % 2:
        parser.error('expected an even number of pairs >= 8')
    if opt.output and opt.output.exists():
        parser.error('output already exists')
    if opt.cpu is not None:
        os.sched_setaffinity(0, {opt.cpu})
    folder = ROOT / 'examples/contracts'
    sources = {
        n: (folder / f'{n}.aid').read_text(encoding='ascii')
        for n in ('bounds', 'cq', 'fanout', 'relay', 'sq')
    }
    texts = list(sources.values())
    plain = [without_contract(text) for text in texts]
    for before, after in zip(plain, texts, strict=True):
        if compile_source(before).ir != compile_source(after).ir:
            raise ValueError('postconditions unexpectedly changed IR')
    clauses = sum(p.conditions for src in texts for p in compile_with_proofs(src)[1])
    report = dict(
        utc=datetime.now(timezone.utc).isoformat(),
        revision=git('rev-parse', 'HEAD'),
        dirty=bool(git('status', '--porcelain')),
        host=platform.machine(),
        python=platform.python_version(),
        libz3=solver_bridge.version(),
        affinity=sorted(os.sched_getaffinity(0)),
        warmup=WARM_UP,
        pairs=opt.pairs,
        target='aarch64',
        clauses=clauses,
        sources={n: sha256(src.encode()).hexdigest() for n, src in sources.items()},
    )
    results = report['results'] = {}
    print(f'{len(texts)} modules, {clauses} clauses. Warm Python, median milliseconds per batch')
    print('Stage                     paired A   paired B  ratio A/B')
    for lower, label in ((False, 'proof report'), (True, 'raw IR and proof report')):
        results[label] = paired(
            label,
            opt.pairs,
            lambda _: texts,
            lambda batch: reports(batch, extra=True, lower=lower),
            lambda batch: reports(batch, extra=False, lower=lower),
        )

    def check(batch):
        return [tuple(compile_source(text).procs) for text in batch]

    samples = measure_pairs(
        'plain vs with ensures', opt.pairs, lambda _: None, lambda _: check(plain), lambda _: check(texts)
    )
    a, b = (median(values) for values in zip(*samples, strict=True))
    added = median(y - x for x, y in samples)
    results['contract cost'] = dict(
        pairs_ns=samples,
        median_ns=[a, b],
        median_added_ns=added,
        ratio_with_to_plain=median(y / x for x, y in samples),
    )
    print(f'plain vs with ensures     {a / 1e6:9.3f} {b / 1e6:9.3f}  extra {added / 1e6:.3f} ms')
    if opt.output:
        with opt.output.open('x', encoding='utf-8') as file:
            json.dump(report, file, indent=2)
            file.write('\n')


if __name__ == '__main__':
    main()
