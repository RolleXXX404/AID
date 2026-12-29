#!/usr/bin/env python3
"""Pair a local language revision with the pre-hardening compiler on identical inputs."""

from __future__ import annotations

import argparse
from contextlib import contextmanager
from datetime import datetime, timezone
from functools import partial
import gc
from hashlib import sha256
import json
from math import ceil
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
import tempfile
from time import perf_counter_ns
import tracemalloc

ROOT = Path(__file__).resolve().parents[1]
BASE = 'e739e8db4c6c1b3dd412eb88c4b7a0d0fd92c43f'
WARMUP = 2


def workloads():
    from test_liveness import diamonds, retry

    def sources(*names):
        return [(ROOT / 'examples' / f'{name}.aid').read_text(encoding='utf-8') for name in names]

    yield (
        'seven',
        'check',
        sources('completion', 'ipc', 'memory', 'notify', 'queue', 'ring', 'wire/msg_info'),
    )
    yield (
        'contracts',
        'check',
        sources(*(f'contracts/{n}' for n in ('bounds', 'cq', 'fanout', 'relay', 'sq'))),
    )
    yield 'calls', 'check', sources('systems/calls')
    # Keep identical inputs even on baselines predating all.
    yield 'retry', 'check', [(ROOT/'verification/lab/RetryEnumerated.aid').read_text(encoding='ascii')]
    yield (
        'helper256',
        'check',
        [
            'fn limit_word(x:u32)->u32 ensures [result<16]=x & 15;'
            'proc f(x:u32)->u32 uses[]{let mut y:u32=0;for i in 0..256 {y+=limit_word(x);}return y;}'
        ],
    )
    yield (
        'clauses2048',
        'check',
        ['proc f(x:u32)->u32 uses[] ensures [' + ','.join(['result==x'] * 2048) + '] {return x;}'],
    )
    for n in (16, 64, 256):
        yield f'retry{n}', 'cfg', [retry(n)]
        yield f'diamonds{n}', 'cfg', [diamonds(n)]


def worker():
    # The worker always imports the compiler from the chosen local snapshot.
    sys.path[:0] = [str(Path.cwd()), str(ROOT / 'tests')]
    from check import compile_with_proofs
    from flowcheck import verify_graph
    from test_liveness import peak_entries

    def check_all(inputs):
        for text in inputs:
            compile_with_proofs(text)

    measure = None
    for line in sys.stdin:
        if line.strip() == 'time':
            if measure is None:
                raise ValueError('missing benchmark inputs')
            start = perf_counter_ns()
            measure()
            print(perf_counter_ns() - start, flush=True)
            continue
        stage, texts = json.loads(line)
        rows = [compile_with_proofs(text) for text in texts]
        info = {
            'ir': [m.ir for m, _ in rows],
            'proofs': [
                (i, m.source_name(p.procedure), p.query)
                for i, (m, proofs) in enumerate(rows)
                for p in proofs
            ],
        }
        memory = {}
        if stage == 'cfg':
            ((module, _),) = rows
            proc, graph = module.procs['f'], module.graphs['f']

            measure = partial(verify_graph, proc, graph, module.target)

            memory['max_pending_intervals'] = peak_entries(module)
            gc.collect()
            tracemalloc.start()
            measure()
            memory['peak_python_bytes'] = tracemalloc.get_traced_memory()[1]
            tracemalloc.stop()
        else:
            measure = partial(check_all, texts)

        gc.collect()
        print(json.dumps([info, memory]), flush=True)


@contextmanager
def session(folder):
    with subprocess.Popen(
        [sys.executable, '-I', '-B', Path(__file__).resolve(), '--worker'],
        cwd=folder,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
    ) as proc:

        def request(line):
            print(line, file=proc.stdin, flush=True)
            return json.loads(proc.stdout.readline())

        try:
            yield request
        finally:
            proc.stdin.close()
            if proc.wait(timeout=20):
                raise RuntimeError('timing worker failed')


def paired(count, measure):
    samples = []
    for i in range(-WARMUP, count):
        pair = [None, None]
        for j in (0, 1) if i % 2 == 0 else (1, 0):
            pair[j] = measure(j)
        if i >= 0:
            samples.append(pair)
    times = list(zip(*samples, strict=True))
    return dict(
        pairs_ns=samples,
        median_ns=[median(col) for col in times],
        p95_ns=[sorted(col)[ceil(0.95 * count) - 1] for col in times],
        median_ratio=median(a / b for a, b in samples),
        faster_pairs=sum(a > b for a, b in samples),
    )


def rust_run(folder, args, data):
    return subprocess.run(
        [folder / 'target/release' / args[0], *args[1:]],
        cwd=folder,
        input=data,
        capture_output=True,
        check=True,
        timeout=90,
    ).stdout


def formulae(texts):
    return dict(
        bytes=sum(map(len, texts)),
        requests=sum(t.count(b'(check-sat') for t in texts),
        sha256=[sha256(t).hexdigest() for t in texts],
    )


def compare(folders, sessions, count, stage, sources, rust):
    before, after = [worker(json.dumps([stage, sources])) for worker in sessions]
    info = before[0]
    if info != after[0]:
        raise ValueError('raw IR or Python query changed')
    programs = [s.encode() for s in sources]
    ir = [s.encode() for s in info['ir']]
    result = dict(
        sources=[sha256(s).hexdigest() for s in programs],
        ir_sha256=[sha256(s).hexdigest() for s in ir],
        python_stage=stage,
        python_smt=formulae([q.encode() for _, _, q in info['proofs']]),
        python=paired(count, lambda i: sessions[i]('time')),
    )
    if stage == 'cfg':
        result['memory'] = [before[1], after[1]]
    elif rust:
        queries = [
            [
                rust_run(folder, ['aidc-rs', 'prove', '-', '--proc', name, '--format', 'smt2'], programs[i])
                for i, name, _ in info['proofs']
            ]
            for folder in folders
        ]
        if queries[0] != queries[1]:
            raise ValueError('Rust query changed')
        result['rust_smt'] = formulae(queries[0])
        payload = b''.join(f'aarch64 {len(s)}\n'.encode() + s for s in programs)
        expected = b''.join(f'OK {len(s)}\n'.encode() + s for s in ir)

        def run(i):
            start = perf_counter_ns()
            actual = rust_run(folders[i], ['examples/check_corpus'], payload)
            elapsed = perf_counter_ns() - start
            if actual != expected:
                raise ValueError('Rust and Python IR differ')
            return elapsed

        result['rust_process_with_ir'] = paired(count, run)
    return result


def main():
    sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]
    from verification.bench_build import git
    from verification.bench_cli import extract
    from verification.vector.baseline import BEFORE_ADVICE
    import solver_bridge

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pairs', type=int, default=24)
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--rust', action='store_true')
    parser.add_argument('--advice', action='store_true', help='compare with e69ea0f before the developer feedback changes')
    parser.add_argument('--output', type=Path, required=True)
    opt = parser.parse_args()
    if opt.pairs < 20 or opt.pairs % 2:
        parser.error('expected an even number of pairs >= 20 for p95')
    if opt.output.exists():
        parser.error('choose a new output file')
    revision = git('rev-parse', 'HEAD')
    report = dict(
        utc=datetime.now(timezone.utc).isoformat(),
        revisions=[BEFORE_ADVICE if opt.advice else BASE, revision],
        machine=platform.machine(),
        python=platform.python_version(),
        libz3=solver_bridge.version(),
        warmup=WARMUP,
        pairs=opt.pairs,
        results={},
    )
    with tempfile.TemporaryDirectory(prefix='aid-compiler-pairs-') as tmp:
        folders = [extract(Path(tmp), commit) for commit in report['revisions']]
        if opt.rust:
            report['rustc'] = subprocess.check_output(['rustc', '--version'], text=True).strip()
            for folder in folders:
                subprocess.run(
                    [
                        'cargo',
                        'build',
                        '--offline',
                        '--locked',
                        '--release',
                        '--bin',
                        'aidc-rs',
                        '--example',
                        'check_corpus',
                    ],
                    cwd=folder,
                    check=True,
                    timeout=300,
                )
        if opt.cpu is not None:
            os.sched_setaffinity(0, {opt.cpu})
        report['affinity'] = sorted(os.sched_getaffinity(0))
        with session(folders[0]) as left, session(folders[1]) as right:
            for name, stage, texts in workloads():
                row = compare(folders, (left, right), opt.pairs, stage, texts, opt.rust)
                report['results'][name] = row
                print(
                    name,
                    stage,
                    'Python median ms',
                    *(round(v / 1e6, 3) for v in row['python']['median_ns']),
                    flush=True,
                )
    with opt.output.open('x', encoding='utf-8') as out:
        json.dump(report, out, sort_keys=True, indent=2)
        out.write('\n')


if __name__ == '__main__':
    if sys.argv[1:] == ['--worker']:
        worker()
    else:
        main()
