"""Separate changes between revisions from variability between Python workers."""

import argparse
from contextlib import ExitStack, contextmanager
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

from objectinfo import require
import solver_bridge
from verification import bench_verifier
from verification.bench_cli import extract
from verification.frontend import ROOT
from verification.vector.baseline import BEFORE_ADVICE

REVISIONS = BEFORE_ADVICE, '0f4202adb5df644676f111b4710c15e528069cc5'
LEXER_REVISIONS = REVISIONS[1], '1d0e81871d669ee166539db5dd80e34c9bf9e63d'
ORDERS = ((0, 1, 2, 3), (1, 3, 0, 2), (3, 2, 1, 0), (2, 0, 3, 1))
ROUNDS = 24
WARMUPS = 4


def faults(pid):
    # Linux proc_pid_stat, fields 10 and 12 of this benchmark's own worker.
    fields = Path(f'/proc/{pid}/stat').read_bytes().rsplit(b') ', 1)[1].split()
    return int(fields[7]), int(fields[9])


@contextmanager
def process(folder):
    # Reuse the same timing loop and compiler imports as bench_verifier.py.
    with subprocess.Popen(
        [sys.executable, '-I', '-B', bench_verifier.__file__, '--worker'],
        cwd=folder,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
    ) as worker:

        def request(string):
            print(string, file=worker.stdin, flush=True)
            return json.loads(worker.stdout.readline())

        def sample():
            before = faults(worker.pid)
            ns = request('time')
            after = faults(worker.pid)
            require(type(ns) is int and ns > 0, 'nonpositive timing')
            return [ns, after[0] - before[0], after[1] - before[1]]

        try:
            yield request, sample
        finally:
            worker.stdin.close()
            require(worker.wait(timeout=20) == 0, 'measurement worker failed')


def summarize(rows):
    times, minor, major = zip(*rows, strict=True)
    return dict(
        median_ns=median(times),
        p95_ns=sorted(times)[ceil(0.95 * len(times)) - 1],
        median_minor=median(minor),
        major=sum(major),
    )


def measure(folders, owners, large):
    group = {}
    with ExitStack() as stack:
        jobs = [stack.enter_context(process(folders[owner])) for owner in owners]
        for name, stage, sources in bench_verifier.workloads():
            if stage != 'check' or (name == 'clauses2048' and not large):
                continue
            context = json.dumps([stage, sources])
            metadata = [request(context)[0] for request, _ in jobs]
            require(all(info == metadata[0] for info in metadata), 'IR or SMT drift')
            samples = [[] for _ in jobs]
            for i in range(-WARMUPS, ROUNDS):
                for pos in ORDERS[i % len(ORDERS)]:
                    result = jobs[pos][1]()
                    if i >= 0:
                        samples[pos].append(result)
            metrics = [summarize(rows) for rows in samples]
            grouped = [
                summarize([row for j in range(4) if owners[j] == k for row in samples[j]]) for k in (0, 1)
            ]
            group[name] = dict(
                raw=samples,
                workers=metrics,
                pooled=grouped,
                input_sha256=sha256(context.encode()).hexdigest(),
                ir_and_smt_sha256=sha256(json.dumps(metadata[0], sort_keys=True).encode()).hexdigest(),
            )
            print(
                name,
                owners,
                'ms',
                [round(m['median_ns'] / 1e6, 3) for m in metrics],
                'minor',
                [m['median_minor'] for m in metrics],
                flush=True,
            )
    return group


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', type=Path, required=True)
    parser.add_argument('--large', action='store_true', help='also run 2048 clauses')
    versions = parser.add_mutually_exclusive_group()
    versions.add_argument('--head', action='store_true', help='compare the baseline to the current commit')
    versions.add_argument(
        '--lexer',
        action='store_true',
        help='compare the fixed revisions before and after the scanner change',
    )
    args = parser.parse_args()
    sys.path.insert(0, str(ROOT / 'tests'))
    revisions = LEXER_REVISIONS if args.lexer else REVISIONS
    if args.head:
        latest = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
        revisions = BEFORE_ADVICE, latest
    require(not args.json.exists() and not args.json.is_symlink(), 'choose a new report')
    cpu = sorted(os.sched_getaffinity(0))
    require(len(cpu) == 1, 'use taskset to choose a single CPU')
    results = []
    with tempfile.TemporaryDirectory() as work:
        folders = [extract(Path(work), rev) for rev in revisions]
        for owners in ((0, 1, 1, 0), (1, 0, 0, 1)):
            data = measure(folders, owners, args.large)
            results.append(dict(owners=owners, cases=data))
    require(results[0]['cases'].keys() == results[1]['cases'].keys(), 'different workload selection')
    for key, first in results[0]['cases'].items():
        other = results[1]['cases'][key]
        for field in ('input_sha256', 'ir_and_smt_sha256'):
            require(first[field] == other[field], f'changed {key} {field}')
    info = dict(
        revisions=revisions,
        cpu=cpu,
        python=platform.python_version(),
        z3=solver_bridge.version(),
        libc=platform.libc_ver(),
        rounds=ROUNDS,
        warmups=WARMUPS,
        orders=ORDERS,
        sample_fields=['elapsed_ns', 'minor_faults', 'major_faults'],
        series=results,
    )
    with args.json.open('x') as out:
        json.dump(info, out, sort_keys=True, indent=2)
        out.write('\n')
    print('PASS two launch orders, four workers each, identical inputs, queries and IR')


if __name__ == '__main__':
    main()
