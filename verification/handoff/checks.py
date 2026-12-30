"""Replay both CLI modes and compare all common evidence. Optional fresh-process timings."""

import argparse
from hashlib import sha256
import json
from math import ceil
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from aidllvm import TARGETS
from objectinfo import require
from verification.frontend import ROOT

BASE = [
    sys.executable,
    '-B',
    'aidc.py',
    'handoff',
    'verification/lab/Handoff.aid',
    '--plan',
    'verification/lab/Handoff.json',
    '--rust',
]
BIND = ['--adapter-c', 'verification/lab/Handoff.c', '--exit-code', 'done=0', '--exit-code', 'reject=1']


def run(target, bound, path, replay=False):
    cmd = [*BASE, '--target', target, *(BIND if bound else []), '--replay' if replay else '--json', path]
    start = perf_counter_ns()
    proc = subprocess.run(cmd, cwd=ROOT, timeout=60, capture_output=True)
    elapsed = perf_counter_ns() - start
    require(proc.returncode == 0, proc.stderr[:512].decode('utf-8', 'replace'))
    if replay:
        require(b'PASS exact replay' in proc.stdout, 'missing replay verdict')
    return elapsed / 1e6


def verify(folder, target):
    paths = [folder / f'{target}-{i}.json' for i in range(2)]
    for i, path in enumerate(paths):
        run(target, i, path)
        run(target, i, path, replay=True)
    before, after = [json.loads(p.read_bytes()) for p in paths]
    require(before.pop('version') == 1 and after.pop('version') == 2, 'wrong report format')
    ir = after.pop('adapter_ir').encode('ascii')
    data = after.pop('adapter')
    require(sha256(ir).hexdigest() == data['ir_sha256'], 'different adapter bytes')
    require(before == after and before['status'] == 'proved', 'plan evidence changed')
    parts = [before, *before['proofs'].values()]
    queries, size = [
        sum(r['frontends']['python'][name] for r in parts) for name in ('queries', 'proof_bytes')
    ]
    print(
        f'PASS {target} exact v1/v2 replay, identical plan evidence, Python SMT {queries} queries {size} bytes'
    )
    print(f'  adapter {len(ir)} bytes, SHA-256 {data["ir_sha256"]}', flush=True)
    return [p.read_bytes() for p in paths]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        '--pairs', type=int, default=0, help='even number of timed AArch64 pairs, up to 100'
    )
    args = parser.parse_args()
    require(0 <= args.pairs <= 100 and not args.pairs % 2, 'expected a balanced number of pairs')
    with TemporaryDirectory() as work:
        folder = Path(work)
        expected = {target: verify(folder, target) for target in TARGETS}
        if not args.pairs:
            return
        print('CPU affinity', sorted(os.sched_getaffinity(0)))
        sample = folder / 'sample.json'
        times = [[], []]
        for pair in range(args.pairs):
            order = (1, 0) if pair % 2 else (0, 1)
            for i in order:
                times[i].append(run('aarch64', i, sample))
                require(sample.read_bytes() == expected['aarch64'][i], 'repeated result differs')
                sample.unlink()
            print(
                f'pair {pair + 1} first={order[0]} plan={times[0][-1]:.6f} ms bound={times[1][-1]:.6f} ms'
            )
        for label, series in zip(['plan', 'bound'], times, strict=True):
            p95 = sorted(series)[ceil(0.95 * len(series)) - 1]
            print(f'{label} median {median(series):.6f} ms p95 {p95:.6f} ms')


if __name__ == '__main__':
    main()
