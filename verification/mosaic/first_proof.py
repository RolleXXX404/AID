"""Cold CLI comparisons. Each invocation checks all three pixel procedures."""

from __future__ import annotations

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

from objectinfo import require
import solver_bridge
from verification.frontend import ROOT, RUST
from verification.mosaic import case, MANIFEST


def cold(tool, path, width):
    command = [sys.executable, '-B', ROOT / 'aidc.py'] if tool == 'python' else [RUST]
    cmd = [*command, 'prove', path, '--proc', 'mos_pack', '--format', 'smt2', '--group-claims', str(width)]
    start = perf_counter_ns()
    task = subprocess.run(cmd, capture_output=True, timeout=360, cwd=ROOT)
    elapsed = perf_counter_ns() - start
    require(
        task.returncode == 0 and not task.stderr,
        f'{tool} group {width}, no conclusive proof: {task.stderr[:200]!r}',
    )
    header, separator, _ = task.stdout.partition(b'(push 1)\n')
    require(
        separator and b'(set-logic QF_BV)' in header and b'(set-option :timeout 5000)' in header,
        'unexpected proof header',
    )
    # Rebuild the entire expected suffix independently of either scheduler.
    blocks = []
    for i in range(0, 136, width):
        items = [f'claim{n}' for n in range(i, min(136, i + width))]
        term = items[0] if len(items) == 1 else '(and ' + ' '.join(items) + ')'
        blocks.append(f'(push 1)\n(assert (not {term}))\n{solver_bridge.BOUNDED_CONTEXT}\n(pop 1)\n')
    require(task.stdout == header + ''.join(blocks).encode('ascii'), 'wrong schedule or incomplete proof')
    return elapsed, dict(
        definitions_sha256=sha256(header).hexdigest(),
        proof_sha256=sha256(task.stdout).hexdigest(),
        bytes=len(task.stdout),
        pack_queries=len(blocks),
        module_queries=sum(ceil(n / width) for n in (64, 136, 65)),
    )


def measure(path, rounds):
    times = {}
    signatures = {}
    for i in range(rounds):
        for tool in ('python', 'rust') if i % 4 in (0, 3) else ('rust', 'python'):
            for size in (1, 8) if i % 2 == 0 else (8, 1):
                duration, meta = cold(tool, path, size)
                key = tool, size
                require(
                    signatures.setdefault(key, meta) == meta, 'changed SMT from an identical invocation'
                )
                times.setdefault(key, []).append(duration)
                print(f'pair {i + 1}/{rounds} {tool} group={size} {duration / 1e6:.1f} ms', flush=True)
    data = {}
    for tool in ('python', 'rust'):
        info = data[tool] = {}
        require(
            signatures[tool, 1]['definitions_sha256'] == signatures[tool, 8]['definitions_sha256'],
            'grouping changed obligation definitions',
        )
        for size in (1, 8):
            sample = times[tool, size]
            info[str(size)] = dict(
                **signatures[tool, size],
                times_ns=sample,
                median_ms=median(sample) / 1e6,
                p95_ms=sorted(sample)[ceil(0.95 * rounds) - 1] / 1e6,
            )
        ratio = [a / b for a, b in zip(times[tool, 1], times[tool, 8], strict=True)]
        info['median_paired_speedup'] = median(ratio)
        info['faster_pairs'] = sum(r > 1 for r in ratio)
        print(f'{tool}: median paired speedup {median(ratio):.3f}, faster {info["faster_pairs"]}/{rounds}')
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('project', type=Path)
    parser.add_argument('--json', required=True, type=Path)
    parser.add_argument('--rounds', type=int, default=8)
    args = parser.parse_args()
    require(2 <= args.rounds <= 100 and not args.rounds % 2, 'use 2..100 complete pairs')
    require(not args.json.exists() and not args.json.is_symlink(), 'choose a new report')
    src = case(args.project)('aid/pixels.aid')
    with TemporaryDirectory() as work:
        path = Path(work) / 'pixels.aid'
        path.write_text(src, encoding='utf-8')
        data = measure(path, args.rounds)
    report = dict(
        manifest=MANIFEST,
        source_sha256=sha256(src.encode()).hexdigest(),
        affinity=sorted(os.sched_getaffinity(0)),
        target='aarch64',
        z3=solver_bridge.version(),
        results=data,
    )
    with args.json.open('x') as out:
        json.dump(report, out, indent=2, sort_keys=True)
        out.write('\n')


if __name__ == '__main__':
    main()
