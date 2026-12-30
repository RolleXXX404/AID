"""Replay each complete, independently produced proof of the tomography solver."""

import argparse
from hashlib import sha256
from io import BytesIO
from math import ceil
from pathlib import Path
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from check import compile_with_proofs
from objectinfo import require
from postcheck import group_claims
from verification.frontend import ROOT, OUT
from verification.solver_machine import source


def driver(folder):
    subprocess.run(
        ['cargo', 'build', '--release', '--offline', '--locked', '--lib', '--target-dir', OUT],
        check=True,
        timeout=300,
        cwd=ROOT,
    )
    binary = folder / 'queries'
    subprocess.run(
        [
            'rustc',
            '--edition=2024',
            '-Funsafe-code',
            '-Dwarnings',
            '--extern',
            f'aidc={OUT}/release/libaidc.rlib',
            Path(__file__).with_suffix('.rs'),
            '-o',
            binary,
        ],
        cwd=ROOT,
        check=True,
        timeout=120,
    )
    return binary


def transcripts(binary, src):
    stream = BytesIO(subprocess.check_output([binary], input=src.encode('ascii'), timeout=180))
    result = {}
    while header := stream.readline():
        name, size = header.decode('ascii').strip().split()
        raw = stream.read(int(size))
        require(len(raw) == int(size) and name not in result, 'duplicate or truncated Rust proof')
        result[name] = raw
    return result


def measure(binary, width, samples, export=None):
    src = source(width)
    print(f'f{width}', sha256(src.encode()).hexdigest(), flush=True)
    with group_claims(8):
        _, proofs = compile_with_proofs(src, loops='keep')
    rust = transcripts(binary, src)
    require([p.procedure for p in proofs] == list(rust) and len(rust) == 14, 'different procedures')
    require(sum(p.conditions for p in proofs) == 151, 'incomplete numerical contracts')
    require(sum(p.query.count('(check-sat') for p in proofs) == 111, 'different query schedule')
    plans = {'Python': [], 'Rust': []}
    times = {key: [] for key in plans}
    for p in proofs:
        expected = p.query.count('(check-sat')
        for label, data in [('Python', p.query.encode()), ('Rust', rust[p.procedure])]:
            require(data.count(b'(check-sat') == expected, 'unexpected check plan')
            replies = [b'unsat'] * expected
            if p.entry_requirements:
                replies[0] = b'sat'
            plans[label].append((p.procedure, data, replies))
            if export is not None:
                path = export / f'f{width}-{label}-{p.procedure}.smt2'
                with path.open('xb') as stream:
                    stream.write(data)
            print(
                f'f{width}',
                label,
                p.procedure,
                p.conditions,
                'claims',
                expected,
                'queries',
                len(data),
                'bytes',
                sha256(data).hexdigest(),
                flush=True,
            )
    for i in range(samples):
        for label in ['Python', 'Rust'] if i % 2 == 0 else ['Rust', 'Python']:
            t = perf_counter_ns()
            for name, data, expected in plans[label]:
                result = subprocess.run(
                    ['z3', '-smt2', '-in'], input=data, capture_output=True, timeout=150
                )
                location = f'f{width} {label} sample {i+1}, {name}'
                require(
                    result.returncode == 0 and not result.stderr,
                    f'{location} Z3 exit {result.returncode} stderr={result.stderr[:160]!r}',
                )
                answers = result.stdout.split()
                for q, (got, want) in enumerate(zip(answers, expected), start=1):
                    require(got == want, f'{location} query {q} expected {want!r}, got {got!r}')
                require(len(answers) == len(expected), f'{location} wrong reply count')
            elapsed = (perf_counter_ns() - t) / 1e6
            print(f'f{width}', label, i + 1, f'{elapsed:.3f} ms', flush=True)
            times[label].append(elapsed)
    for label, series in times.items():
        size = sum(len(data) for _, data, _ in plans[label])
        count = sum(len(expected) for _, _, expected in plans[label])
        clauses = sum(p.conditions for p in proofs)
        print(
            f'PASS f{width}',
            label,
            clauses,
            'claims',
            count,
            'queries',
            size,
            'bytes',
            f'median {median(series):.3f} ms p95 {sorted(series)[ceil(0.95 * samples) - 1]:.3f} ms',
            flush=True,
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--samples', type=int, default=20)
    parser.add_argument('--export', type=Path, help='save complete SMT-LIB scripts in a new directory')
    args = parser.parse_args()
    require(args.samples > 0, 'expected a positive sample count')
    if args.export:
        args.export.mkdir()
    with TemporaryDirectory() as work:
        binary = driver(Path(work))
        for width in (32, 64):
            measure(binary, width, args.samples, args.export)


if __name__ == '__main__':
    main()
