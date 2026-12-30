"""Prove the supplied Tide stripe without its per-element guard and run both bodies."""

import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import emit_bundle
from check import compile_with_proofs
from flow import Branch
from objectinfo import require
from proof_profile import Session
from verification.c11 import exercise
from verification.frontend import checked_ir
from verification.native import native_target
from verification.tide import contents

PROFILES = {'aarch64': 'neon', 'riscv64': None, 'x86_64': 'avx2', 'wasm32': 'simd128'}


def run(folder, text, precision, target, simd):
    guard = 'guard at < N else return 1;'
    require(text.count(guard) == 1, 'missing or ambiguous interior guard')
    versions = []
    for label, src in [('original', text), ('derived', text.replace(guard, ''))]:
        m, (proof,) = compile_with_proofs(src, target)
        require(proof.procedure == 'disturb', 'wrong stripe')
        graph = m.graphs['disturb']
        branches = sum(isinstance(block.end, Branch) for block in graph.blocks)
        raw = checked_ir(src, m, True, simd=simd)
        files = emit_bundle(raw, target, 3, simd=simd, no_builtins=True)
        suffix = 'float' if precision == 'f32' else 'double'
        (folder / 'numbers.h').write_text(
            interface(m, 'target-c') + f'\ntypedef {suffix} Real;\n', encoding='ascii'
        )
        obj = folder / 'checked.o'
        obj.write_bytes(files['obj'])
        exercise(
            folder,
            target,
            [obj],
            True,
            native_target(),
            driver=Path(__file__).with_suffix('.c'),
            fp=True,
            simd=simd,
        )
        print(
            'PASS band',
            precision,
            target,
            label,
            branches,
            'branches',
            proof.conditions,
            'claims',
            len(files['obj']),
            'bytes',
            sha256(files['obj']).hexdigest(),
            flush=True,
        )
        versions.append((branches, proof.conditions, files))
    (old, n, first), (new, k, second) = versions
    require(old == new + 1 and n == k and n > 0, 'lost a condition or retained an interior guard')
    print('COMPARE', precision, target, 'O3 object equal', first['obj'] == second['obj'], flush=True)


def measure(folder, text, precision):
    target = native_target()
    profile = PROFILES[target]
    guard = 'guard at < N else return 1;'
    require(text.count(guard) == 1, 'missing interior guard')
    second = (
        text[text.index('proc disturb(') :].replace('proc disturb(', 'proc covered(').replace(guard, '')
    )
    source = text + '\n' + second
    module, proofs = compile_with_proofs(source, target)
    require([p.conditions for p in proofs] == [12, 12], 'expected two equal sets of obligations')
    raw = checked_ir(source, module, True, simd=profile)
    files = emit_bundle(raw, target, 3, simd=profile, no_builtins=True)
    (folder / 'pair.o').write_bytes(files['obj'])
    suffix = 'float' if precision == 'f32' else 'double'
    (folder / 'numbers.h').write_text(
        interface(module, 'target-c') + f'\ntypedef {suffix} Real;\n', encoding='ascii'
    )
    driver = Path(__file__).with_name('tide_band_bench.c')
    subprocess.run(
        [
            'cc',
            '-I.',
            '-std=c11',
            '-O3',
            '-Wall',
            '-Wextra',
            '-Werror',
            '-ffp-contract=off',
            '-fno-fast-math',
            '-no-pie',
            driver,
            'pair.o',
            '-o',
            'pair',
        ],
        cwd=folder,
        check=True,
        timeout=60,
    )
    output = subprocess.check_output([folder / 'pair'], cwd=folder, text=True, timeout=90)
    rows = [[], []]
    for line in output.splitlines():
        number, which, ns = map(int, line.split())
        require(which in (0, 1) and number == len(rows[which]) and ns > 0, 'unexpected sample')
        rows[which].append(ns / 256 / 1000)
    for label, series in zip(('guard', 'derived'), rows, strict=True):
        require(len(series) == 40, 'missing measurements')
        print(precision, target, profile, label, 'us per call', *(f'{v:.4f}' for v in series), flush=True)
        print(
            'PASS',
            precision,
            label,
            f'median {median(series):.4f} us p95 {sorted(series)[37]:.4f} us',
            flush=True,
        )
    print('RATIO', precision, f'{median(rows[0]) / median(rows[1]):.4f}x', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--bench', action='store_true', help='time the paired native calls')
    parser.add_argument('--reverse', action='store_true', help='start the benchmark with f64')
    args = parser.parse_args()
    require(not args.reverse or args.bench, '--reverse requires --bench')
    src = {
        p.name: data.decode('utf-8') for p, data in contents(args.source.resolve()) if p.parts[0] == 'src'
    }
    original = src['tide.aid']
    start = original.index('proc disturb(')
    stop = original.index('\n}', start) + 2
    body = original[: original.index('fn energy(')] + original[start:stop]
    with TemporaryDirectory() as work, Session():
        for precision in ('f64', 'f32') if args.reverse else ('f32', 'f64'):
            text = src[precision + '.aid'] + '\n' + body
            if args.bench:
                measure(Path(work), text, precision)
                continue
            for target, simd in PROFILES.items():
                run(Path(work), text, precision, target, simd)


if __name__ == '__main__':
    main()
