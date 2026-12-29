"""Inspect the pinned dispatch program alone and time the cost of emitting its object."""

import argparse
import json
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from aidllvm import SIMD_DEFAULTS, emit, version
from objectinfo import require
from verification.frontend import ROOT
from verification.native import native_target
from verification.proof_cases import reader
from verification.vector.dispatch import MANIFEST, compile_aid, read_case, sha, stats
from verification.vector.bounds import check as verify_bounds
from verification.vector.equivalence import algebra, audit
from verification.vector.linked import check_link


def inspect(case, work, source, level):
    reference = json.loads(reader(case, MANIFEST)(f'results/O{level}/environment.json'))
    results = {}
    for target, profiles in (('aarch64', ['neon']), ('x86_64', ['sse2', 'avx2']), ('riscv64', ['rvv'])):
        outputs = {}
        for profile in (None, *profiles):
            files, info = compile_aid(source, target, level, profile)
            if profile:
                require(
                    info['functions']['aid_deliver']['sha256']
                    == outputs['base']['functions']['aid_deliver']['sha256'],
                    'protected delivery instructions changed',
                )
                query_size, elapsed = audit(files['target.ll'].decode(), ['aid_pick'])['aid_pick']
                info['pick_unsat'] = dict(smt_bytes=query_size, ns=elapsed)
                if target == 'x86_64':
                    obj = work / 'dispatch.o'
                    binary = work / 'linked'
                    obj.write_bytes(files['module.o'])
                    subprocess.run(
                        ['ld.lld', '-m', 'elf_x86_64', '-e', 'aid_pick', '--no-relax', obj, '-o', binary],
                        check=True,
                        timeout=60,
                    )
                    info['checked_relocations'] = check_link(binary, [obj], target)['aid_pick']['fixups']
            if target == 'x86_64' and profile is None:
                require(
                    info['sha256'] == reference['objects']['x86_64/aid']['file_sha256'],
                    'x86_64 default build differs from the supplied baseline',
                )
                info['matches_supplied_x86_64_object'] = True
            outputs[profile or 'base'] = info
            print(
                f'O{level} {target:8} {profile or "base":5} '
                f'pick {info["functions"]["aid_pick"]["bytes"]} B, '
                f'deliver {info["functions"]["aid_deliver"]["bytes"]} B, '
                f'constants {info["rodata"]} B',
                flush=True,
            )
        results[target] = outputs
    return results


def paired(run, expected, pairs):
    times = []
    for i in range(-2, pairs):
        row = [0, 0]
        for j in (i & 1, 1 - (i & 1)):
            begin = perf_counter_ns()
            result = run(j)
            row[j] = perf_counter_ns() - begin
            require(sha(result) == expected[j], 'object changed during timing')
        if i >= 0:
            times.append(row)
    return dict(
        blocks_ns=times,
        base_ms=stats([a / 1e6 for a, b in times]),
        simd_ms=stats([b / 1e6 for a, b in times]),
        simd_over_base=median(b / a for a, b in times),
        simd_faster=sum(b < a for a, b in times),
    )


def time_emission(work, source, target, pairs):
    profiles = [None, SIMD_DEFAULTS[target]]
    builds = [compile_aid(source, target, 2, p) for p in profiles]
    raw = [files['raw.ll'].decode() for files, _ in builds]
    expected = [info['sha256'] for _, info in builds]
    (work / 'dispatch.aid').write_bytes(source)

    def cli(index):
        extra = ['--simd'] if index else []
        out = work / 'cli.o'
        if out.exists():
            out.unlink()
        subprocess.run(
            [
                sys.executable,
                '-B',
                ROOT / 'aidc.py',
                'obj',
                'dispatch.aid',
                '-O2',
                '--target',
                target,
                *extra,
                '-o',
                out,
            ],
            cwd=work,
            check=True,
            timeout=60,
        )
        return out.read_bytes()

    def backend(index):
        return emit(raw[index], target, 'obj', 2, simd=profiles[index])

    return dict(backend=paired(backend, expected, pairs), cli=paired(cli, expected, pairs))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case', type=Path)
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--cpu', required=True, type=int)
    parser.add_argument('--pairs', default=24, type=int)
    args = parser.parse_args()
    require(4 <= args.pairs <= 256 and args.pairs % 2 == 0, 'expected even pair count 4..256')
    os.sched_setaffinity(0, {args.cpu})
    require(os.sched_getaffinity(0) == {args.cpu}, 'CPU mismatch')
    source = read_case(args.case)['dispatch.aid']
    target = native_target()
    result = dict(
        cpu=args.cpu,
        target=target,
        llvm=version(),
        python=platform.python_version(),
        manifest=MANIFEST,
        source_sha256=sha(source),
        profile=SIMD_DEFAULTS[target],
        pairs=args.pairs,
    )
    with TemporaryDirectory(prefix='aid-dispatch-') as tmp:
        work = Path(tmp)
        verify_bounds()
        result['algebra_unsat_bytes_ns'] = algebra()
        for level in (2, 3):
            result[f'O{level}'] = inspect(args.case, work, source, level)
        result['O2_emission'] = time_emission(work, source, target, args.pairs)
        for name, stats_ in result['O2_emission'].items():
            print(name, stats_['base_ms'], stats_['simd_ms'])
    with args.out.open('x') as out:
        json.dump(result, out, indent=2)
        out.write('\n')
    print('exit 0')


if __name__ == '__main__':
    main()
