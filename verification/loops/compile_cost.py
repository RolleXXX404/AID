"""In-process frontends, object generation, and exact artifact checks on bounded loops."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from aidllvm import emit, version
from audit import closed
from check import compile_source
from objectinfo import inspect_elf, require
from verification.frontend import ROOT
from verification.vector.dispatch import stats

HERE = Path(__file__).resolve().parent
MODES = ('expand', 'auto', 'keep', '4')


def program():
    sample = (HERE.parent / 'sample.aid').read_text(encoding='ascii')
    require(sample.count('limit 4 ') == 1, 'sample changed')
    return (HERE / 'arrays.aid').read_text(encoding='ascii').split('// Nested', 1)[0] + sample.replace(
        'limit 4 ', 'limit 256 '
    )


def collect(work, text, mode, profile):
    module = compile_source(text, loops=mode)
    raw = module.llvm_ir(simd=bool(profile))
    (work / f'{mode}.ll').write_text(raw)
    obj = emit(raw, 'aarch64', 'obj', 2, simd=profile)
    closed(obj)
    meta, _ = inspect_elf(obj, 'aarch64', {}, simd=profile)
    code = sum(f['bytes'] for f in meta['functions'])
    return (
        raw,
        obj,
        dict(
            ir_bytes=len(raw),
            ir_sha256=sha256(raw.encode()).hexdigest(),
            elf_bytes=len(obj),
            code_bytes=code,
            elf_sha256=sha256(obj).hexdigest(),
        ),
    )


def sample(text, mode, profile):
    begin = perf_counter_ns()
    module = compile_source(text, loops=mode)
    validated = perf_counter_ns()
    raw = module.llvm_ir(simd=bool(profile))
    prepared = perf_counter_ns()
    obj = emit(raw, 'aarch64', 'obj', 2, simd=profile)
    done = perf_counter_ns()
    return (
        raw,
        obj,
        dict(
            check=validated - begin,
            raw=prepared - validated,
            frontend=prepared - begin,
            llvm=done - prepared,
            object=done - begin,
        ),
    )


def summarize(rows, controls):
    summary = {}
    for mode, samples in rows.items():
        out = {}
        for key in samples[0]:
            column = [s[key] for s in samples]
            paired = [a[key] / n for a, n in zip(controls, column, strict=True)]
            out[key] = dict(
                ms=stats([t / 1e6 for t in column]),
                expand_over_mode=median(paired),
                wins=sum(v > 1 for v in paired),
            )
        summary[mode] = out
    return summary


def measure(work, text, profile, rounds):
    refs = {mode: collect(work, text, mode, profile) for mode in MODES}
    rows = {key: [] for key in MODES}
    for block in range(-4, rounds):
        for j in range(len(MODES)):
            mode = MODES[(block + j) % len(MODES)]
            raw, obj, times = sample(text, mode, profile)
            require((raw, obj) == refs[mode][:2], 'artifact drift during timing')
            if block >= 0:
                rows[mode].append(times)
    rust = {key: [] for key in MODES}
    output = subprocess.check_output(
        [work / 'measure', str(rounds), profile or 'default'], cwd=work, text=True, timeout=180
    )
    for line in output.splitlines():
        key, i, checked, total = line.split()
        require(int(i) == len(rust[key]) and 0 < int(checked) < int(total), 'invalid Rust interval')
        rust[key].append(dict(check=int(checked), raw=int(total) - int(checked), frontend=int(total)))
    require(all(len(r) == rounds for r in rust.values()), 'missing paired Rust timing')
    result = {'artifacts': {mode: ref[2] for mode, ref in refs.items()}}
    for name, data in [('python', rows), ('rust', rust)]:
        summary = summarize(data, data['expand'])
        result[name] = dict(summary=summary, blocks_ns=data)
        for mode, item in summary.items():
            print(
                profile or 'default',
                name,
                mode,
                'ms',
                {k: round(v['ms']['median'], 3) for k, v in item.items()},
                flush=True,
            )
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cpu', type=int, required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--rounds', type=int, default=24)
    args = parser.parse_args()
    require(4 <= args.rounds <= 160 and not args.rounds % 4, 'need 4..160 rounds divisible by 4')
    os.sched_setaffinity(0, {args.cpu})
    require(os.sched_getaffinity(0) == {args.cpu}, 'CPU mismatch')
    text = program()
    info = dict(
        host=platform.machine(),
        kernel=platform.release(),
        target='aarch64',
        cpu=args.cpu,
        python=platform.python_version(),
        llvm=version(),
        level=2,
        rounds=args.rounds,
        warmup=4,
        rustc=subprocess.check_output(['rustc', '--version'], text=True, timeout=30).strip(),
        source_sha256=sha256(text.encode()).hexdigest(),
    )
    with TemporaryDirectory(prefix='aid-loop-cost-') as name:
        work = Path(name)
        (work / 'input.aid').write_text(text)
        subprocess.run(
            [
                'cargo',
                'build',
                '--release',
                '--offline',
                '--locked',
                '--lib',
                '--target-dir',
                ROOT / 'target',
            ],
            cwd=ROOT,
            check=True,
            timeout=300,
        )
        library = ROOT / 'target/release/libaidc.rlib'
        subprocess.run(
            [
                'rustc',
                '--edition=2024',
                '-O',
                '-Dwarnings',
                '--extern',
                f'aidc={library}',
                HERE / 'compile_cost.rs',
                '-o',
                work / 'measure',
            ],
            check=True,
            cwd=work,
            timeout=90,
        )
        for profile in (None, 'neon'):
            info[profile or 'default'] = measure(work, text, profile, args.rounds)
    with args.out.open('x') as out:
        json.dump(info, out, indent=2)
        out.write('\n')
    print('exit 0')


if __name__ == '__main__':
    main()
