"""Fresh matrix builds, proof erasure and executable cross-target checks."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from aidllvm import emit_bundle, SIMD_DEFAULTS, SIMD_FEATURES, TARGETS, version
from audit import closed
from check import compile_source
from objectinfo import ELF_HEADER, require
from verification.cross import FLAGS
from verification.frontend import ROOT, checked_ir
from verification.loops.checks import CFLAGS, FREESTANDING, PROFILES
from verification.native import native_target

from .compiler import build, digest

HERE = Path(__file__).parent
CASES = ('transform', 'matmul', 'elementwise', 'minimum', 'extrema', 'transpose')
CALLS = 1 + 1024 * 7


def command(folder, *args, ok=0):
    out = subprocess.run(args, cwd=folder, timeout=120, capture_output=True)
    require(out.returncode == ok, f'{args[0]} returned {out.returncode}: {out.stderr[-600:]!r}')
    return out


def modules(folder, target, level, profile):
    results = {}
    for name in CASES:
        source = (HERE / 'cases' / (name + '.aid')).read_text()
        chosen, files = build(source, target=target, profile=profile, opt=level, strict=True)
        impl = chosen.selected
        require(
            not chosen.rejected and impl.opt == level and impl.profile == profile, 'unexpected fallback'
        )
        stripped = re.sub(r'ensures\s*\[.*?\](?=\s*\{)', '', impl.source, flags=re.S)
        require(stripped != impl.source, 'missing generated AID constraints')
        raw = checked_ir(stripped, compile_source(stripped, target), True, simd=profile)
        require(raw == impl.raw, 'proof changed raw code')
        blank = emit_bundle(raw, target, level, simd=profile)
        for key, dst in [('obj', 'module.o'), ('asm', 'module.s'), ('ir', 'target.ll')]:
            require(blank[key] == files[dst], 'proof changed ' + dst)
        obj = files['module.o']
        (folder / f'{name}.o').write_bytes(obj)
        if target != 'wasm32':
            (folder / f'{name}.h').write_bytes(files['module.h'])
            (folder / f'{name}.rs').write_bytes(files['binding.rs'])
        machine = json.loads(files['matrix.json'])['machine_simd']
        packed = bool(machine and machine['functions'][name]['status'] == 'packed')
        results[name] = dict(
            bytes=len(obj),
            sha256=digest(obj),
            packed=packed,
            vector_math=impl.vector_ops,
            queries=len(impl.after.clauses),
            smt_bytes=len(impl.after.script),
        )
    return results


def rust(folder):
    # The Rust wrapper takes references to complete arrays, never raw pointers.
    program = """mod transform;
fn main() {
    let x = [10,20,30];
    let w = [[0,0,1],[1,0,0],[0,1,0]];
    let mut y = [101,202,303];
    assert_eq!(transform::invoke(&x,&w,&mut y),0);
    assert_eq!(y,[20,30,10]);
    let mut wrong = w;
    wrong[2][2]=256;
    assert_eq!(transform::invoke(&x,&wrong,&mut y),1);
    assert_eq!(y,[20,30,10]);
}"""
    file = folder / 'invoke.rs'
    args = ['rustc', '--edition=2024', '-C', 'link-arg=transform.o', file, '-o', 'caller']
    file.write_text(program)
    command(folder, *args)
    command(folder, folder / 'caller')
    for bad, code in [
        (program.replace('let x =', 'let mut x =').replace('&mut y', '&mut x'), 'E0502'),
        (program.replace('(&x,&w,', '(&x,&[0;9],'), 'E0308'),
    ]:
        file.write_text(bad)
        result = command(folder, *args, ok=1)
        require(code.encode() in result.stderr, 'wrong Rust refusal')
    return 3


def execute(work, target, profile, host, cc):
    counts = Counter()
    objects = [f'{name}.o' for name in CASES]
    driver = HERE / 'driver.c'
    common = [*CFLAGS, '-I', work]
    if target == host and profile in (None, SIMD_DEFAULTS[host]):
        command(work, 'cc', *common, '-no-pie', '-fno-tree-vectorize', driver, *objects, '-o', 'host')
        command(work, work / 'host')
        counts['native'] += 1
    if target == 'wasm32':
        command(work, cc, '--target=wasm32', *common, *FREESTANDING, '-c', driver, '-o', 'main.o')
        command(work, 'wasm-ld', '--no-entry', '--export=test_cases', 'main.o', *objects, '-o', 'math.wasm')
        command(
            work,
            'node',
            '-e',
            """const fs=require('node:fs');
        const mod=new WebAssembly.Module(fs.readFileSync('math.wasm'));
        if(new WebAssembly.Instance(mod).exports.test_cases()!==0) throw Error('matrix result');""",
        )
        counts['node'] += 1
    else:
        command(
            work,
            cc,
            f'--target={target}-linux-gnu',
            *FLAGS[target],
            *common,
            *FREESTANDING,
            '-fno-pie',
            '-fuse-ld=lld',
            '-nostdlib',
            '-static',
            driver,
            ROOT / 'verification/cross.c',
            *objects,
            '-o',
            'test',
        )
        exe = work / 'test'
        data = exe.read_bytes()
        closed(data)
        if target == 'riscv64':
            require(ELF_HEADER.unpack_from(data)[7] & 6 == 0, 'RISC-V LP64 changed')
        for cpu in PROFILES.get(profile, ('default',)):
            options = [] if cpu == 'default' else ['-cpu', cpu]
            command(work, 'qemu-' + target, *options, exe)
            counts['qemu'] += 1
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', type=Path)
    parser.add_argument('--quick', action='store_true', help='O3, default SIMD profile of each target')
    args = parser.parse_args()
    cc = shutil.which('clang-19') or shutil.which('clang')
    require(cc, 'missing Clang')
    host = native_target()
    totals = Counter()
    rows = []
    for target in TARGETS:
        profiles = (
            [SIMD_DEFAULTS[target]]
            if args.quick
            else [None, *[k for k, (owner, _) in SIMD_FEATURES.items() if owner == target]]
        )
        for profile in profiles:
            for level in (3,) if args.quick else range(4):
                with TemporaryDirectory(prefix='aid-matrix-') as tmp:
                    work = Path(tmp)
                    results = modules(work, target, level, profile)
                    counts = execute(work, target, profile, host, cc)
                    if level == 3 and target == host and profile == SIMD_DEFAULTS[host]:
                        counts['rust_controls'] = rust(work)
                    totals.update(counts)
                    packed = [name for name, r in results.items() if r['packed'] and r['vector_math']]
                    rows.append(
                        dict(
                            target=target,
                            profile=profile,
                            level=level,
                            results=results,
                            executions=dict(counts),
                        )
                    )
                    print(
                        'PASS',
                        target,
                        profile or 'default',
                        f'O{level}',
                        dict(counts),
                        'packed arithmetic',
                        ','.join(packed) or '-',
                        flush=True,
                    )
    require(totals['rust_controls'] == 3, 'Rust checks missing')
    runs = sum(totals[k] for k in ('native', 'node', 'qemu'))
    count = len(rows) * len(CASES)
    require(count == (24 if args.quick else 216), 'incomplete builds')
    if args.json:
        with args.json.open('x') as out:
            json.dump(
                dict(
                    host=host, llvm=version(), calls_per_run=CALLS, builds=count, summary=totals, rows=rows
                ),
                out,
                indent=2,
            )
            out.write('\n')
    print(f'PASS {count} verified builds, equal raw/target/assembly/object pairs without proofs')
    print(f'PASS {runs * CALLS} differential calls', dict(totals))
    print('exit 0')


if __name__ == '__main__':
    main()
