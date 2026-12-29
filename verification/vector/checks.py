"""Verify SIMD profiles, packed code, tails, protocol boundaries and optional fixtures."""

import argparse
from collections import Counter
from math import ceil
from pathlib import Path
import re
import shutil
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

from aidllvm import SIMD_FEATURES, SIMD_DEFAULTS, emit_bundle
from audit import closed
from bundle import generate
from check import compile_source
from objectinfo import ELF_HEADER, require
from syntax import AidError
from verification.cross import FLAGS
from verification.frontend import ROOT, checked_ir
from verification.native import native_target
from verification.vector.bounds import check as verify_bounds
from verification.vector.equivalence import SHAPES, algebra, audit

HERE = Path(__file__).resolve().parent
SYSTEMS = ROOT / 'examples/systems'
CFLAGS = ['-O2', '-Wall', '-Wextra', '-Werror', '-std=c11', '-fno-lto']
FREESTANDING = ['-ffreestanding', '-fno-stack-protector', '-fno-vectorize', '-fno-slp-vectorize']


def program(target, dispatch):
    files = [HERE / 'lanes.aid', SYSTEMS / 'simd.aid']
    if target != 'wasm32':
        files.insert(0, SYSTEMS / 'retry.aid')
    text = '\n'.join(path.read_text(encoding='ascii') for path in files)
    if dispatch:
        text += '\n' + (dispatch.split('proc aid_deliver', 1)[0] if target == 'wasm32' else dispatch)
    return text


def products(target, profile, rust, dispatch):
    text = program(target, dispatch)
    m = compile_source(text, target)
    ir = checked_ir(text, m, rust, simd=profile)
    bare = re.sub(r'ensures\s*\[.*?\](?=\s*\{)', '', text, flags=re.S)
    stripped = checked_ir(bare, compile_source(bare, target), rust, simd=profile)
    require(bare != text and stripped == ir, 'postconditions affect raw IR')
    needed = ['peak31', 'floor13', 'scaled24', 'priority16', 'mix8']
    if dispatch:
        needed.append('aid_pick')
    for opt in range(4):
        files, rep = generate(
            m, text.encode(), opt, target != 'wasm32', simd=profile, require_simd=needed if opt >= 2 else []
        )
        require(files['raw.ll'] == ir.encode(), 'raw IR mismatch')
        other = emit_bundle(stripped, target, opt, simd=profile)
        for key, name in (('ir', 'target.ll'), ('obj', 'module.o'), ('asm', 'module.s')):
            require(other[key] == files[name], f'proof-only contract changed {name}')
        rows = rep['simd']['functions']
        if target != 'wasm32':
            require(rows['try_offer']['status'] == 'protected', 'retry loop must be protected')
            require(other['ir'].count(b'load atomic i32') == 4, 'acquire count changed')
            require(
                other['ir'].count(b'store atomic i32') == (3 if dispatch else 1), 'release count changed'
            )
            if dispatch:
                require(rows['aid_deliver']['status'] == 'protected', 'delivery must be protected')
                require(
                    other['ir'].count(b'load volatile i64') == 4
                    and other['ir'].index(b'ptr %p1tail release')
                    < other['ir'].index(b'ptr %p0head release'),
                    'receipt loads or release order changed',
                )
            if target == 'riscv64':
                require(ELF_HEADER.unpack_from(other['obj'])[7] & 6 == 0, 'RISC-V LP64 changed')
        if opt >= 2:
            require(other['ir'].count(b'aid.reduce:') == (5 if dispatch else 4), 'wrong reduction count')
            if profile == 'sse2':
                for proc, op in [(b'scaled24', b'smax'), (b'priority16', b'umax')]:
                    body = other['ir'].split(b'@' + proc + b'(', 1)[1].split(b'}', 1)[0]
                    require(b'@llvm.vector.reduce.' + op + b'.' in body, 'unexpected SSE2 comparison')
            if profile == 'neon':
                require(
                    'ld2' in files['module.s'].decode().split('scaled24:', 1)[1].split('ret', 1)[0],
                    'missing interleaved NEON load',
                )
        else:
            require(b'aid.reduce:' not in other['ir'], 'unexpected optimization')
        yield opt, files, rows


def run(cmd, work):
    subprocess.run(cmd, cwd=work, timeout=60, check=True)


def native(work, extra):
    run(
        [
            'cc',
            *CFLAGS,
            '-fno-tree-vectorize',
            '-DAID_GUARD_PAGES',
            *extra,
            '-I.',
            HERE / 'driver.c',
            'module.o',
            '-no-pie',
            '-o',
            'host',
        ],
        work,
    )
    run([work / 'host'], work)
    return 'host+guard-pages'


def cross(work, cc, target, profile, extra):
    run(
        [
            cc,
            f'--target={target}-linux-gnu',
            *FLAGS[target],
            '-fuse-ld=lld',
            *CFLAGS,
            *FREESTANDING,
            '-fno-pie',
            '-nostdlib',
            '-static',
            *extra,
            '-I.',
            HERE / 'driver.c',
            HERE.parent / 'cross.c',
            'module.o',
            '-o',
            'guest',
        ],
        work,
    )
    data = (work / 'guest').read_bytes()
    closed(data)
    if target == 'riscv64':
        require(ELF_HEADER.unpack_from(data)[7] & 6 == 0, 'linked RISC-V image uses hard-float ABI')
        for bits in (128, 256, 512):
            run(
                ['qemu-riscv64', '-cpu', f'rv64,v=true,vlen={bits},elen=64,vext_spec=v1.0', work / 'guest'],
                work,
            )
        return 'QEMU-vlen128/256/512'
    cpu = {'sse2': 'qemu64,-pni,-ssse3,-sse4.1,-sse4.2,-avx,-avx2', 'avx2': 'max', 'neon': 'cortex-a53'}
    run([f'qemu-{target}', '-cpu', cpu[profile], work / 'guest'], work)
    return 'QEMU-' + cpu[profile].split(',')[0]


def wasm(work, cc, extra):
    run(
        [cc, '--target=wasm32', *CFLAGS, *FREESTANDING, *extra, '-c', HERE / 'driver.c', '-o', 'driver.o'],
        work,
    )
    exports = ['test_cases', 'mix8', 'bias7', 'peak31', 'floor13', 'scaled24', 'priority16']
    if extra:
        exports.append('aid_pick')
    run(
        [
            'wasm-ld',
            '--no-entry',
            '--export-memory',
            *['--export=' + name for name in exports],
            'driver.o',
            'module.o',
            '-o',
            'lanes.wasm',
        ],
        work,
    )
    run(['node', HERE / 'limits.js', 'lanes.wasm'], work)
    return 'Node+memory-end'


def examples(rust):
    totals = Counter()
    for profile, (target, _) in SIMD_FEATURES.items():
        stats = Counter()
        for path in sorted((ROOT / 'examples').rglob('*.aid')):
            if path.parent.name == 'modules' and path.stem == 'math':
                continue  # dependency of main.aid, has no external procedure
            text = path.read_text(encoding='utf-8')
            if path.parent.name == 'modules' and path.stem == 'main':
                text = (path.parent / 'math.aid').read_text(encoding='utf-8') + '\n' + text
            try:
                module = compile_source(text, target)
            except AidError as exc:
                if target != 'wasm32' or exc.code != 'E07':
                    raise
                stats['E07'] += 1
                continue
            checked_ir(text, module, rust, simd=profile)
            for opt in range(4):
                _, report = generate(module, text.encode(), opt, False, simd=profile)
                stats['builds'] += 1
                stats.update(row['status'] for row in report['simd']['functions'].values())
        print('PASS examples', profile, dict(stats), flush=True)
        totals.update(stats)
    print('PASS examples total', dict(totals), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    parser.add_argument('--cross', action='store_true')
    parser.add_argument('--examples', action='store_true')
    parser.add_argument('--case', type=Path, help='optional directory with the pinned AID-vs-Rust case')
    args = parser.parse_args()
    dispatch = None
    if args.case:
        from verification.vector.dispatch import read_case

        dispatch = read_case(args.case)['dispatch.aid'].decode()
    cc = shutil.which('clang-19') or shutil.which('clang')
    if args.cross and not cc:
        parser.error('Clang is required for --cross')
    host = native_target()
    extra = ['-DAID_DISPATCH'] if dispatch else []
    print(f'SIMD rust={args.rust} cross={args.cross} dispatch={bool(dispatch)} 4096 inputs per execution')
    names = [name for name in SHAPES if dispatch or name != 'aid_pick']
    verify_bounds()
    timings = list(algebra().values())
    lemmas = len(timings)
    for profile, (target, _) in SIMD_FEATURES.items():
        with TemporaryDirectory(prefix='aid-vector-') as tmp:
            work = Path(tmp)
            for opt, files, rows in products(target, profile, args.rust, dispatch):
                (work / 'module.o').write_bytes(files['module.o'])
                if target != 'wasm32':
                    (work / 'module.h').write_bytes(files['module.h'])
                runs = []
                if opt >= 2:
                    evidence = audit(files['target.ll'].decode(), names)
                    timings.extend(evidence.values())
                    runs.append(f'QF_BV={len(evidence)}-UNSAT')
                if target == host and SIMD_DEFAULTS[host] == profile:
                    runs.append(native(work, extra))
                if args.cross:
                    runs.append(
                        wasm(work, cc, extra)
                        if target == 'wasm32'
                        else cross(work, cc, target, profile, extra)
                    )
                packed = ','.join(n for n, v in rows.items() if v['status'] == 'packed')
                print(
                    f'PASS {profile} O{opt} identical IR/asm/object with and without ensures '
                    f'packed=[{packed}] {" ".join(runs) or "compile-only"}',
                    flush=True,
                )
    sizes, times = zip(*timings)
    print(
        f'PASS SIMD QF_BV {len(times)} UNSAT including {lemmas} algebra queries, {sum(sizes)} bytes, '
        f'median {median(times) / 1e6:.3f} ms, p95 {sorted(times)[ceil(0.95 * len(times)) - 1] / 1e6:.3f} ms'
    )
    if args.examples:
        examples(args.rust)
    print('exit 0')


if __name__ == '__main__':
    main()
