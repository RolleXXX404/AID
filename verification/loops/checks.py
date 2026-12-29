"""Check compact IR, proof erasure and executable loop behavior on all profiles."""

import argparse
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import SIMD_DEFAULTS, SIMD_FEATURES, TARGETS, emit_bundle
from audit import closed
from bundle import generate
from check import compile_source
from objectinfo import ELF_HEADER, require
from verification.cross import FLAGS
from verification.frontend import ROOT, checked_ir
from verification.native import native_target
from verification.vector.checks import CFLAGS, FREESTANDING

HERE = Path(__file__).resolve().parent
EXAMPLES = ROOT / 'examples/systems'
MODES = ('auto', 'keep', '4')
PROFILES = {
    'neon': ('cortex-a53',),
    'sse2': ('qemu64,-pni,-ssse3,-sse4.1,-sse4.2,-avx,-avx2',),
    'avx2': ('max',),
    'rvv': tuple(f'rv64,v=true,vlen={n},elen=64,vext_spec=v1.0' for n in (128, 256, 512)),
}


def source(target):
    paths = [EXAMPLES / 'loop_policy.aid', HERE / 'arrays.aid', HERE / 'shift.aid']
    if target != 'wasm32':
        paths.insert(0, EXAMPLES / 'loops.aid')
        paths.append(HERE / 'protocol.aid')
    return '\n'.join(path.read_text(encoding='ascii') for path in paths)


def without_contracts(text):
    return re.sub(r'ensures\s*\[.*?\](?=\s*\{)', lambda m: re.sub(r'[^\n]', ' ', m[0]), text, flags=re.S)


def run(work, *args):
    status = subprocess.run(args, cwd=work, timeout=90).returncode
    require(status == 0, f'{args[0]} returned {status} (driver failure = 1 + line % 254)')


def prepare(work, target, module, host, cross):
    if target != 'wasm32':
        (work / 'module.h').write_text(interface(module, 'c'), encoding='ascii')
    if target == host:
        run(work, 'cc', *CFLAGS, '-I.', '-fno-tree-vectorize', '-c', HERE / 'driver.c', '-o', 'host.o')
    if not cross:
        return
    cc = shutil.which('clang-19') or shutil.which('clang')
    require(cc, 'Clang required for --cross')
    if target == 'wasm32':
        run(work, cc, '--target=wasm32', *CFLAGS, *FREESTANDING, '-c', HERE / 'driver.c', '-o', 'driver.o')
    else:
        flags = [
            cc,
            f'--target={target}-linux-gnu',
            *FLAGS[target],
            *CFLAGS,
            *FREESTANDING,
            '-fno-pie',
            '-I.',
            '-c',
        ]
        run(work, *flags, HERE / 'driver.c', '-o', 'driver.o')
        run(work, *flags, HERE.parent / 'cross.c', '-o', 'entry.o')


def execute(work, target, profile, obj, host, cross):
    (work / 'module.o').write_bytes(obj)
    counts = [0, 0, 0]
    if target == host and profile in (None, SIMD_DEFAULTS[host]):
        run(work, 'cc', '-no-pie', '-fno-lto', 'host.o', 'module.o', '-o', 'host')
        run(work, work / 'host')
        counts[0] = 1
    if not cross:
        return counts
    if target == 'wasm32':
        run(
            work,
            'wasm-ld',
            '--no-entry',
            '--export-memory',
            '--export=test_cases',
            '--export=prefix64',
            '--export=update31',
            'driver.o',
            'module.o',
            '-o',
            'cases.wasm',
        )
        run(work, 'node', HERE / 'guard.js', 'cases.wasm')
        counts[2] = 1
    else:
        run(work, 'ld.lld', '-static', '-e', '_start', 'entry.o', 'driver.o', 'module.o', '-o', 'cases')
        data = (work / 'cases').read_bytes()
        closed(data)
        if target == 'riscv64':
            require(ELF_HEADER.unpack_from(data)[7] & 6 == 0, 'RISC-V LP64 changed')
        for cpu in PROFILES.get(profile if profile else target, ('default',)):
            args = [] if cpu == 'default' else ['-cpu', cpu]
            run(work, 'qemu-' + target, *args, work / 'cases')
            counts[1] += 1
    return counts


def prove_unchanged(m, bare, text, stripped, profile, mode, rust):
    raw = checked_ir(text, m, rust, loops=mode, simd=profile)
    other = checked_ir(stripped, bare, rust, loops=mode, simd=profile)
    require(raw == other, 'proof changed raw LLVM IR')
    require('!llvm.loop' in raw and 'alloca' not in raw, 'missing loop or unexpected stack storage')
    if m.target != 'wasm32':
        section = raw.split('@sample256(', 1)[1].split('}', 1)[0]
        copies = int(mode) if mode.isdecimal() else (16 if mode == 'auto' else 1)
        require(section.count('load atomic i32') == copies, 'repeated or lost retry observation')
        section = raw.split('@poll_count(', 1)[1].split('}', 1)[0]
        require(section.count('load atomic i64') == 1, 'bound must be captured once')
    return raw, other


def check(target, profile, module, bare, text, stripped, mode, rust, work, host, cross, levels):
    raw, other = prove_unchanged(module, bare, text, stripped, profile, mode, rust)
    totals = [0, 0, 0]
    edges = []
    for level in levels:
        required = ['sum64']
        if target != 'wasm32':
            required.append('sample256')
        files, rep = generate(
            module,
            text.encode(),
            level,
            target != 'wasm32',
            simd=profile,
            loops=mode,
            require_loop=required,
        )
        require(files['raw.ll'] == raw.encode(), 'bundle changed raw IR')
        mirror = emit_bundle(other, target, level, simd=profile)
        for key, dst in [('obj', 'module.o'), ('asm', 'module.s'), ('ir', 'target.ll')]:
            require(mirror[key] == files[dst], f'contract changed {dst}')
        meta = rep['loops']
        if target != 'wasm32':
            require(meta['backedges']['raw']['copy_words'] == 0, 'staged fields must remain expanded')
            if profile:
                for name in ('inspect', 'snapshot', 'route', 'nested_poll', 'poll_count', 'sample256'):
                    require(rep['simd']['functions'][name]['status'] == 'protected', 'protocol vectorized')
        if mode == '4':
            plan = next(d for d in meta['decisions'] if d['symbol'] == 'update31')
            require((plan['factor'], plan['tail']) == (4, 3), 'incorrect grouped update')
        edges.append(sum(meta['backedges']['target'].values()))
        results = execute(work, target, profile, mirror['obj'], host, cross)
        totals = [a + b for a, b in zip(totals, results, strict=True)]
    print(
        f'PASS {target} {profile or "default"} {mode} levels={levels} raw={len(raw)} '
        f'target_edges={edges} executions={totals}',
        flush=True,
    )
    return totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    parser.add_argument('--cross', action='store_true')
    parser.add_argument('--matrix', action='store_true', help='O0-O3, default and SIMD, all policies')
    args = parser.parse_args()
    host = native_target()
    totals = [0, 0, 0]
    builds = 0
    levels = [0, 1, 2, 3] if args.matrix else [0, 2]
    modes = MODES if args.matrix else ['4']
    for target in TARGETS:
        text = source(target)
        stripped = without_contracts(text)
        module, bare = (compile_source(s, target, loops='keep') for s in (text, stripped))
        profiles = [None] + (
            [name for name, (owner, _) in SIMD_FEATURES.items() if owner == target]
            if args.matrix
            else [SIMD_DEFAULTS[target]]
        )
        with TemporaryDirectory(prefix='aid-loop-') as tmp:
            work = Path(tmp)
            prepare(work, target, module, host, args.cross)
            for profile in profiles:
                for mode in modes:
                    counts = check(
                        target,
                        profile,
                        module,
                        bare,
                        text,
                        stripped,
                        mode,
                        args.rust,
                        work,
                        host,
                        args.cross,
                        levels,
                    )
                    builds += len(levels)
                    totals = [a + b for a, b in zip(totals, counts, strict=True)]
    print(
        f'PASS loops {builds} proof-erasure comparisons, 2048 inputs per execution, '
        f'host={totals[0]}, QEMU={totals[1]}, Node={totals[2]}'
    )
    print('exit 0')


if __name__ == '__main__':
    main()
