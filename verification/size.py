#!/usr/bin/env python3
"""Measure six AArch64 leaf functions after running each implementation in the same harness."""
from __future__ import annotations

import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from aidllvm import version
from audit import closed
from objectinfo import inspect_elf
from verification.aid_core import HERE, snapshot
from verification.native import compile_examples, include_headers
from verification.publication import check_paths, instructions

NAMES = ('ipc_extra', 'post_signal', 'ring_bytes', 'peek', 'distance', 'byte_count')
TARGET = 'aarch64-unknown-none-softfloat'


def rust_baseline(core, work):
    flags = ['rustc', '--edition=2024', '--target', TARGET, '-Ctarget-cpu=generic',
             '-Copt-level=2', '-Cpanic=abort', '-Crelocation-model=static', '-Ccodegen-units=1']
    lib = work / 'libaid_abi.rlib'
    subprocess.run([*flags, '--crate-name=aid_abi', '--crate-type=rlib',
                    core / 'abi/src/lib.rs', '-o', lib], cwd=work, check=True, timeout=90)
    obj = work / 'baseline.o'
    subprocess.run([*flags, '--crate-name=baseline', '--crate-type=lib', '--emit=obj',
                    '--extern', f'aid_abi={lib}', HERE / 'core/baseline.rs', '-o', obj],
                   cwd=work, check=True, timeout=90)
    return obj


def run_cases(work, harness, objects):
    binary = work / 'cases'
    subprocess.run(['ld.lld', '-m', 'aarch64elf', '--entry=_start', '-static',
                    *harness, *objects, '-o', binary], check=True, timeout=60, cwd=work)
    closed(binary.read_bytes())
    subprocess.run(['qemu-aarch64', binary], cwd=work, check=True, timeout=60)


def measure(objects):
    symbols = {}
    for obj in objects:
        data = obj.read_bytes()
        closed(data)
        meta, _ = inspect_elf(data, 'aarch64', {})
        for symbol in meta['functions']:
            name = symbol['name']
            if name in symbols or name not in NAMES or not symbol['global_symbol']:
                raise ValueError(f'unexpected or duplicate function: {name}')
            if name == 'post_signal':
                frame = check_paths(name, instructions(data, name))
                if frame:
                    raise ValueError('revisit the publication stack comparison')
            symbols[name] = symbol
    if set(symbols) != set(NAMES):
        raise ValueError('incomplete function set')
    return symbols


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repository', type=Path, help='local Git checkout containing the pinned aid-core')
    args = parser.parse_args()
    cc = shutil.which('clang-19') or shutil.which('clang')
    if not cc or not shutil.which('ld.lld') or not shutil.which('qemu-aarch64'):
        raise SystemExit('Install Clang, LLD and qemu-aarch64')
    print(f'AID: LLVM {version()}, aarch64, O2, static', flush=True)
    subprocess.run(['rustc', '-vV'], check=True, timeout=30)
    print(f'Rust: {TARGET}, O2, static', flush=True)
    with tempfile.TemporaryDirectory(prefix='aid-size-') as tmp:
        work = Path(tmp)
        core = snapshot(args.repository, work)
        objects = compile_examples(work, 'aarch64', 2)
        aid = [work / f'{name}.o' for name in ('ipc', 'memory', 'ring')]
        rust = [rust_baseline(core, work)]
        # Link exactly the same compiled C tests and queue helpers in both runs.
        # Only the six named functions switch implementation.
        harness = [work / 'queue.o', work / 'notify.o', work / 'completion.o']
        for name in ('native', 'cross'):
            obj = work / f'{name}.o'
            subprocess.run([cc, '--target=aarch64-linux-gnu', '-mgeneral-regs-only',
                            '-O2', '-std=c11', '-Wall', '-Wextra', '-Werror', '-DAID_FREESTANDING',
                            '-ffreestanding', '-fno-stack-protector', '-fno-pie',
                            *include_headers(objects), '-c', HERE / f'{name}.c', '-o', obj],
                           cwd=work, check=True, timeout=60)
            harness.append(obj)
        left, right = measure(aid), measure(rust)
        for label, inputs in (('AID', aid), ('Rust', rust)):
            run_cases(work, harness, inputs)
            print(f'PASS {label}: same C11 corpus, no unresolved symbols, post_signal paths checked')
        print('symbol           AID bytes   Rust bytes   identical bytes')
        for name in NAMES:
            a, b = left[name], right[name]
            same = 'yes' if a['sha256'] == b['sha256'] else 'no'
            print(f"{name:16} {a['bytes']:9} {b['bytes']:12}   {same}")
        print(f"sum              {sum(s['bytes'] for s in left.values()):9} "
              f"{sum(s['bytes'] for s in right.values()):12}")


if __name__ == '__main__':
    main()
