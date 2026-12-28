#!/usr/bin/env python3
"""Compare equivalent AArch64 functions in all four variants with the same C11 harness."""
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
from objectinfo import elf_sections, inspect_elf
from verification.aid_core import HERE, snapshot
from verification.native import compile_examples, include_headers
from verification.publication import check_paths, instructions

ORIGINAL = ('ipc_extra', 'post_signal', 'ring_bytes', 'peek', 'distance', 'byte_count')
CLIENT = ('sq_space', 'sq_offset', 'cq_offset', 'need_wakeup', 'distance', 'post_notify', 'accept_cqe')
CAPACITY = ('sq_space', 'cq_space', 'sq_offset', 'cq_offset', 'ring_bytes')
NAMES = ORIGINAL + ('sq_space', 'cq_space', 'sq_offset', 'cq_offset', 'need_wakeup',
                    'post_completion', 'post_notify', 'accept_cqe')
TARGET = 'aarch64-unknown-none-softfloat'


def rust_baseline(core, work, matched=False, *, access=False):
    flags = ['rustc', '--edition=2024', '--target', TARGET, '-Ctarget-cpu=generic',
             '-Copt-level=2', '-Cpanic=abort', '-Crelocation-model=static', '-Ccodegen-units=1']
    lib = work / 'libaid_abi.rlib'
    subprocess.run([*flags, '--crate-name=aid_abi', '--crate-type=rlib',
                    core / 'abi/src/lib.rs', '-o', lib], cwd=work, check=True, timeout=90)
    obj = work / ('matched.o' if matched else 'baseline.o')
    if matched:
        flags.extend(['--cfg', 'matched_mask'])
    if access:
        flags.extend(['--cfg', 'access_paths'])
    subprocess.run([*flags, '--crate-name=baseline', '--crate-type=lib', '--emit=obj',
                    '--extern', f'aid_abi={lib}', HERE / 'core/baseline.rs', '-o', obj],
                   cwd=work, check=True, timeout=90)
    return obj


def variants(core, work):
    baseline = work / 'unfused'
    baseline.mkdir()
    return {
        'unfused': compile_examples(baseline, 'aarch64', 2, fuse_guards=False),
        'aid': compile_examples(work, 'aarch64', 2),
        'rust': [rust_baseline(core, work)],
        'matched': [rust_baseline(core, work, True)],
    }


def compare_variants(versions):
    records = {key: measure(objects) for key, objects in versions.items()}
    for pair in [('unfused', 'aid'), ('rust', 'matched')]:
        a, b = [records[k] for k in pair]
        for name in set(NAMES) - set(CAPACITY):
            if a[name]['sha256'] != b[name]['sha256']:
                raise ValueError(f'unrelated code changed: {name} {pair}')
    return records


def executable_bytes(objects):
    """Include padding inside each executable section, not ELF headers or gaps between sections."""
    return sum(s.size for path in objects for s in elf_sections(path.read_bytes(), 'aarch64')
               if s.flags & 4)


def run_cases(work, harness, objects):
    binary = work / 'cases'
    subprocess.run(['ld.lld', '-m', 'aarch64elf', '--entry=_start', '-static',
                    *harness, *objects, '-o', binary], check=True, timeout=60, cwd=work)
    closed(binary.read_bytes())
    subprocess.run(['qemu-aarch64', binary], cwd=work, check=True, timeout=60)


def measure(objects, names=NAMES):
    symbols = {}
    for obj in objects:
        data = obj.read_bytes()
        closed(data)
        meta, _ = inspect_elf(data, 'aarch64', {})
        for symbol in meta['functions']:
            name = symbol['name']
            if name in symbols or name not in names or not symbol['global_symbol']:
                raise ValueError(f'unexpected or duplicate function: {name}')
            if name == 'post_signal':
                frame = check_paths(name, instructions(data, name))
                if frame:
                    raise ValueError('revisit the publication stack comparison')
            symbols[name] = symbol
    if set(symbols) != set(names):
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
        versions = variants(core, work)
        records = compare_variants(versions)
        harness = []
        for name in ('native', 'cross'):
            obj = work / f'{name}.o'
            subprocess.run([cc, '--target=aarch64-linux-gnu', '-mgeneral-regs-only',
                            '-O2', '-std=c11', '-Wall', '-Wextra', '-Werror', '-DAID_FREESTANDING',
                            '-ffreestanding', '-fno-stack-protector', '-fno-pie',
                            *include_headers(versions['aid']), '-c', HERE / f'{name}.c', '-o', obj],
                           cwd=work, check=True, timeout=60)
            harness.append(obj)
        for label, inputs in versions.items():
            run_cases(work, harness, inputs)
            print(f'PASS {label}: same C11 corpus, no unresolved symbols, post_signal paths checked')
        print('symbol             unfused       AID      Rust   matched   AID=Rust   AID=matched')
        for name in NAMES:
            sizes = ''.join(f"{r[name]['bytes']:10}" for r in records.values())
            equal = ['yes' if records['aid'][name]['sha256'] == records[k][name]['sha256'] else 'no'
                     for k in ('rust', 'matched')]
            print(f'{name:16}{sizes} {equal[0]:>10} {equal[1]:>13}')
        for label, subset in [('original six', ORIGINAL), ('five guards', CAPACITY),
                              ('live seven', CLIENT), ('all fourteen', NAMES)]:
            print(f'{label:16}' + ''.join(f"{sum(r[n]['bytes'] for n in subset):10}"
                                          for r in records.values()))
        print('executable bytes' + ''.join(f'{executable_bytes(inputs):10}' for inputs in versions.values()))


if __name__ == '__main__':
    main()
