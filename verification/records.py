#!/usr/bin/env python3
"""Call typed record procedures from C and Rust through their checked ABIs."""

from __future__ import annotations

import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from abi import interface
from aidllvm import emit
from audit import closed
from check import compile_source
from verification.frontend import checked_ir
from verification.native import include_headers, native_target

HERE = ROOT / 'verification'


def compile_records(work, target, level, *, rust):
    inputs = []
    for folder, stem in (
        ('protocol', 'dispatch'),
        ('protocol', 'forward'),
        ('contracts', 'relay'),
        ('contracts', 'bounds'),
        ('contracts', 'fanout'),
    ):
        src = (ROOT / 'examples' / folder / f'{stem}.aid').read_text(encoding='utf-8')
        module = compile_source(src, target)
        obj = work / f'{stem}.o'
        obj.write_bytes(emit(checked_ir(src, module, rust), target, 'obj', level))
        closed(obj.read_bytes())
        obj.with_suffix('.h').write_text(interface(module, 'c'), encoding='utf-8')
        obj.with_suffix('.rs').write_text(interface(module, 'rust'), encoding='utf-8')
        inputs.append(obj)
    return inputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true', help='also compile and run the Rust caller')
    args = parser.parse_args()
    target = native_target()
    with tempfile.TemporaryDirectory(prefix='aid-records-') as tmp:
        work = Path(tmp)
        for level in (0, 2):
            objects = compile_records(work, target, level, rust=args.rust)
            exe = work / 'records'
            subprocess.run(
                [
                    'cc',
                    '-std=c11',
                    '-Wall',
                    '-Wextra',
                    '-Werror',
                    f'-O{level}',
                    *include_headers(objects),
                    HERE / 'protocol_records.c',
                    *objects,
                    '-o',
                    exe,
                ],
                cwd=work,
                check=True,
                timeout=30,
            )
            subprocess.run([exe], check=True, timeout=15)
            print(
                f'PASS C11 {target} O{level}: 196 dispatch, 2 forward, 98 relay, 6 clamp, 48 fanout',
                flush=True,
            )
            if args.rust:
                shutil.copyfile(HERE / 'core/records.rs', work / 'client.rs')
                link = [f'-Clink-arg={obj}' for obj in objects]
                subprocess.run(
                    ['rustc', '--edition=2024', '-Dwarnings', 'client.rs', *link, '-o', exe],
                    cwd=work,
                    check=True,
                    timeout=60,
                )
                subprocess.run([exe], check=True, timeout=15)


if __name__ == '__main__':
    main()
