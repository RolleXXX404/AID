#!/usr/bin/env python3
"""Exercise the system programming profile via real C11, Rust and ELF ABIs."""

from __future__ import annotations

import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]

from abi import interface
from aidllvm import emit
from audit import closed
from check import compile_source
from test_functions import deep_blocks, deep_expression
from verification.cross import FLAGS
from verification.frontend import checked_ir
from verification.native import native_target, include_headers

EXAMPLES = ROOT / 'examples/systems'
MODULES = ['layout', 'address', 'calls', 'loops', 'values', 'when', 'modules', 'ownership', 'loans',
           'retry', 'submission', 'ack', 'observe']


def exercise(work, target, rust, cross):
    if cross:
        cc = shutil.which('clang-19') or shutil.which('clang')
        emulator = shutil.which(f'qemu-{target}')
        if not cc or not emulator:
            raise SystemExit('Clang and qemu-user required for --cross')
        cmd = [
            cc,
            f'--target={target}-linux-gnu',
            *FLAGS[target],
            '-fuse-ld=lld',
            '-nostdlib',
            '-ffreestanding',
            '-fno-stack-protector',
            '-fno-pie',
            '-static',
            HERE / 'cross.c',
        ]
    else:
        cmd = ['cc']
    programs = {}
    bindings = []
    sources = {stem: (EXAMPLES / f'{stem}.aid').read_text(encoding='ascii') for stem in MODULES}
    sources['depth'] = deep_expression() + '\n' + deep_blocks()
    for stem, source in sources.items():
        module = compile_source(source, target)
        programs[work / f'{stem}.o'] = checked_ir(source, module, rust)
        (work / f'{stem}.h').write_text(interface(module, 'c'), encoding='ascii')
        bindings.append(interface(module, 'rust'))
    if rust and not cross:
        rs = work / 'application.rs'
        rs.write_text('\n'.join(bindings), encoding='ascii')
        subprocess.run(
            [
                'rustc',
                '--crate-type=lib',
                '--edition=2024',
                '--emit=metadata',
                '-Dwarnings',
                rs,
                '-o',
                work / 'application.rmeta',
            ],
            check=True,
            timeout=60,
        )
    for level in range(4):
        for obj, ir in programs.items():
            code = emit(ir, target, 'obj', level)
            closed(code)
            obj.write_bytes(code)
        out = work / 'client'
        subprocess.run(
            [
                *cmd,
                '-std=c11',
                '-Wall',
                '-Wextra',
                '-Werror',
                f'-O{level}',
                *include_headers(programs),
                HERE / 'systems.c',
                *programs,
                '-o',
                out,
            ],
            check=True,
            timeout=60,
        )
        if cross:
            closed(out.read_bytes())
        subprocess.run([emulator, out] if cross else [out], check=True, timeout=30)
        mode = 'QEMU' if cross else 'host'
        print(f'PASS systems {mode} {target} O{level}: {len(programs)} modules, records, addresses, calls, '
              'loops, values, when, ownership, bounded SQ/CQ', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    parser.add_argument('--cross', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='aid-systems-') as tmp:
        exercise(Path(tmp), native_target(), args.rust, False)
        if args.cross:
            for target in FLAGS:
                exercise(Path(tmp), target, args.rust, True)


if __name__ == '__main__':
    main()
