#!/usr/bin/env python3
"""Call the largest mixed-width records with a u64 status through C11."""

import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from abi import interface
from aidllvm import emit
from audit import closed
from check import compile_source
from verification.cross import FLAGS
from verification.frontend import checked_ir
from verification.native import native_target
from verification.proof import require
from verification.record_layouts import HEADER, declaration, field_type


def source(widths):
    props = ',\n'.join(f'published(dst) => dst.f{i} == src.f{i}' for i in range(64))
    stages = '\n'.join(f'stage dst.f{i}=src.f{i};' for i in reversed(range(64)))
    return (
        HEADER
        + declaration('Boundary', widths)
        + f"""
proc copy_record(src:receipt<Boundary>,dst:slot<Boundary>,take:u32)->Result
    uses[consume(src) on Result.Ok,read(src),publish(dst) on Result.Ok]
    ordered[dst,src]
    ensures [take == 0 => result == Result.Refused && cancelled(dst) && retained(src),
             take != 0 => result == Result.Ok && published(dst) && consumed(src),
             {props}] {{
    guard take != 0 else {{ finish [cancel dst, retain src] -> Result.Refused; }}
    {stages}
    finish [publish dst, consume src] -> Result.Ok;
}}
"""
    )


def initializer(widths):
    out = ['static void initialize_variants(Aid_Boundary *p, unsigned salt) {']
    for i, w in enumerate(widths):
        if i % 3 == 0:
            ty = field_type(i, w)
            out.append(f'    p->f{i} = ((salt >> {(i // 3) % 3}) & 1u) ? Aid_{ty}_High : Aid_{ty}_Low;')
    return '\n'.join(out + ['}', ''])


def exercise(work, target, cross, rust):
    if cross:
        cc = shutil.which('clang-19') or shutil.which('clang')
        emulator = shutil.which(f'qemu-{target}')
        require(cc and emulator, f'missing Clang or qemu-{target}')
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
    obj = work / 'boundary.o'
    exe = work / 'client'
    for first in (32, 64):
        widths = (first, 96 - first) * 32
        text = source(widths)
        mod = compile_source(text, target)
        require(len(mod.procs['copy_record'].ensures) == 66, 'incomplete boundary proof')
        ir = checked_ir(text, mod, rust)
        require(ir.count('load volatile') == 64 and ir.count('store atomic') == 2, 'missing effects')
        header = interface(mod, 'c') + initializer(widths)
        (work / 'boundary.h').write_text(header, encoding='ascii')
        # Padding is bytes 4..7 for u32/u64 pairs and 12..15 for u64/u32.
        options = [
            '-std=c11',
            '-Wall',
            '-Wextra',
            '-Werror',
            '-I',
            work,
            f'-DPAD_OFFSET={4 if first == 32 else 12}',
            '-DLAST_OFFSET=504',
        ]
        for opt in range(4):
            product = emit(ir, target, 'obj', opt)
            closed(product)
            obj.write_bytes(product)
            subprocess.run(
                [*cmd, *options, f'-O{opt}', HERE / 'record_edges.c', obj, '-o', exe],
                check=True,
                timeout=60,
            )
            if cross:
                closed(exe.read_bytes())
            subprocess.run([emulator, exe] if cross else [exe], check=True, timeout=30)
        mode = 'QEMU' if cross else 'host'
        print(
            f'PASS {mode} {target} u{first} first: 66 clauses, O0..O3, 64 calls, 512 bytes each', flush=True
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    parser.add_argument('--cross', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='aid-record-edges-') as tmp:
        work = Path(tmp)
        exercise(work, native_target(), False, args.rust)
        if args.cross:
            for target in FLAGS:
                exercise(work, target, True, args.rust)


if __name__ == '__main__':
    main()
