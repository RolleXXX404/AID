#!/usr/bin/env python3
"""Run the single-threaded C11 corpus on three QEMU Linux user-mode targets."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verification.native import compile_examples
from verification.aid_core import build_object
from audit import closed

FLAGS = {
    'aarch64': ['-mgeneral-regs-only'],
    'riscv64': ['-march=rv64ima', '-mabi=lp64', '-mno-relax'],
    'x86_64': [],
}


def main():
    cc = shutil.which('clang-19') or shutil.which('clang')
    if not cc or not shutil.which('ld.lld'):
        raise SystemExit('Install Clang and LLD to build the freestanding test harness.')
    for target, flags in FLAGS.items():
        emulator = shutil.which(f'qemu-{target}')
        if not emulator:
            raise SystemExit(f'Missing qemu-{target} (qemu-user)')
        with tempfile.TemporaryDirectory(prefix='aid-cross-') as work:
            for opt, control in ((0, False), (2, False), (2, True)):
                objects = compile_examples(work, target, opt)
                if control:
                    build_object(Path(work), 'ipc', target, opt, mutant=True)
                for obj in objects:
                    closed(obj.read_bytes())
                binary = Path(work) / 'cases'
                subprocess.run([
                    cc, f'--target={target}-linux-gnu', *flags, '-fuse-ld=lld',
                    '-std=c11', '-Wall', '-Wextra', '-Werror', '-DAID_FREESTANDING',
                    '-nostdlib', '-ffreestanding', '-fno-stack-protector', '-fno-pie',
                    '-static', f'-O{opt}', HERE / 'native.c', HERE / 'cross.c', *objects,
                    '-o', binary,
                ], cwd=work, check=True, timeout=60)
                closed(binary.read_bytes())
                proc = subprocess.run([emulator, binary], cwd=work, timeout=60)
                if control:
                    if proc.returncode != 42:
                        raise SystemExit(f'{target}: IPC negative control returned {proc.returncode}, expected 42')
                    print(f'PASS qemu-{target} O{opt}: rejected IPC negative control', flush=True)
                elif proc.returncode:
                    raise SystemExit(f'{target} O{opt}: QEMU status {proc.returncode} '
                                     '(42 = IPC mismatch, CHECK = 1 + line % 254)')
                else:
                    print(f'PASS qemu-{target} O{opt}: C11 IPC, scalars and SQE', flush=True)


if __name__ == '__main__':
    main()
