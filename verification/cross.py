#!/usr/bin/env python3
"""Run the single-threaded C11 corpus on three QEMU Linux user-mode targets."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verification.native import compile_examples, include_headers
from verification.access import build_access
from verification.records import compile_records
from verification.aid_core import build_object, example_ir
from verification.wasm import WIRE_SCRIPT, RECORD_SCRIPT, record_ir
from aidllvm import emit
from audit import closed

FLAGS = {
    'aarch64': ['-mgeneral-regs-only'],
    'riscv64': ['-march=rv64ima', '-mabi=lp64', '-mno-relax'],
    'x86_64': [],
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true', help='use the checked Rust front end')
    args = parser.parse_args()
    cc = shutil.which('clang-19') or shutil.which('clang')
    if not cc or not all(shutil.which(tool) for tool in ('ld.lld', 'wasm-ld', 'node')):
        raise SystemExit('Install Clang, LLD (ld.lld and wasm-ld) and Node.js for the cross tests.')
    from verification.guest_c import guest_c
    guest_c(cc, args.rust)
    for target, flags in FLAGS.items():
        emulator = shutil.which(f'qemu-{target}')
        if not emulator:
            raise SystemExit(f'Missing qemu-{target} (qemu-user)')
        with tempfile.TemporaryDirectory(prefix='aid-cross-') as work:
            for opt, case in ((0, 'native'), (2, 'native'), (2, 'control'), (0, 'wire'),
                              (2, 'wire'), (0, 'access'), (2, 'access'),
                              (0, 'records'), (2, 'records')):
                if case == 'records':
                    objects = compile_records(Path(work), target, opt, rust=args.rust)
                    source = HERE / 'protocol_records.c'
                elif case == 'access':
                    objects = [build_access(Path(work), target, opt, rust=args.rust)]
                    source = HERE / 'access.c'
                elif case == 'wire':
                    objects = [build_object(Path(work), 'wire/msg_info', target, opt, binding='c', rust=args.rust)]
                    source = HERE / 'wire.c'
                else:
                    objects = compile_examples(work, target, opt, rust=args.rust)
                    source = HERE / 'native.c'
                if case == 'control':
                    build_object(Path(work), 'ipc', target, opt, mutant=True, binding='c', rust=args.rust)
                for obj in objects:
                    closed(obj.read_bytes())
                binary = Path(work) / 'cases'
                subprocess.run([
                    cc, f'--target={target}-linux-gnu', *flags, '-fuse-ld=lld',
                    '-std=c11', '-Wall', '-Wextra', '-Werror', '-DAID_FREESTANDING',
                    '-nostdlib', '-ffreestanding', '-fno-stack-protector', '-fno-pie',
                    '-static', f'-O{opt}', *include_headers(objects), source, HERE / 'cross.c', *objects,
                    '-o', binary,
                ], cwd=work, check=True, timeout=60)
                closed(binary.read_bytes())
                proc = subprocess.run([emulator, binary], cwd=work, timeout=60)
                if case == 'control':
                    if proc.returncode != 42:
                        raise SystemExit(f'{target}: IPC negative control returned {proc.returncode}, expected 42')
                    print(f'PASS qemu-{target} O{opt}: rejected IPC negative control', flush=True)
                elif case == 'records':
                    proc.check_returncode()
                    print(f'PASS qemu-{target} O{opt}: 196 dispatch, 2 forward, 98 relay, 6 clamp, 48 fanout', flush=True)
                elif case == 'access':
                    proc.check_returncode()
                    print(f'PASS qemu-{target} O{opt}: 9 specialized sizes, 18432 cursor cases', flush=True)
                elif case == 'wire':
                    proc.check_returncode()
                    print(f'PASS qemu-{target} O{opt}: wire roundtrips and rejections', flush=True)
                elif proc.returncode:
                    raise SystemExit(f'{target} O{opt}: QEMU status {proc.returncode} '
                                     '(42 = IPC mismatch, CHECK = 1 + line % 254)')
                else:
                    print(f'PASS qemu-{target} O{opt}: C11 IPC, scalars and SQE', flush=True)

    # O0 can contain relocations and a stack pointer. Link it before running in Node.
    with tempfile.TemporaryDirectory(prefix='aid-wasm-') as work:
        obj, module = Path(work) / 'wire.o', Path(work) / 'wire.wasm'
        ir = example_ir('wire/msg_info', 'wasm32', rust=args.rust)
        for opt in (0, 2):
            obj.write_bytes(emit(ir, 'wasm32', 'obj', opt))
            subprocess.run(['wasm-ld', '--no-entry', '--export=ipc_extra', '--export=ipc_encode',
                            obj, '-o', module], check=True, timeout=30)
            script = WIRE_SCRIPT.replace('O2', f'O{opt}')
            subprocess.run(['node', '-e', script], input=module.read_bytes(), check=True, timeout=60)
        ir = record_ir(args.rust)
        for opt in (0, 2):
            obj.write_bytes(emit(ir, 'wasm32', 'obj', opt))
            subprocess.run(['wasm-ld','--no-entry','--export=inspect_packet','--export-memory',
                            obj,'-o',module], check=True, timeout=30)
            script = RECORD_SCRIPT.replace('O2', f'O{opt}')
            subprocess.run(['node','-e',script],input=module.read_bytes(),check=True,timeout=60)


if __name__ == '__main__':
    main()
