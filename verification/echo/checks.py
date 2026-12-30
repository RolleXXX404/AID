"""Cross-check a Wasm recording with a native receiver on the same host."""
import argparse
from pathlib import Path
import platform
import subprocess
from tempfile import TemporaryDirectory

from abi import c_header
from aidllvm import emit
from check import compile_source
from examples.echo.build import HERE, compile_wave
from postcheck import group_claims
from verification.frontend import checked_ir

TESTS = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    args = parser.parse_args()
    target = platform.machine()
    if target not in ('x86_64', 'aarch64'):
        raise SystemExit('Run on Linux x86_64 or aarch64')
    with TemporaryDirectory() as work:
        root = Path(work)
        wasm = root / 'wave.wasm'
        wasm.write_bytes(compile_wave(args.rust))
        for name in ('wave', 'gate'):
            source = (HERE / f'{name}.aid').read_text(encoding='utf-8')
            simd = None if name == 'gate' else {'x86_64': 'sse2', 'aarch64': 'neon'}[target]
            with group_claims(8):
                module = compile_source(source, target, loops='auto')
            ir = checked_ir(source, module, args.rust, simd=simd)
            (root / f'{name}.h').write_text(c_header(module), encoding='utf-8')
            (root / f'{name}.o').write_bytes(emit(ir, target, 'obj', 3, simd=simd))
        subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-I.',
                        TESTS / 'replay.c', 'wave.o', 'gate.o', '-o', 'replay'], cwd=root, check=True)
        subprocess.run(['node', TESTS / 'checks.cjs', wasm, root / 'replay'], check=True)


if __name__ == '__main__':
    main()
