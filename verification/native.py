#!/usr/bin/env python3
"""Build all examples from source, link with an independent C11 test, and run it."""
import argparse
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT))
from abi import interface
from aidllvm import emit
from check import compile_source
from verification.frontend import checked_ir


def native_target():
    machine = platform.machine()
    if sys.platform != "linux" or machine not in ("x86_64", "aarch64"):
        raise SystemExit("Use an x86_64 or aarch64 Linux host to run this test.")
    return machine


def compile_examples(work, target, opt, *, rust=False, fuse_guards=True):
    inputs = sorted((ROOT / "examples").glob("*.aid"))
    if not inputs:
        raise SystemExit("Missing examples/*.aid")
    objects = []
    for source in inputs:
        text = source.read_text(encoding="utf-8")
        module = compile_source(text, target, fuse_guards=fuse_guards)
        obj = Path(work) / (source.stem + ".o")
        obj.write_bytes(emit(checked_ir(text, module, rust, fuse_guards=fuse_guards),
                             target, "obj", opt))
        obj.with_suffix('.h').write_text(interface(module, 'c'), encoding='utf-8')
        objects.append(obj)
    return objects


def include_headers(objects):
    # Keep the independent C prototypes. The compiler must accept both declarations.
    return [arg for obj in objects for arg in ('-include', obj.with_suffix('.h'))]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true', help='use the checked Rust front end')
    args = parser.parse_args()
    target = native_target()
    cc = shutil.which("cc")
    if not cc:
        raise SystemExit("A C11 compiler (cc), libc headers and pthread are required.")
    for opt in (0, 2):
        with tempfile.TemporaryDirectory(prefix="aid-native-") as work:
            objects = compile_examples(work, target, opt, rust=args.rust)
            binary = Path(work) / "native"
            subprocess.run([cc, "-std=c11", "-Wall", "-Wextra", "-Werror", "-pthread",
                            f"-O{opt}", *include_headers(objects), HERE / "native.c",
                            *objects, "-o", binary],
                           cwd=work, check=True, timeout=30)
            print(f"{target} Linux O{opt} ({len(objects)} modules)", flush=True)
            subprocess.run([binary], check=True, cwd=work, timeout=60)


if __name__ == "__main__":
    main()
