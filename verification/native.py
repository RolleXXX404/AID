#!/usr/bin/env python3
"""Build all examples from source, link with an independent C11 test, and run it."""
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
from aidllvm import emit
from check import compile_source


def main():
    if sys.platform != "linux" or platform.machine() != "x86_64":
        raise SystemExit("Use an x86_64 Linux host to run this test.")
    cc = shutil.which("cc")
    if not cc:
        raise SystemExit("A C11 compiler (cc), libc headers and pthread are required.")
    inputs = sorted((ROOT / "examples").glob("*.aid"))
    if not inputs:
        raise SystemExit("Missing examples/*.aid")
    for opt in (0, 2):
        with tempfile.TemporaryDirectory(prefix="aid-native-") as work:
            objects = []
            for source in inputs:
                ir = compile_source(source.read_text(encoding="utf-8"), "x86_64").ir
                obj = Path(work) / (source.stem + ".o")
                obj.write_bytes(emit(ir, "x86_64", "obj", opt))
                objects.append(obj)
            binary = Path(work) / "native"
            subprocess.run([cc, "-std=c11", "-Wall", "-Wextra", "-Werror", "-pthread",
                            f"-O{opt}", HERE / "native.c", *objects, "-o", binary],
                           cwd=work, check=True, timeout=30)
            print(f"x86_64 Linux O{opt} ({len(objects)} modules)", flush=True)
            subprocess.run([binary], check=True, cwd=work, timeout=60)


if __name__ == "__main__":
    main()
