#!/usr/bin/env python3
"""Compare the ELF definition check with GNU nm on all reference modules."""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from aidllvm import emit
from audit import _function_table, imports
from check import compile_source
from objectinfo import MACHINES, require
from verification.listings import sources


def main():
    with tempfile.TemporaryDirectory(prefix='aid-audit-') as tmp:
        path = Path(tmp) / 'module.o'

        def nm(flag):
            proc = subprocess.run(['nm', flag, path], capture_output=True, text=True,
                                  check=True, timeout=30)
            require(not proc.stderr.strip(), 'unexpected nm warning')
            return proc.stdout.strip()

        for target in MACHINES:
            count = 0
            for name, source in sources():
                ir = compile_source(source, target).ir
                for level in range(4):
                    obj = emit(ir, target, 'obj', level)
                    path.write_bytes(obj)
                    require(_function_table(obj) is False, f'{name}: missing definition or import')
                    require(nm('--defined-only') and imports(obj) == nm('--undefined-only') == '',
                            f'{name} {target} O{level}: disagreement with two-pass audit')
                    count += 1
            print(f'PASS {target}: {count} ELF objects, definition and imports agree with GNU nm', flush=True)


if __name__ == '__main__':
    main()
