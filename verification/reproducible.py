#!/usr/bin/env python3
"""Verify two independent build directories per target and optimization level."""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from aidllvm import TARGETS


def main():
    source = (ROOT / 'examples/wire/msg_info.aid').read_bytes()
    with tempfile.TemporaryDirectory(prefix='aid-repeat-') as tmp:
        for target in TARGETS:
            for opt in (0, 2):
                copies = []
                for i, folder in enumerate(('work-one', 'work two')):
                    work = Path(tmp) / folder / target / str(opt)
                    work.mkdir(parents=True)
                    path = work / f'input-{i}.aid'
                    path.write_bytes(source)
                    output = work / f'objects-{i}'
                    options = [] if target == 'wasm32' else ['--closed']
                    subprocess.run([sys.executable, '-B', ROOT / 'aidc.py', 'build', path,
                                    '--target', target, f'-O{opt}', *options, '-o', output],
                                   cwd=work, check=True, stdout=subprocess.PIPE, timeout=60)
                    subprocess.run(['sha256sum', '-c', '--quiet', 'SHA256SUMS'],
                                   cwd=output, check=True, timeout=30)
                    copies.append({item.name: item.read_bytes() for item in output.iterdir()})
                a, b = copies
                changed = sorted(name for name in set(a) | set(b) if a.get(name) != b.get(name))
                if changed:
                    raise RuntimeError(f'{target} O{opt}: different files {changed}')
                print(f'PASS {target} O{opt}: {len(a)} identical files in both builds', flush=True)


if __name__ == '__main__':
    main()
