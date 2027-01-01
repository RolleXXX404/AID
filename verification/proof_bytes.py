"""Link two local Rust checkers and compare their complete SMT-LIB and raw LLVM output."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from objectinfo import require
from verification.frontend import ROOT, example_source


def check(revision):
    require(re.fullmatch('[0-9a-f]{40}', revision), 'expected a complete trusted local revision')
    env = dict(os.environ, GIT_NO_LAZY_FETCH='1', GIT_ALLOW_PROTOCOL='file')
    with TemporaryDirectory() as work:
        d = Path(work)
        archive = subprocess.check_output(
            [
                'git',
                '--no-replace-objects',
                'archive',
                revision,
                'rust',
                'solver_bridge.py',
                'guide.txt',
                'diagnostic-help.txt',
            ],
            cwd=ROOT,
            env=env,
            timeout=60,
        )
        subprocess.run(['tar', '-x', '-f', '-'], cwd=d, input=archive, check=True, timeout=60)
        flags = ['rustc', '--edition=2024', '-F', 'unsafe-code']
        deps = []
        for label, tree in [('before', d), ('after', ROOT)]:
            obj = d / f'lib{label}.rlib'
            cmd = [*flags, '--crate-name', label, '--crate-type=rlib', tree / 'rust/lib.rs', '-o', obj]
            subprocess.run(cmd, cwd=d, check=True, timeout=180)
            deps += ['--extern', f'{label}={obj}']
        binary = d / 'compare'
        subprocess.run(
            [*flags, *deps, Path(__file__).with_suffix('.rs').resolve(), '-o', binary],
            cwd=d,
            check=True,
            timeout=90,
        )
        payload = bytearray()
        for topic in ('contracts', 'systems', 'models', 'protocol', 'arithmetic'):
            for path in sorted((ROOT / 'examples' / topic).glob('*.aid')):
                text = example_source(path).encode('utf-8')
                payload.extend(f'{len(text)} {path.relative_to(ROOT)}\n'.encode('ascii') + text)
        print('before', revision, 'input SHA-256', sha256(payload).hexdigest(), flush=True)
        subprocess.run([binary], cwd=d, input=payload, check=True, timeout=1500)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('revision', help='trusted local language commit to compare with the current tree')
    check(parser.parse_args().revision)
