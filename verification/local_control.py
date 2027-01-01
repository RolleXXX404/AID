"""Build a pinned AID compiler from local Git objects in an empty scratch directory."""

import os
from pathlib import Path
import re
import subprocess

from objectinfo import require
from verification.frontend import ROOT

BEFORE_PLANS = '099d488c80329dda924b2f821d4bdfdf41fc5b6c'


def extract(folder, revision):
    folder = Path(folder)
    require(re.fullmatch('[0-9a-f]{40}', revision), 'expected a complete Git commit id')
    require(not any(folder.iterdir()), 'expected an empty control directory')
    data = subprocess.check_output(
        ['git', '--no-replace-objects', 'archive', '--format=tar', revision],
        cwd=ROOT,
        timeout=120,
        env=dict(os.environ, GIT_NO_LAZY_FETCH='1', GIT_ALLOW_PROTOCOL='file'),
    )
    subprocess.run(['tar', '-xf', '-'], cwd=folder, input=data, timeout=120, check=True)


def release(folder, *, example=False):
    binary = ['--example', 'check_corpus'] if example else ['--bin', 'aidc-rs']
    subprocess.run(
        ['cargo', 'build', '--release', '--offline', '--locked', *binary, '--target-dir', 'target'],
        cwd=folder,
        check=True,
        timeout=420,
    )
    artifact = Path(folder) / 'target/release' / ('examples/check_corpus' if example else 'aidc-rs')
    require(artifact.is_file(), f'missing release artifact {artifact.name}')
    return artifact
