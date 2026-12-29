"""Replay original ordered system suites from three fixed, local language revisions."""

from collections import Counter
import hashlib
import json
import os
import subprocess
import sys
import tempfile

from objectinfo import require
from verification.frontend import ROOT, OUT
from verification.rust_frontend import Corpus
from verification.system_contracts import cases

# The pairs include both repeated examples and negative diagnostics. Do not
# silently regenerate digests when a producer or its input files change.
VERSIONS = (
    (
        '35c69d31c15126c527a4a8f770fb1ba9aedd827f',
        409,
        101,
        'a65605a17c564b9a3e6e53f297043daaff8d1dcd7f9cdcc0cdd4379201fffbe2',
    ),
    (
        '4926369ea0d935e43d3ea458a87fdad3fca15857',
        412,
        104,
        '5de5ef0399aefda04b862da5385cbad528831dbbb2ffc288dfee817758060ddf',
    ),
    (
        'e69ea0f9d01b689867df58dee1f27207d4ca778a',
        603,
        182,
        '6a42f451644b6407f5f9dd9219ae5e0eaae49ea26979342ccb579918ca54cd02',
    ),
)
EXPORT = """
import json, sys
from pathlib import Path
sys.path.insert(0,str(Path.cwd()))
from verification.system_contracts import cases
print(json.dumps(list(cases()),ensure_ascii=True,separators=(',',':')))
"""


def archived(revision, expected, admitted, digest):
    env = dict(os.environ, GIT_NO_LAZY_FETCH='1', GIT_ALLOW_PROTOCOL='file', GIT_TERMINAL_PROMPT='0')
    with tempfile.TemporaryDirectory() as work:
        data = subprocess.check_output(
            ['git', '--no-replace-objects', 'archive', revision], cwd=ROOT, env=env, timeout=90
        )
        subprocess.run(['tar', '-xf', '-'], cwd=work, input=data, env=env, check=True, timeout=90)
        # -I drops inherited PYTHONPATH and user site packages. Resolve the
        # archived generator from its own tree, then check using today's compiler.
        raw = subprocess.check_output(
            [sys.executable, '-I', '-B', '-c', EXPORT], cwd=work, env=env, timeout=90
        )
    require(hashlib.sha256(raw.removesuffix(b'\n')).hexdigest() == digest, 'different archived suite')
    rows = [tuple(row) for row in json.loads(raw)]
    require(len(rows) == expected and sum(want == 'OK' for _, want in rows) == admitted, 'changed totals')
    return rows


def main():
    modern = Counter(cases())
    seen = {}
    for version in VERSIONS:
        rows = archived(*version)
        extra = Counter(rows) - modern
        require(
            all(source.startswith('const TRIES: u32 = 4;') for source, _ in extra),
            'unexplained historical case outside the current system suite',
        )
        corpus = Corpus()
        for source, want in rows:
            require(seen.setdefault(source, want) == want, 'conflicting historic expectations')
            corpus.add(source)
            require(
                corpus.cases[-1][2].split()[0] == want, f'{version[0]}: unexpected status for {source[:64]}'
            )
        print(
            f'PASS {version[0]}: original {len(rows)}, including {extra.total()} historical retry sources',
            flush=True,
        )
        for profile in ('debug', 'release'):
            corpus.compare(OUT / profile / 'examples/check_corpus')
    print(
        f'PASS {sum(v[1] for v in VERSIONS)} original program/decision pairs, {len(seen)} different sources'
    )
    print('exit 0')


if __name__ == '__main__':
    main()
