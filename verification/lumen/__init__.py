"""Read the optional Lumen case by digest. Never execute its bundled binaries."""

from hashlib import sha256
import json
from math import ceil
from statistics import median

from objectinfo import require
from verification.proof_cases import reader

MANIFEST = '59b65693daa25e85aef8764e9655f4e18e5520daede6dd9b0bbb36869f1f2030'
CORE = '23f58dc7bab433789ab8364e723eaa1bc5b9d025'
PIN = '68028edb414d45dd002583c9aad9dcb1bb92e7b7'


def case(root):
    read = reader(root, MANIFEST)
    meta = json.loads(read('versions.json'))
    require(meta['compiler_commit'] == PIN and meta['core_commit'] == CORE, 'unexpected case revision')
    return read


def digest(data):
    return sha256(data).hexdigest()


def stats(values):
    return dict(median=median(values), p95=sorted(values)[ceil(0.95 * len(values)) - 1])


def output(path, *roots):
    if path:
        require(not path.exists() and not path.is_symlink(), 'choose a new output')
        for root in roots:
            require(not path.resolve().is_relative_to(root.resolve()), 'write outside the input directory')


def report(path, **data):
    if path:
        with path.open('x', encoding='utf-8') as file:
            json.dump(dict(manifest=MANIFEST, **data), file, indent=2)
            file.write('\n')
