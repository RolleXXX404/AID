"""Host controls for a verified copy of the external Strata release."""

from hashlib import sha256
import json

from objectinfo import require
from verification.proof_cases import reader

MANIFEST = '58598cb438e0d6c40b476f77e896559a3c836d3d2e4c57db0b9a341c7271d489'
TARGETS = ('aarch64', 'riscv64', 'x86_64', 'wasm32')


def case(root):
    return reader(root, MANIFEST)


def check_files(read, target, unit, files):
    """Compare local output against the hashes from the published O3 experiment."""
    expected = json.loads(read(f'reports/{target}/{unit}.json'))['files']
    for name, data in files.items():
        require(
            dict(sha256=sha256(data).hexdigest(), bytes=len(data)) == expected[name],
            f'{unit} on {target} differs for {name}',
        )
