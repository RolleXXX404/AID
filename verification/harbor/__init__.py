"""Local verification of the external Harbor snapshot and independent controls."""

from hashlib import sha256
from pathlib import Path

from objectinfo import require

MANIFEST = 'bd55d862643325e930c38252d2232a3ee55e7c2a19c34f1e3ed55d5c3ef700d2'


def read_case(folder: Path) -> dict[str, bytes]:
    """Check all bytes before running a test. Supplied binaries are data only."""
    root = folder.resolve()
    raw = (root / 'MANIFEST.sha256').read_bytes()
    require(sha256(raw).hexdigest() == MANIFEST, 'expected Harbor for AID e3d5337')
    files = {}
    for entry in raw.decode('utf-8').splitlines():
        digest, name = entry.split('  ', 1)
        p = root / name
        require(
            not p.is_symlink() and p.is_file() and p.resolve().is_relative_to(root), 'invalid case path'
        )
        data = p.read_bytes()
        require(name not in files and sha256(data).hexdigest() == digest, f'invalid case file {name}')
        files[name] = data
    require(len(files) == 168, 'incomplete case')
    return files
