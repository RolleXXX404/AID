"""Verify the exact Git index coverage of SHA256SUMS, or rebuild it from staged blobs."""

from __future__ import annotations

import argparse
from hashlib import file_digest, sha256
import os
from pathlib import Path
import subprocess
import sys
from tempfile import NamedTemporaryFile, TemporaryFile

ROOT = Path(__file__).resolve().parents[1]
NAME = b'SHA256SUMS'


def index(root):
    listing = subprocess.check_output(['git', 'ls-files', '--stage', '-z'], cwd=root)
    result = {}
    for entry in listing.split(b'\0'):
        if not entry:
            continue
        meta, name = entry.split(b'\t', 1)
        mode, digest, stage = meta.split()
        if stage != b'0' or name in result:
            raise ValueError(f'unmerged path {os.fsdecode(name)!r}')
        if mode not in (b'100644', b'100755'):
            raise ValueError(f'expected a regular tracked file: {os.fsdecode(name)!r}')
        if any(c in name for c in (b'\r', b'\n', b'\\')):
            raise ValueError(f'unsupported checksum filename {os.fsdecode(name)!r}')
        result[name] = digest
    if not result.keys() - {NAME}:
        raise ValueError('empty Git index')
    return result


def blob_hashes(root, files):
    # Feed only object IDs from Git, never revision expressions from user
    # paths. A single batch also handles partial staging and arbitrary spaces.
    with TemporaryFile() as batch:
        for _, oid in files:
            batch.write(oid + b'\n')
        batch.seek(0)
        with subprocess.Popen(
            ['git', '--no-replace-objects', 'cat-file', '--batch'],
            cwd=root,
            stdin=batch,
            stdout=subprocess.PIPE,
        ) as process:
            for name, oid in files:
                header = process.stdout.readline().split()
                if len(header) != 3 or header[:2] != [oid, b'blob']:
                    raise ValueError(f'missing Git blob for {os.fsdecode(name)!r}')
                size = int(header[2])
                digest = sha256()
                while size:
                    chunk = process.stdout.read(min(size, 1 << 20))
                    if not chunk:
                        raise ValueError('incomplete blob in the Git batch')
                    size -= len(chunk)
                    digest.update(chunk)
                if process.stdout.read(1) != b'\n':
                    raise ValueError('invalid Git object delimiter')
                yield name, digest.hexdigest().encode('ascii')
            if process.stdout.read(1) or process.wait() != 0:
                raise ValueError('incomplete or unexpected Git output')


def manifest(root, *, write=False, staged=False):
    listing = index(root)
    if not write and NAME not in listing:
        raise ValueError('SHA256SUMS is not tracked')
    checksums = dict(blob_hashes(root, sorted(listing.items())))
    recorded = checksums.pop(NAME, None)
    expected = b''.join(digest + b'  ' + name + b'\n' for name, digest in checksums.items())
    path = root / os.fsdecode(NAME)
    if write:
        if path.is_symlink() or path.exists() and not path.is_file():
            raise ValueError('SHA256SUMS must be a regular file')
        temp = NamedTemporaryFile(dir=root, delete=False)
        temporary = Path(temp.name)
        try:
            with temp:
                temp.write(expected)
                temp.flush()
                os.fchmod(temp.fileno(), 0o644)
            temporary.replace(path)
        finally:
            temporary.unlink(missing_ok=True)
    else:
        if recorded != sha256(expected).hexdigest().encode('ascii'):
            raise ValueError(
                'SHA256SUMS does not match the index. Run python3 -B tools/manifest.py --write and git add SHA256SUMS'
            )
        if not staged:
            if path.is_symlink() or path.read_bytes() != expected:
                raise ValueError('working SHA256SUMS differs from the index')
            # Git filters and executable bits do not appear in the ledger.
            # Check both Git's view and the actual bytes delivered to the user.
            unstaged = subprocess.check_output(
                ['git', 'diff', '--no-ext-diff', '--name-only', '-z', '--', '.'], cwd=root
            )
            if unstaged:
                first = os.fsdecode(unstaged.split(b'\0', 1)[0])
                raise ValueError(
                    f'working tree differs from the index: {first!r}. Use --staged to check only staged files'
                )
            for name, digest in checksums.items():
                p = root / os.fsdecode(name)
                if p.is_symlink() or not p.is_file():
                    raise ValueError(f'expected a regular checkout file: {p.relative_to(root)}')
                with p.open('rb') as f:
                    actual = file_digest(f, 'sha256')
                if actual.hexdigest().encode('ascii') != digest:
                    raise ValueError(f'working file differs: {p.relative_to(root)}')
    return len(checksums)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        '--write', action='store_true', help='write staged checksums atomically without staging them'
    )
    mode.add_argument('--staged', action='store_true', help='check only the index, allowing unstaged edits')
    args = parser.parse_args()
    try:
        count = manifest(ROOT, write=args.write, staged=args.staged)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f'STOP: {error}', file=sys.stderr)
        return 1
    if args.write:
        print(f'Wrote SHA256SUMS for {count} staged files. Review and git add SHA256SUMS.')
    else:
        print(
            f'PASS SHA256SUMS: {count} tracked files, Git index'
            + ('' if args.staged else ' and working tree')
        )
    return 0


if __name__ == '__main__':
    sys.exit(main())
