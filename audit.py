"""Small strict ELF import check. Does not verify the linked image."""
from pathlib import Path
import tempfile
import subprocess


def imports(data):
    if data[:6] != b'\x7fELF\x02\x01':
        raise ValueError('expected a little-endian ELF64 object')
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / 'module.o'
        path.write_bytes(data)
        def nm(flag):
            proc = subprocess.run(['nm', flag, str(path)], capture_output=True, text=True)
            if proc.returncode or proc.stderr.strip():
                raise RuntimeError('nm could not examine the object: ' + proc.stderr)
            return proc.stdout.strip()
        if not nm('--defined-only'):
            raise RuntimeError('no definitions found')
        return nm('--undefined-only')


def closed(data):
    symbols = imports(data)
    if symbols:
        raise ValueError(f'unresolved symbols in object: {symbols}')
