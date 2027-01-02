"""Export one validated scalar array from a complete interpreter run."""

from hashlib import sha256
import os
from pathlib import Path
import struct

from abi import word_type
import floatmath as fm
from model import run
import signedmath as sm


def encode(ty, values):
    """Keep AID word sizes and byte order independent of the Python host."""
    fmt = 'I' if ty.width == 32 else 'Q'
    scalar = struct.Struct('<' + (fmt.lower() if sm.signed(ty.domain) else fmt))
    data = bytearray(scalar.size * ty.size)
    if len(values) != ty.size:
        raise ValueError('inconsistent output extent')
    real = fm.real(ty.domain)
    for i, value in enumerate(values):
        scalar.pack_into(data, i * scalar.size, fm.pack(value, ty.width) if real else value)
    return data


def save(module, name, args, key, path: Path):
    """Return a short receipt. Only the binary words go to the requested file."""
    proc = module.exports.get(name)
    if proc is None:
        raise ValueError(f'no procedure {name!r}')
    ty = next((ty for n, ty in proc.params if n.s == key), None)
    if ty is None or not ty.writable or ty.record or ty.width not in (32, 64):
        raise ValueError('--dump-buffer needs a writable numeric buffer or view')
    result = run(module, name, args, collect_events=False)
    values = result['objects']
    for member in key.split('.'):
        values = values[member]
    data = encode(ty, values)
    with open(path, 'xb', opener=lambda name, flags: os.open(name, flags, 0o600)) as output:
        output.write(data)
    report = {k: v for k, v in result.items() if k not in ('objects', 'slots', 'receipts')}
    report['buffer'] = {
        'name': key,
        'element': word_type(ty.width, ty.domain),
        'count': ty.size,
        'byte_order': 'little',
        'bytes': len(data),
        'sha256': sha256(data).hexdigest(),
    }
    return report
