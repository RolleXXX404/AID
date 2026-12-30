"""Strict local JSON inputs and new reports for deterministic AID tools."""

import json
import os
from pathlib import Path
import sys


def parse(raw):
    def pairs(items):
        result = {}
        for name, value in items:
            if name in result:
                raise ValueError(f'duplicate JSON key {name!r}')
            result[name] = value
        return result

    def reject(value):
        raise ValueError(f'not a finite JSON number: {value}')

    return json.loads(raw.decode('utf-8'), object_pairs_hook=pairs, parse_constant=reject)


def same(left, right):
    # json.dumps retains the distinction between true, 1 and 1.0, unlike
    # comparisons of native Python containers. Preserve the sign of zero.
    def encode(value):
        return json.dumps(value, sort_keys=True, allow_nan=False, separators=(',', ':'))

    return encode(left) == encode(right)


def publish(value, path: Path | None):
    data = (json.dumps(value, ensure_ascii=False, allow_nan=False, indent=2) + '\n').encode('utf-8')
    if path is None:
        sys.stdout.buffer.write(data)
    else:
        with open(path, 'xb', opener=lambda name, flags: os.open(name, flags, 0o600)) as stream:
            stream.write(data)
