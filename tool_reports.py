"""Strict local JSON inputs and new reports for deterministic AID tools."""

import json
import math
import os
from pathlib import Path
import sys


def verify_source(raw, rust, sums=()):
    from check import compile_source
    from sumsq import require_sumsq

    text = raw.decode('utf-8')
    module = compile_source(text)
    if sums:
        require_sumsq(module, sums)
    if rust:
        from verification.frontend import RUST, checked_ir

        if not RUST.is_file():
            raise ValueError('build the Rust frontend with cargo build --release --bin aidc-rs')
        checked_ir(text, module, True, require_sumsq=sums)
    return module


def public_procedure(module, name):
    """Resolve external spellings only. Do not expose private or mangled definitions."""
    if type(name) is not str or not name:
        raise ValueError('expected a public procedure name')
    key = module.resolve(name)
    if key not in module.exports or not module.visible(key) or module.source_name(key) != name:
        raise ValueError(f'expected a public procedure {name!r}')
    return module.exports[key]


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

    def number(token):
        x = float(token)
        if not math.isfinite(x):
            reject(token)
        return x

    return json.loads(
        raw.decode('utf-8'), object_pairs_hook=pairs, parse_constant=reject, parse_float=number
    )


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
