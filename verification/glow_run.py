"""Replay Glow through the public CLI and compare every output byte with 853f949."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

from objectinfo import require
from verification.frontend import ROOT

SHORE = 'f725a6583578d4d7275e4442686fe5b0d9af4882dfeadde0680f6b98133686d6'
FRAMES = {
    0: (
        'de70b238803ee7b1d679981bb8a2fa1371f85e9fbe4680a6671b811c3fc38bb1',
        '7f0cd1643c52791e2164086a01cfb60edb75e209dd69c248941866a190d50968',
    ),
    256: (
        '680192db7982dc3389327155ca1578adaa064720dc5506e996b40feb1523f89d',
        '1b654961ed3772ee3f0ec8589872594ecae6ef3aabe8cbdfe79caf55fce06ca6',
    ),
    257: (
        '74f4a2c7ef036d0cf6d9ffdc5dd7f6424b0a865775051320f961d0418ff26b82',
        '0d48f25a24138ce84b7a916edb481b2f67b343b84c24eace0e01faaa098d4c34',
    ),
}
COUNT = 384 * 216


def frame(folder, source, dusk, trace):
    inputs = json.dumps([[42] * COUNT, 0, 0, dusk], separators=(',', ':')).encode()
    path = folder / f'{dusk}.json'
    path.write_bytes(inputs)
    binary = folder / f'{dusk}.bin'
    tag = '-' if dusk == 256 else str(path)
    base = [sys.executable, '-B', ROOT / 'aid', 'run', source, '--proc', 'render', '--args-file', tag]
    stream = inputs if tag == '-' else b''
    t = perf_counter()
    raw = subprocess.check_output([*base, '--dump-buffer', 'img', '-o', binary], input=stream, timeout=600)
    elapsed = perf_counter() - t
    metadata = json.loads(raw)
    value = binary.read_bytes()
    frame_hash, report_hash = FRAMES[dusk]
    require(len(value) == COUNT * 4 and sha256(value).hexdigest() == frame_hash, 'wrong pixels')
    expected = dict(
        result=int(dusk > 256),
        buffer=dict(
            name='img', count=COUNT, element='u32', byte_order='little', bytes=COUNT * 4, sha256=frame_hash
        ),
    )
    require(metadata == expected, 'invalid buffer receipt')
    if dusk > 256:
        require(value == struct.pack('<I', 42) * COUNT, 'failure path modified the buffer')
    report = dict(dusk=dusk, args_bytes=len(inputs), binary_s=round(elapsed, 4), **metadata)
    if trace:
        t = perf_counter()
        data = subprocess.check_output(base, input=stream, timeout=600)
        seconds = perf_counter() - t
        require(sha256(data).hexdigest() == report_hash, 'full interpreter trace differs from 853f949')
        full = json.loads(data)
        require(
            full['result'] == metadata['result']
            and struct.pack(f'<{COUNT}I', *full['objects']['img']) == value,
            'trace mode and binary output disagree',
        )
        report.update(
            trace_bytes=len(data),
            trace_sha256=report_hash,
            events=len(full['events']),
            trace_s=round(seconds, 4),
        )
    print(json.dumps(report), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('glow', type=Path)
    parser.add_argument(
        '--trace', action='store_true', help='also compare the complete JSON and every event'
    )
    options = parser.parse_args()
    raw = (options.glow / 'shore.aid').read_bytes()
    require(sha256(raw).hexdigest() == SHORE, 'expected the pinned Glow shore.aid')
    with TemporaryDirectory() as work:
        folder = Path(work)
        source = folder / 'shore.aid'
        source.write_bytes(raw)
        for dusk in (257, 0, 256):
            frame(folder, source, dusk, options.trace)


if __name__ == '__main__':
    main()
