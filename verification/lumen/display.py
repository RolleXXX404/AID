"""Replay a Lumen capture with the real local AID Core ABI and a checked packet object."""

import argparse
from collections import Counter
import json
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

from bundle import generate
from check import compile_with_proofs
from objectinfo import require
from verification.aid_core import snapshot
from verification.frontend import checked_ir
from verification.lumen import CORE, case, digest
from verification.native import native_target

WIDTH, HEIGHT = 320, 240
SIZE = 4 * WIDTH * HEIGHT


def compose(read):
    """Independent fixed-point RGB reference from the two public layers."""
    back, top = (read(f'examples/{name}.u32', binary=True) for name in ('back', 'top'))
    require(len(back) == len(top) == SIZE, 'unexpected layer size')
    dest = bytearray(SIZE)
    for i in range(0, SIZE, 4):
        alpha = top[i + 3]
        weight = alpha + int(alpha >= 128)
        for j in range(i, i + 3):
            dest[j] = (top[j] * weight + back[j] * (256 - weight)) // 256
    return bytes(dest)


def packets(data):
    pos = 0
    while pos < len(data):
        require(pos + 2 <= len(data), 'truncated length')
        size = struct.unpack_from('<H', data, pos)[0]
        pos += 2
        require(0 < size <= 4096 and pos + size <= len(data), 'invalid length')
        yield data[pos : pos + size]
        pos += size


def replay(data):
    """Apply rows, independently of the per-pixel Rust host adapter."""
    out = bytearray(SIZE)
    counts = Counter()
    for msg in packets(data):
        require(not counts[3], 'command after present')
        op = msg[0]
        counts[op] += 1
        if msg == b'\x03':
            continue
        require(op in (1, 2) and len(msg) >= 9, 'invalid draw')
        x, y, w, h = struct.unpack_from('<HHHH', msg, 1)
        require(w and h and x + w <= WIDTH and y + h <= HEIGHT, 'invalid rectangle')
        payload = msg[9:]
        require(len(payload) == (4 if op == 1 else 4 * w * h), 'invalid pixels')
        for row in range(h):
            strip = payload * w if op == 1 else payload[4 * w * row : 4 * w * (row + 1)]
            start = 4 * ((row + y) * WIDTH + x)
            out[start : start + 4 * w] = strip
    require(counts[3] == 1, 'missing present')
    return bytes(out), counts


def link(read, repository, work):
    core = snapshot(repository, work, revision=CORE)
    for name, want in json.loads(read('versions.json'))['core_files'].items():
        require(digest((core / name).read_bytes()) == want, 'ABI or display service changed')
    rust = ['rustc', '--edition=2024', '-Dwarnings', '-O']
    lib = work / 'libaid_abi.rlib'
    subprocess.run(
        [*rust, '--crate-name', 'aid_abi', '--crate-type=rlib', core / 'abi/src/lib.rs', '-o', lib],
        check=True,
        timeout=90,
        cwd=work,
    )
    source = read('aid/packet.aid')
    target = native_target()
    mod, proofs = compile_with_proofs(source, target, loops='auto')
    raw = checked_ir(source, mod, True)
    files, rep = generate(mod, source.encode(), 3, True)
    require(raw.encode() == files['raw.ll'] and not rep['undefined_symbols'], 'unexpected packet object')
    require(sum(p.conditions for p in proofs) == 21, 'unexpected packet contracts')
    for ext in ('rs', 'o'):
        (work / f'packet.{ext}').write_bytes(files['module.' + ext])
    (work / 'display.rs').write_bytes(Path(__file__).with_suffix('.rs').read_bytes())
    subprocess.run(
        [
            *rust,
            'display.rs',
            '--extern',
            'aid_abi=libaid_abi.rlib',
            '-C',
            'link-arg=packet.o',
            '-o',
            'decode',
        ],
        check=True,
        cwd=work,
        timeout=90,
    )
    print(
        f'PASS local {target} packet O3 auto, 21 clauses, identical IR, packet.o {digest(files["module.o"])}'
    )
    return work / 'decode'


def malformed(data):
    # The outer LE16 length is a capture feature. The Core parser gets the
    # individual messages without this prefix.
    yield b''
    yield data[:-1]
    yield data[:-3]
    yield data + data[-3:]
    yield b'\x00\x00' + data
    for msg in packets(data):
        if msg != b'\x03':
            yield struct.pack('<H', len(msg) - 1) + msg[:-1] + data[-3:]
    for offset, value in [(1, 320), (3, 240), (5, 0), (7, 0), (1, 65535), (3, 65535)]:
        bad = bytearray(data)
        struct.pack_into('<H', bad, 2 + offset, value)
        yield bytes(bad)


def verify(read, repository, work):
    source = read('examples/sample.lmn', binary=True)
    pixels, counts = replay(source)
    require(counts == {1: 7, 2: 99, 3: 1} and pixels == compose(read), 'unexpected public composition')
    exe = link(read, repository, work)
    probes = subprocess.check_output([exe, '--probes'], text=True, timeout=60)
    accepted, rejected = map(int, probes.split())
    require(accepted + rejected == 470913 and min(accepted, rejected) > 0, 'incomplete boundary scan')
    print(f'PASS display::parse vs packet_size, {accepted} accepted, {rejected} rejected, region roundtrip')
    result = subprocess.check_output([exe], input=source, timeout=30)
    require(result == pixels, 'Core and reference differ')
    print(f'PASS {len(source)} captured bytes, 7 FILL 99 BLIT 1 PRESENT, {len(result)} equal bytes')
    print(f'frame SHA256 {digest(result)}')
    n = 0
    for data in malformed(source):
        try:
            replay(data)
        except ValueError:
            pass
        else:
            raise ValueError('independent decoder accepted invalid frame')
        bad = subprocess.run([exe], input=data, capture_output=True, timeout=15)
        require(bad.returncode == 2 and not bad.stdout and not bad.stderr, 'expected frame rejection')
        n += 1
    # Pixel content is outside both syntactic parsers' responsibilities.
    changed = bytearray(source)
    changed[11] ^= 1
    modified, _ = replay(changed)
    require(
        modified != pixels and subprocess.check_output([exe], input=changed, timeout=30) == modified,
        'payload control did not change the decoded image',
    )
    print(f'PASS {n} invalid frames rejected by both decoders and one visible data mutation')
    print('exit 0')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lumen', type=Path)
    parser.add_argument('--aid-core', required=True, type=Path, help='local Git copy containing 23f58dc')
    args = parser.parse_args()
    with TemporaryDirectory(prefix='aid-display-') as tmp:
        verify(case(args.lumen), args.aid_core, Path(tmp))


if __name__ == '__main__':
    main()
