"""Independent rational enclosures, then bitwise C11/Node/QEMU replay."""

import argparse
from fractions import Fraction as Q
from hashlib import sha256
import math
from pathlib import Path
from random import Random
import re
import struct
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import TARGETS, emit_bundle
from audit import closed
from check import compile_source, compile_with_proofs
from model import run
from objectinfo import inspect_wasm, require
from verification.arithmetic.angle_proof import LIMITS, RADIUS, certify, source
from verification.c11 import exercise
from verification.frontend import checked_ir
from verification.native import native_target


def enclosure(x, sine):
    """Sum exact terms until the next term bounds the remaining tail."""
    n = int(sine)
    term = x if sine else Q(1)
    total = Q(0)
    for _ in range(16):
        total += term
        term = -term * x * x / ((n + 1) * (n + 2))
        if abs(term) < Q(1, 10**30):
            return total, abs(term)
        n += 2
    raise ValueError('inconclusive angular reference')


def bits(value, w):
    return int.from_bytes(struct.pack('<f' if w == 32 else '<d', value), 'little')


def number(encoding, w):
    return struct.unpack('<f' if w == 32 else '<d', encoding.to_bytes(w // 8, 'little'))[0]


def samples(w):
    sign = 1 << (w - 1)
    unit = 1 << (23 if w == 32 else 52)
    inf = bits(math.inf, w)
    high = bits(float(RADIUS), w)
    values = {bits(i / 8192, w) for i in range(-1024, 1025)}
    for v in (
        0,
        1,
        unit - 1,
        unit,
        unit + 1,
        high - 1,
        high,
        high + 1,
        inf - 1,
        inf,
        inf + 1,
        inf + unit // 2 + 111,
    ):
        values.update((v, v + sign))
    rng = Random(62550 + w)
    values.update(rng.randrange(high + 1) + sign * rng.getrandbits(1) for _ in range(256))
    values.update(bits(rng.uniform(-0.125, 0.125), w) for _ in range(256))
    values.update(rng.getrandbits(w) for _ in range(128))
    return sorted(values)


def table(m, w):
    rows = []
    count = 0
    worst = [Q(0), Q(0)]
    for raw in samples(w):
        x = number(raw, w)
        ok = math.isfinite(x) and abs(x) <= 0.125
        result = run(m, 'sincos_small', [f'0x{raw:0{w // 4}x}', {'sine': -17.0, 'cosine': 23.0}])
        require(result['result'] == int(not ok), 'different domain')
        a, b = [result['objects']['out'][field] for field in ('sine', 'cosine')]
        if ok:
            require(
                result['events'] == [['store', 'out', 'sine'], ['store', 'out', 'cosine']],
                'unexpected effect',
            )
            for i, v in enumerate((a, b)):
                ref, tail = enclosure(Q.from_float(x), i == 0)
                deviation = abs(ref - Q.from_float(v)) + tail
                require(
                    deviation < LIMITS[w][('sin_small', 'cos_small')[i]], 'reference interval misses bound'
                )
                worst[i] = max(worst[i], deviation)
            if x == 0:
                require(bits(a, w) == raw and b == 1, 'wrong zero sign')
            count += 1
        else:
            require(not result['events'] and a == -17 and b == 23, 'changed rejected buffer')
        fields = ','.join(f'0x{k:x}ULL' for k in (raw, bits(a, w), bits(b, w)))
        rows.append('{' + fields + f',{int(not ok)}' + '},')
    text = f'typedef uint{w}_t Word;\ntypedef {"double" if w == 64 else "float"} Real;\n'
    text += 'struct Test {Word x,sine,cosine; unsigned status;};\nstatic const struct Test samples[]={\n'
    text += '\n'.join(rows) + '\n};\n'
    print(
        f'PASS model f{w} {count} accepted, {len(rows) - count} rejected, '
        f'sample upper bounds {float(worst[0]):.9e} {float(worst[1]):.9e} '
        f'table {sha256(text.encode()).hexdigest()}',
        flush=True,
    )
    return text


def run_width(w, targets):
    text = source(w)
    bare = re.sub(r'\s+(?:requires|ensures)\s*\[.*?\](?=\s*\{)', '', text, flags=re.S)
    require('requires [' not in bare and 'ensures [' not in bare and text != bare, 'claims still present')
    expected = None
    for target in targets:
        m, proofs = compile_with_proofs(text, target)
        certify(m, w)
        ir = checked_ir(text, m, True)
        stripped = checked_ir(bare, compile_source(bare, target), True)
        require(ir == stripped, 'the contracts changed the executable procedure')
        if expected is None:
            expected = table(m, w)
        counts = [p.query.count('(check-sat') for p in proofs]
        print(
            f'PASS {target} f{w} identical front ends, {sum(counts)} SMT requests '
            f'{sum(len(p.query) for p in proofs)} Python bytes',
            flush=True,
        )
        with TemporaryDirectory() as work:
            folder = Path(work)
            (folder / 'numbers.h').write_text(interface(m, 'target-c'), encoding='ascii')
            (folder / 'table.h').write_text(expected, encoding='ascii')
            for level in range(4):
                files = emit_bundle(ir, target, level)
                require(
                    files == emit_bundle(stripped, target, level), 'erasing contracts changed machine code'
                )
                obj = files['obj']
                if target != 'wasm32':
                    closed(obj, target=target, opt=level)
                else:
                    require(
                        [it['name'] for it in inspect_wasm(obj)['imports']] == ['__linear_memory'],
                        'external Wasm dependency',
                    )
                path = folder / 'numbers.o'
                path.write_bytes(obj)
                exercise(
                    folder,
                    target,
                    [path],
                    True,
                    native_target(),
                    driver=Path(__file__).with_suffix('.c'),
                    fp=True,
                )
                print(
                    f'PASS angles f{w} {target} O{level} {len(obj)} bytes {sha256(obj).hexdigest()}',
                    flush=True,
                )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target', choices=TARGETS)
    args = parser.parse_args()
    for width in (32, 64):
        run_width(width, [args.target] if args.target else TARGETS)


if __name__ == '__main__':
    main()
