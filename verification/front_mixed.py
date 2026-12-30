"""Replay a pinned f32 Front checkpoint with single, mixed and double precision sums."""

import argparse
import ctypes
from itertools import permutations
from math import ceil
from statistics import median
from time import perf_counter_ns
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

from abi import describe, interface
from abi_peer import compare
from aidllvm import TARGETS, emit
from bundle import generate
from check import compile_source
from model import run
from objectinfo import require
from postcheck import group_claims
from syntax import AidError
from verification.blocks import SELECTORS, checked, front_model, templates, test_driver
from verification.frontend import RUST
from verification.native import native_target

CHECKPOINT = 'e89a2b6e7e06c84dd20bb6d01f53c4789fe982934f5bca1df90a424e4026ed2e'
FIELDS = ('rho', 'mx', 'my', 'energy', 'dye')
WIDTH, HEIGHT, BORDER = 240, 120, 2
PITCH = WIDTH + BORDER * 2


def integration(source, storage, accumulator):
    def item(name):
        start = source.index(name + '(' if name.startswith('proc ') else name + ' {')
        return source[start : source.index('\n}', start) + 2] + '\n'

    header = (SELECTORS / f'f{storage}.aid').read_text('ascii')
    totals = item('record Totals')
    require(totals.count('Real') == 10, 'wrong accumulator shape')
    body = item('proc integrate')
    if storage != accumulator:
        for field in FIELDS:
            read = f'row[i].{field}'
            require(body.count(read) == 1, 'unexpected load')
            body = body.replace(read, f'f{accumulator}({read})')
    return header + item('record Cell') + totals.replace('Real', f'f{accumulator}') + body


def check_layout(module, storage, accumulator):
    info = describe(module)
    row, count, out = info['procedures'][0]['arguments']
    require(row['count'] == 6 and not row['writable'] and out['writable'], 'wrong ownership')
    require(count['type'] == 'u32', 'wrong active count')
    require(row['bytes'] == 54 * storage // 8 and out['bytes'] == 10 * accumulator // 8, 'bad lengths')
    for record, width in [('Cell', storage), ('Totals', accumulator)]:
        layout = next(entry for entry in info['records'] if entry['name'] == record)
        for index, field in enumerate(layout['fields']):
            require(field['type'] == f'f{width}' and field['offset'] == index * width // 8, 'wrong field')


def negative(text, mixed, single):
    # A wider accumulator needs its own ABI and explicit conversions.
    try:
        compare(mixed, interface(single))
    except ValueError as ex:
        require('logical ABI mismatch' in str(ex), f'unexpected mismatch {ex}')
    else:
        raise ValueError('40-byte accumulator accepted as 80 bytes')
    bad = text.replace('f64(row[i].rho)', 'row[i].rho')
    try:
        compile_source(bad)
    except AidError as ex:
        require(ex.code == 'E55', f'unexpected rejection {ex}')
    else:
        raise ValueError('implicit widening accepted')
    result = subprocess.run(
        [RUST, 'check', '-', '--diagnostic-format=json'],
        input=bad.encode(),
        capture_output=True,
        timeout=30,
    )
    require(
        result.returncode != 0 and not result.stdout and json.loads(result.stderr)['code'] == 'E55',
        'missing Rust E55',
    )
    print('PASS ABI mismatch on old totals, implicit widening E55 in both front ends', flush=True)

    # A wider accumulator alone does not guarantee exact sums. Both values
    # are representable f32 inputs, but their sum is halfway between f64s.
    proc = mixed.procs['integrate']
    cell = {f.name.s: 0.0 for f in proc.params[0][1].record.fields}
    out = {f.name.s: 0.0 for f in proc.params[-1][1].record.fields}
    rows = [dict(cell, rho=float(2**53)), dict(cell, rho=1.0), *[cell.copy() for _ in range(4)]]
    answer = run(mixed, 'integrate', [rows, 2, out])
    totals = answer['objects']['t']
    require(answer['result'] == 0 and totals['mass'] == 2**53 and totals['cm'] == -1, 'bad tie')
    print('PASS model control: 2^53 + 1 rounds to 2^53, correction -1', flush=True)


class NativeGrid:
    """Compile the C caller against this version of the generated ABI."""

    def __init__(self, folder, module, ir, checkpoint):
        binary = folder / 'integrate.o'
        binary.write_bytes(emit(ir, native_target(), 'obj', 3))
        (folder / 'numbers.h').write_text(interface(module, 'target-c'), encoding='ascii')
        library = folder / 'integrate.so'
        subprocess.run(
            [
                'cc',
                '-std=c11',
                '-O3',
                '-Wall',
                '-Wextra',
                '-Werror',
                '-fPIC',
                '-shared',
                '-Wl,-Bsymbolic',
                '-I',
                folder,
                Path(__file__).with_suffix('.c'),
                binary,
                '-o',
                library,
            ],
            check=True,
            timeout=30,
        )
        self.lib = ctypes.CDLL(str(library))
        for fn in (self.lib.load_grid, self.lib.check_grid, self.lib.sum_grid):
            fn.argtypes = [ctypes.c_void_p, ctypes.c_size_t]
            fn.restype = ctypes.c_int
        self.checkpoint = checkpoint
        require(self.lib.load_grid(checkpoint, len(checkpoint)) == 0, 'native grid shape mismatch')

    def check(self, expected, repetitions):
        output = ctypes.create_string_buffer(len(expected) * repetitions)
        run = self.lib.sum_grid
        size = len(output)
        start = perf_counter_ns()
        status = run(output, size)
        elapsed = perf_counter_ns() - start
        require(status == 0 and output.raw == expected * repetitions, 'native and Wasm disagree')
        require(self.lib.check_grid(self.checkpoint, len(self.checkpoint)) == 0, 'native modified its loan')
        return elapsed


def measure(clients, sums):
    # All six call orders occur equally often. Each bundle averages 32 scans.
    series = {key: [] for key in clients}
    orders = list(permutations(clients))
    for cycle in range(9):
        for order in orders:
            for key in order:
                elapsed = clients[key].check(sums[key], 32)
                if cycle:
                    series[key].append(elapsed / 32_000)
    for (a, b), times in series.items():
        p95 = sorted(times)[ceil(len(times) * 0.95) - 1]
        print(
            f'f{a}->f{b} us per 28,800 cells median={median(times):.3f} p95={p95:.3f}',
            'samples',
            ','.join(f'{v:.3f}' for v in times),
            flush=True,
        )


def wasm(folder, module, text, checkpoint):
    with group_claims(8):
        files, _ = generate(module, text.encode(), 3, False, loops='keep', wasm_export=('integrate',))
    for name in ('module.wasm', 'module.mjs'):
        (folder / name).write_bytes(files[name])
    return subprocess.check_output(
        ['node', Path(__file__).with_suffix('.mjs'), folder], input=checkpoint, timeout=45
    )


def replay(folder, template, storage, accumulator, checkpoint):
    text = integration(template, storage, accumulator)
    module, ir, proofs = checked(text, native_target(), 'keep')
    check_layout(module, storage, accumulator)
    front_model(module)
    require(len(proofs) == 1 and proofs[0].conditions == 3, 'missing failure contract')
    client = NativeGrid(folder, module, ir, checkpoint)
    guest, _, _ = checked(text, 'wasm32', 'keep')
    compare(guest, interface(module))
    actual = wasm(folder, guest, text, checkpoint)
    require(len(actual) == 10 * accumulator // 8, 'wrong output width')
    client.check(actual, 1)
    print(
        f'PASS f{storage} -> f{accumulator} native and Wasm equal, {WIDTH * HEIGHT // 6} blocks, '
        f'{len(checkpoint)} bytes, totals {len(actual)} bytes {sha256(actual).hexdigest()}',
        flush=True,
    )
    return module, actual, client


def exact_totals(grid):
    # Each input is a dyadic rational. With a common denominator D, the sum
    # of absolute scaled numerators bounds every intermediate partial sum.
    # f32 exponents, even after 28,800 additions, are well within f64 range.
    columns = [[] for _ in FIELDS]
    for y in range(BORDER, HEIGHT + BORDER):
        for x in range(BORDER, WIDTH + BORDER):
            row = struct.unpack_from('<9f', grid, (PITCH * y + x) * 36)
            for i, index in enumerate((0, 5, 6, 7, 8)):
                columns[i].append(row[index].as_integer_ratio())
    for column in columns:
        denominator = max(d for _, d in column)
        scaled = [n * (denominator // d) for n, d in column]
        bits = sum(map(abs, scaled)).bit_length()
        require(bits <= 53, 'insufficient evidence for exact accumulation on this input')
        yield Fraction(sum(scaled), denominator), denominator.bit_length() - 1, bits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('front', type=Path)
    parser.add_argument('--benchmark', action='store_true', help='also time three native scans')
    args = parser.parse_args()
    grid = (args.front / 'build/start.bin').read_bytes()
    require(
        len(grid) == PITCH * (HEIGHT + 2 * BORDER) * 36 and sha256(grid).hexdigest() == CHECKPOINT,
        'unexpected Front checkpoint',
    )
    print('Front checkpoint SHA256', CHECKPOINT, flush=True)
    wide = b''.join(struct.pack('<d', x) for (x,) in struct.iter_unpack('<f', grid))
    template = templates(args.front)[2]
    sums = {}
    modules = {}
    clients = {}
    with TemporaryDirectory() as work:
        for a, b in [(32, 32), (32, 64), (64, 64)]:
            folder = Path(work) / f'f{a}-f{b}'
            folder.mkdir()
            modules[a, b], sums[a, b], clients[a, b] = replay(
                folder, template, a, b, grid if a == 32 else wide
            )
        require(sums[32, 64] == sums[64, 64], 'explicit widening changed outputs')
        single = struct.unpack('<10f', sums[32, 32])
        mixed = struct.unpack('<10d', sums[32, 64])
        require(all(c == 0 for c in mixed[5:]), 'unexpected compensation residue')
        for name, old, updated, (exact, shift, bits) in zip(
            FIELDS, single[:5], mixed[:5], exact_totals(grid), strict=True
        ):
            first = abs(exact - Fraction.from_float(old))
            second = abs(exact - Fraction.from_float(updated))
            require(first > 0 and second == 0, 'unexpected sum error for this checkpoint')
            print(
                f'{name} unit=2^-{shift} bound_bits={bits} sum={exact} '
                f'absolute errors f32={float(first):.12g} mixed={float(second):.12g}',
                flush=True,
            )
        text = integration(template, 32, 64)
        negative(text, modules[32, 64], modules[32, 32])
        if args.benchmark:
            measure(clients, sums)
        for target in TARGETS:
            module, ir, _ = checked(text, target, 'keep')
            compare(module, interface(modules[32, 64]))
            require(ir.count('fpext float') == 5 and 'fptrunc' not in ir, 'unexpected conversion count')
            test_driver(Path(work), module, ir, '#define FRONT\ntypedef double Real;\n', range(4))


if __name__ == '__main__':
    main()
