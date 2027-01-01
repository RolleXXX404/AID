"""Exercise the local Front flux selector, including a deliberate wrong-mode control."""

from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
from math import ceil
from pathlib import Path
from statistics import median
import struct
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import TARGETS, emit
from check import compile_source
from objectinfo import elf_sections, functions, require
from verification.arithmetic.front import read
from verification.c11 import exercise
from verification.front_mixed import CHECKPOINT, WIDTH, HEIGHT, PITCH, BORDER
from verification.frontend import checked_ir
from verification.native import native_target
from verification.vector.checks import CFLAGS

DRIVER = Path(__file__).with_suffix('.c')
FACES = (WIDTH + 1) * HEIGHT + WIDTH * (HEIGHT + 1)
NAMES = ('face', 'face_direct', 'face_flag', 'face_choice', 'face_bad')


def variants(source):
    # Use the declarations and helpers from the pinned input. Isolate one
    # whole procedure; the solver and host do not make a claim about a grid step.
    prefix = source[: source.index('proc seed(')]
    body = source[source.index('proc face(') :]
    body = body[: body.index('\n}') + 2]
    first = body.index('let mut method = mode;')
    stop = body.index('if method == 2 {', first) + len('if method == 2 {')
    checks = 'star <= sl || star >= sr'
    full = f'mode == 2 || {checks}'
    selectors = (
        body[first:stop],
        f'if {full} {{',
        f'let fallback: bool = {full}; if fallback {{',
        f'let fallback = when(mode){{2 -> true;else -> {checks};}}; if fallback {{',
        f'if {checks} {{',
    )
    for name, test in zip(NAMES, selectors, strict=True):
        changed = body[:first] + test + body[stop:]
        yield prefix + changed.replace('proc face(', f'proc {name}(', 1) + '\n'


def grid_object(root, target, grid):
    # Link the checkpoint as target data in this test only. The client sees
    # the declared array of tightly packed records, including the two-cell halo.
    escaped = chr(92) + grid.hex(chr(92))
    ir = f'@grid = constant [{len(grid)} x i8] c"{escaped}", align 8\n'
    path = root / 'grid.o'
    path.write_bytes(emit(ir, target, 'obj', 0))
    return path


def prepare(root, target, source):
    declarations, modules = [], []
    for name, text in zip(NAMES, variants(source), strict=True):
        module = compile_source(text, target)
        raw = checked_ir(text, module, True)
        # Link distinct names. Separately compile the original exported name
        # so symbol labels and relocation strings cannot bias the comparison.
        original_name = text.replace(f'proc {name}(', 'proc face(', 1)
        canonical = (
            raw
            if name == 'face'
            else checked_ir(original_name, compile_source(original_name, target), True)
        )
        require(raw.replace(f'@{name}(', '@face(') == canonical, 'unexpected name dependence')
        modules.append((raw, canonical))
        header = interface(module, 'target-c')
        (decl,) = [line for line in header.splitlines() if line.startswith('extern uint32_t ')]
        if declarations:
            require(decl.replace(name + '(', 'face(') == declarations[0], 'changed face ABI')
        else:
            original = header
        declarations.append(decl)
    (root / 'faces.h').write_text(
        original.replace(declarations[0], '\n'.join(declarations)), encoding='ascii'
    )
    return modules


def timed(folder, objects, samples, width):
    binary = folder / 'timing'
    subprocess.run(
        [
            'cc',
            *CFLAGS,
            '-fno-fast-math',
            '-ffp-contract=off',
            '-I.',
            '-no-pie',
            '-DTIMING',
            f'-DSAMPLES={samples}',
            DRIVER,
            *objects,
            '-o',
            binary,
        ],
        cwd=folder,
        check=True,
        timeout=60,
    )
    data = subprocess.check_output([binary], cwd=folder, text=True, timeout=180).splitlines()
    require(
        len(data) == samples * 12 + 1 and 0 < int(data[0]) <= FACES,
        'wrong number of samples or mutant count',
    )
    print(f'f{width} negative control changed {data[0]}/{FACES} mode-2 faces', flush=True)
    table = {}
    for line in data[1:]:
        index, mode, which, ns = map(int, line.split())
        table[index, mode, which] = ns / FACES
    for mode in range(3):
        control = [table[j, mode, 0] for j in range(samples)]
        for which, name in enumerate(NAMES[:-1]):
            times = [table[j, mode, which] for j in range(samples)]
            ratio = median(a / b for a, b in zip(control, times, strict=True))
            print(
                f'f{width} mode {mode} {name} ns/face median {median(times):.3f} '
                f'p95 {sorted(times)[ceil(0.95 * samples) - 1]:.3f} paired ratio {ratio:.4f}',
                flush=True,
            )


def check(front, root, target, host, cross, samples, level_list):
    data = (front / 'build/start.bin').read_bytes()
    require(
        len(data) == PITCH * (HEIGHT + 2 * BORDER) * 36 and sha256(data).hexdigest() == CHECKPOINT,
        'wrong grid',
    )
    for width, src in [(32, 'build/f32.aid'), (64, 'src/gas.aid')]:
        source = read(front, src)
        grid = (
            data
            if width == 32
            else b''.join(struct.pack('<d', x) for (x,) in struct.iter_unpack('<f', data))
        )
        grid_file = grid_object(root, target, grid)
        modules = prepare(root, target, source)
        for level in level_list:
            objects = [grid_file]
            lengths = []
            canonical_objects = []
            for name, (ir, original_name) in zip(NAMES, modules, strict=True):
                blob = emit(ir, target, 'obj', level, no_builtins=True)
                canonical_objects.append(
                    blob if name == 'face' else emit(original_name, target, 'obj', level, no_builtins=True)
                )
                obj = root / (name + '.o')
                obj.write_bytes(blob)
                objects.append(obj)
                if target != 'wasm32':
                    (code,) = [
                        row[-1] for row in functions(blob, elf_sections(blob, target)) if row[0] == name
                    ]
                    lengths.append(len(code))
            require(canonical_objects[-1] != canonical_objects[0], 'mutant matches original bytes')
            identical = [
                f'{NAMES[i]}={NAMES[j]}'
                for i, j in combinations(range(len(NAMES) - 1), 2)
                if canonical_objects[i] == canonical_objects[j]
            ]
            exercise(root, target, objects, cross, host, driver=DRIVER, fp=True)
            print(
                f'PASS {target} f{width} O{level} {FACES * 3} face inputs, {len(NAMES)} versions'
                + (f', function bytes {lengths}' if lengths else '')
                + f', identical pairs {identical}',
                flush=True,
            )
            if samples and target == host and level == 3:
                timed(root, objects, samples, width)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('front', type=Path)
    parser.add_argument('--cross', action='store_true')
    parser.add_argument('--samples', type=int, default=0, help='native O3 timing rounds after four warmups')
    args = parser.parse_args()
    if args.samples and not 2 <= args.samples <= 1000:
        parser.error('expected 2..1000 samples or zero to omit timing')
    host = native_target()
    print('Front checkpoint SHA256', CHECKPOINT)
    print('Function order', *NAMES, flush=True)
    with TemporaryDirectory(prefix='aid-front-flags-') as name:
        for target in TARGETS if args.cross else (host,):
            check(args.front, Path(name), target, host, args.cross, args.samples, range(4))


if __name__ == '__main__':
    main()
