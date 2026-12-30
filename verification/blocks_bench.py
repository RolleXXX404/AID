"""Paired timings of the external caller with scalar copy vs a typed loan."""

import argparse
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import emit
from objectinfo import require
from verification.arithmetic.precision import SELECTORS
from verification.blocks import checked, templates
from verification.native import native_target


def benchmark(folder, reference, typed, precision):
    target = native_target()
    prefix = (SELECTORS / f'{precision}.aid').read_text('ascii') + '\n'
    ref, first, _ = checked(prefix + reference, target, 'keep')
    new, second, _ = checked(prefix + typed, target, 'keep')
    data = emit(first, target, 'obj', 3, pic=True)
    require(
        data == emit(second, target, 'obj', 3, pic=True),
        'machine code differs before the caller comparison',
    )
    print(precision, target, 'O3', len(data), 'bytes', sha256(data).hexdigest(), flush=True)
    header = 'typedef ' + ('float' if precision == 'f32' else 'double') + ' Real;\n'
    header += interface(new, 'target-c')
    require(
        not ref.procs['integrate'].params[0][1].block and new.procs['integrate'].params[0][1].block,
        'missing interface change',
    )
    (folder / 'typed.h').write_text(header, encoding='ascii')
    (folder / 'typed.o').write_bytes(data)
    objcopy = shutil.which('llvm-objcopy-19') or shutil.which('llvm-objcopy')
    require(objcopy, 'llvm-objcopy required')
    subprocess.run(
        [objcopy, '--prefix-symbols=ref_', 'typed.o', 'ref.o'], cwd=folder, check=True, timeout=30
    )
    for order in (['ref.o', 'typed.o'], ['typed.o', 'ref.o']):
        print('link order', *order, flush=True)
        subprocess.run(
            [
                'cc',
                '-std=c11',
                '-O2',
                '-Wall',
                '-Wextra',
                '-Werror',
                '-ffp-contract=off',
                '-fno-lto',
                '-I.',
                Path(__file__).with_suffix('.c'),
                *order,
                '-o',
                'bench',
            ],
            cwd=folder,
            check=True,
            timeout=60,
        )
        subprocess.run([folder / 'bench'], cwd=folder, check=True, timeout=90)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('front', type=Path)
    args = parser.parse_args()
    base, typed, _ = templates(args.front)
    with TemporaryDirectory() as work:
        for precision in ('f32', 'f64'):
            benchmark(Path(work), base, typed, precision)


if __name__ == '__main__':
    main()
