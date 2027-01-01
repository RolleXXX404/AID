"""Verify an optimized interval test against the pinned Strata board and a C11 oracle."""

from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import emit_bundle
from check import compile_source
from model import run
from objectinfo import elf_sections, functions, require
from semantic_verify import checked
from verification.c11 import exercise
from verification.case_compat import BASE, pair
from verification.frontend import ROOT
from verification.local_control import release
from verification.native import native_target
from verification.strata import TARGETS, case

# Independent row and column bit sets for layout 0. Only select a row
# after establishing its index is less than 24.
EXACT = """
        cell < 768 && layout_id == 0 =>
            (result == 1) == (((0x19999998 >> (cell & 31)) & 1) == 1 &&
                              ((0xfbdf0 >> (cell >> 5)) & 1) == 1),"""


def strengthen(source):
    marker = 'ensures ['
    position = source.index(marker, source.index('proc str_wall')) + len(marker)
    return source[:position] + EXACT + source[position:]


def negative(text):
    require(text.count('in 4..9') == 1, 'unexpected board intervals')
    shorter = text.replace('in 4..9', 'in 4..8')
    original, _, _ = checked(text, 'aarch64', True)
    mutant, _, _ = checked(shorter, 'aarch64', True)
    require(original and mutant and original.ir != mutant.ir, 'ineffective or rejected control')
    precise, _, _ = checked(strengthen(text), 'aarch64', True)
    require(precise and precise.ir == original.ir, 'proof changed LLVM IR')
    _, err, frontends = checked(strengthen(shorter), 'aarch64', True)
    require(err and err.code == 'E72', 'expected a false occupancy claim')
    for label, diagnostic in frontends.items():
        witness = diagnostic['counterexample']
        require(witness['cause'] == 'false' and witness['condition'] == 1, 'wrong counterexample')
        cell, layout = (int(witness['inputs'][key]) for key in ('cell', 'layout_id'))
        require(cell // 32 == 8 and layout == 0, 'wrong board position')
        actual = [run(m, 'str_wall', [cell, layout])['result'] for m in (original, mutant)]
        require(actual == [1, 0], 'counterexample did not replay')
        print(f'PASS {label} E72, layout={layout}, cell={cell}, wall 1 -> 0', flush=True)
    return shorter


def agreed(compiler, source, target):
    py, rs, raw = compiler(source.encode(), target)
    require(py == rs and raw, f'{target}: expected matching IR, received {py} / {rs}')
    return raw.decode('ascii')


def report(level, blobs):
    bodies = [
        {row[0]: row[-1] for row in functions(blob, elf_sections(blob, 'aarch64'))} for blob in blobs[:2]
    ]
    old, new = bodies
    require(old.keys() == new.keys() and 'str_wall' in new, 'unexpected function set')
    changed = {key for key, body in old.items() if new[key] != body}
    require(changed == {'str_wall'}, f'unexpected changed bodies {changed}')
    print(
        f'AArch64 O{level} {BASE[:7]} -> candidate, object {len(blobs[0])} -> {len(blobs[1])}, '
        f'only str_wall differs, body {len(old["str_wall"])} -> {len(new["str_wall"])} bytes',
        flush=True,
    )


def verify(root, cross):
    source = case(root)('aid/floor.aid')
    release(ROOT)
    bad = negative(source)
    host = native_target()
    with pair(1) as (first, second), TemporaryDirectory(prefix='aid-strata-board-') as name:
        folder = Path(name)
        obj = folder / 'board.o'
        for target in TARGETS if cross else (host,):
            module = compile_source(source, target)
            header = interface(module, 'target-c')
            old = agreed(first, source, target)
            new = agreed(second, source, target)
            control = agreed(second, bad, target)
            require(new == module.ir == agreed(second, strengthen(source), target), 'contract not erased')
            for level in range(4):
                blobs = [
                    emit_bundle(ir, target, level, no_builtins=True)['obj'] for ir in (old, new, control)
                ]
                if target == 'aarch64':
                    report(level, blobs)
                for index, blob in enumerate(blobs):
                    obj.write_bytes(blob)
                    (folder / 'floor.h').write_text(
                        header + f'\n#define MISSING_ROW {int(index == 2)}\n', encoding='ascii'
                    )
                    exercise(folder, target, [obj], cross, host, driver=Path(__file__).with_suffix('.c'))
                print(
                    f'PASS {target} O{level} per profile 3 x 4638 calls, differences 0 / 0 / 14',
                    flush=True,
                )


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('strata', type=Path)
    parser.add_argument('--cross', action='store_true', help='also run QEMU user and Wasm32')
    args = parser.parse_args()
    verify(args.strata, args.cross)
