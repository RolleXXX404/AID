"""Cross-check full, shifted and variable-prefix stores to blocks of records."""

import argparse
from hashlib import sha256
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from abi import interface
from abi_peer import compare
from aidllvm import TARGETS, emit_bundle
from objectinfo import require
from verification.blocks import checked
from verification.c11 import exercise
from verification.frontend import ROOT
from verification.native import native_target

SHIFT = """
proc shift_left(rows:edit view<Element,6>)->u32 uses[read(rows),write(rows)]
ensures [all i in 0..5 { rows[i].id == old(rows[i+1].id) },
         rows[5].id == old(rows[5].id),
         all i in 0..6 { rows[i].value == old(rows[i].value) }] {
    for i in 1..6 { rows[i-1].id=rows[i].id; }
    return 0;
}
"""


def source(width):
    data = (ROOT / 'examples/arithmetic/conjugate.aid').read_text('ascii')
    update = (ROOT / 'examples/systems/edit_blocks.aid').read_text('ascii')
    types, transform = data.replace('f32', f'f{width}').split('proc transform')
    return types + update + 'proc transform' + transform + SHIFT


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target', choices=TARGETS)
    args = parser.parse_args()
    with TemporaryDirectory() as work:
        folder = Path(work)
        for width in (32, 64):
            text = source(width)
            # Keep the precondition used to verify the inner update.
            plain = re.sub(r'\bensures\s*\[.*?\](?=\s*\{)', '', text, flags=re.S)
            require(text.count('ensures') == 4 and 'ensures' not in plain, 'unexpected examples')
            reference = None
            for target in [args.target] if args.target else TARGETS:
                for mode in ('expand', 'keep', '4'):
                    module, ir, proofs = checked(text, target, mode)
                    bare, other, _ = checked(plain, target, mode)
                    compare(module, interface(bare))
                    if reference is None:
                        reference = interface(module)
                    compare(module, reference)
                    require(ir == other and len(proofs) == 4, 'postconditions affect execution')
                    print(
                        f'{target} f{width} {mode}',
                        [(p.procedure, p.conditions, len(p.query)) for p in proofs],
                        flush=True,
                    )
                    header = ('#define SINGLE\n' if width == 32 else '') + interface(module, 'target-c')
                    (folder / 'numbers.h').write_text(header, encoding='ascii')
                    for level in range(4):
                        files = emit_bundle(ir, target, level)
                        require(files == emit_bundle(other, target, level), 'changed executable')
                        path = folder / 'checked.o'
                        path.write_bytes(files['obj'])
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
                            'PASS',
                            target,
                            f'f{width}',
                            mode,
                            f'O{level}',
                            len(files['obj']),
                            sha256(files['obj']).hexdigest(),
                            flush=True,
                        )


if __name__ == '__main__':
    main()
