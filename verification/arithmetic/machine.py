"""Compare numerical examples with contracts erased, then run target-specific callers."""

import argparse
from hashlib import sha256
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import TARGETS, emit_bundle
from audit import closed
from check import compile_source
from objectinfo import inspect_wasm, require
from verification.c11 import exercise
from verification.frontend import ROOT, checked_ir
from verification.native import native_target

HERE = Path(__file__).parent
EXAMPLES = ROOT / 'examples/arithmetic'


def verify(name, target, folder):
    text = (EXAMPLES / (name + '.aid')).read_text(encoding='ascii')
    plain = re.sub(r'ensures\s*\[.*?\](?=\s*\{)', '', text, flags=re.S)
    require(plain != text, 'missing arithmetic contracts')
    module = compile_source(text, target)
    ir = checked_ir(text, module, True)
    bare = checked_ir(plain, compile_source(plain, target), True)
    require(ir == bare, 'contract affects executable instructions')
    (folder / 'numbers.h').write_text(interface(module, 'target-c'), encoding='ascii')
    for level in range(4):
        items = emit_bundle(ir, target, level)
        require(items == emit_bundle(bare, target, level), 'arithmetic proof affected a build')
        obj = items['obj']
        if target != 'wasm32':
            closed(obj, target=target, opt=level)
        else:
            require(
                [item['name'] for item in inspect_wasm(obj)['imports']] == ['__linear_memory'],
                'unexpected guest dependency before linking',
            )
        path = folder / 'numbers.o'
        path.write_bytes(obj)
        exercise(
            folder,
            target,
            [path],
            True,
            native_target(),
            driver=HERE / (name + '.c'),
            fp=name in ('floating', 'conversions'),
        )
        print(f'PASS {name} {target} O{level} {len(obj)} bytes {sha256(obj).hexdigest()}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target', choices=TARGETS)
    choices = ('division', 'signed', 'floating', 'conversions')
    parser.add_argument('examples', nargs='*', default=choices)
    args = parser.parse_args()
    for name in args.examples:
        require(name in choices, 'unknown arithmetic control')
        for target in [args.target] if args.target else TARGETS:
            with TemporaryDirectory() as work:
                verify(name, target, Path(work))


if __name__ == '__main__':
    main()
