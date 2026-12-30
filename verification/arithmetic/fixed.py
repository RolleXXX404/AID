"""Exact integer fixtures for the public fixed-point helpers, across all CPU families."""

import argparse
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import TARGETS, emit
from audit import closed
from check import compile_with_proofs
from model import run
from objectinfo import inspect_wasm, require
from verification.c11 import exercise
from verification.frontend import ROOT, checked_ir
from verification.native import native_target

LIBRARY = ROOT / 'library/fixed.aid'


def driver():
    wrappers = []
    for short in ('u32', 'u64', 'i32', 'i64'):
        for name in ('add_sat', 'sub_sat', 'shift_even', 'third'):
            symbol = f'{name}_{short}'
            params = f'x:{short}'
            args = 'x'
            if name != 'third':
                params += f',y:{short}'
                args += ',y'
            guard = 'guard y>=0 else return 0;' if name == 'shift_even' and short[0] == 'i' else ''
            wrappers.append(
                f'proc {symbol}({params})->{short} uses[]{{{guard}return fixed::{symbol}({args});}}'
            )
    return LIBRARY.read_text(encoding='ascii') + '\n' + '\n'.join(wrappers) + '\n'


def oracle(m):
    count = 0
    for short in ('u32', 'u64', 'i32', 'i64'):
        w = int(short[1:])
        limit = 1 << (w - 1)
        low, high = (-limit, limit - 1) if short[0] == 'i' else (0, 2 * limit - 1)
        sample = sorted({low, high, *range(max(low, -12), 13), low + 1, high - 1, high // 2, high // 2 + 1})
        for x in sample:
            for k in range(w + 3):
                actual = run(m, 'shift_even_' + short, [x, k])['result']
                require(actual == round(Fraction(x, 1 << k)), f'wrong half {short} {x} {k} {actual}')
                count += 1
            require(run(m, 'third_' + short, [x])['result'] == round(Fraction(x, 3)), 'incorrect third')
            count += 1
            for y in sample:
                for fn, n in (('add_sat_', x + y), ('sub_sat_', x - y)):
                    require(
                        run(m, fn + short, [x, y])['result'] == min(high, max(low, n)), 'wrong saturation'
                    )
                    count += 1
    print('PASS interpreter against Fraction and unbounded saturation', count, 'calls', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target', choices=TARGETS)
    args = parser.parse_args()
    text = driver()
    for i, target in enumerate([args.target] if args.target else TARGETS):
        m, proofs = compile_with_proofs(text, target)
        ir = checked_ir(text, m, True)
        print(
            f'PASS {target} {len(m.exports)} entries {sum(p.conditions for p in proofs)} checks, identical raw IR',
            flush=True,
        )
        if not i:
            oracle(m)
        with TemporaryDirectory() as work:
            folder = Path(work)
            (folder / 'fixed.h').write_text(interface(m, 'target-c'), encoding='ascii')
            path = folder / 'fixed.o'
            for opt in range(4):
                obj = emit(ir, target, 'obj', opt)
                if target == 'wasm32':
                    require(
                        [e['name'] for e in inspect_wasm(obj)['imports']] == ['__linear_memory'],
                        'unexpected dependency',
                    )
                else:
                    closed(obj, target=target, opt=opt)
                path.write_bytes(obj)
                exercise(
                    folder, target, [path], True, native_target(), driver=Path(__file__).with_suffix('.c')
                )
                print(
                    f'PASS {target} fixed O{opt} {len(obj)} bytes, all boundary counts including W and W+1',
                    flush=True,
                )


if __name__ == '__main__':
    main()
