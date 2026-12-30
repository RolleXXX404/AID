"""Independent front ends and machine calls through internal procedures."""

import argparse
from hashlib import sha256
from math import ceil
from pathlib import Path
import re
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from abi import interface
from abi_peer import compare
from aidllvm import TARGETS, emit_bundle
from check import compile_source, compile_with_proofs
from objectinfo import require
from verification.c11 import exercise
from verification.frontend import ROOT, RUST, checked_ir
from verification.native import native_target


def source(width):
    data = (ROOT / 'examples/arithmetic/normalize.aid').read_text('ascii')
    pair = (ROOT / 'examples/systems/composition.aid').read_text('ascii')
    selector, body = data.replace('f32', f'f{width}').split('\n', 1)
    return selector + '\n' + pair + body


def run(target, text, width, loops, folder):
    # Keep the private state contracts needed to discharge the two calls.
    # Erase the export contracts and normalize's own postconditions.
    helpers, tail = text.split('proc step_pair')
    bare = helpers + 'proc step_pair' + re.sub(r'\bensures\s*\[.*?\](?=\s*\{)', '', tail, flags=re.S)
    require(bare.count('ensures') == 2 and text.count('ensures') == 5, 'missing contract erasure')
    checked = compile_source(text, target, loops=loops)
    plain = compile_source(bare, target, loops=loops)
    compare(checked, interface(plain))
    ir = checked_ir(text, checked, True, loops=loops)
    other = checked_ir(bare, plain, True, loops=loops)
    require(
        ir == other and ir.count('define internal ') == 3, 'IR depends on contracts or exports a helper'
    )
    require(ir.count('@aid.fn.advance(') == 3, 'expected two updates and one internal definition')
    inner = ir.split('@aid.fn.advance(', 1)[1].split('}', 1)[0]
    require(' add i32 ' in inner and ' br ' not in inner and ' call ' not in inner, 'runtime guard added')
    require(list(checked.exports) == ['step_pair', 'process'], 'private symbol escaped')
    header = interface(checked, 'target-c')
    require('normalize(' not in header and 'advance(' not in header, 'header exposes an internal call')
    word = 'double' if width == 64 else 'float'
    (folder / 'numbers.h').write_text(f'typedef {word} Real;\n' + header, encoding='ascii')
    for level in range(4):
        files = emit_bundle(ir, target, level)
        require(files == emit_bundle(other, target, level), 'arithmetic checks changed target code')
        content = files['obj']
        path = folder / 'composition.o'
        path.write_bytes(content)
        exercise(
            folder, target, [path], True, native_target(), driver=Path(__file__).with_suffix('.c'), fp=True
        )
        print(
            f'PASS {target} f{width} loops={loops} O{level} {len(content)} bytes {sha256(content).hexdigest()}',
            flush=True,
        )
    return checked


def measure(samples):
    """Recheck the call boundary after replacing one verified private body."""
    for path in ('systems/composition.aid', 'arithmetic/normalize.aid'):
        text = (ROOT / 'examples' / path).read_text('ascii')
        # Preserve source positions in the caller and every public contract.
        alternative = text.replace('s.tag = tag;', 's.tag = tag | 0;').replace(
            'data[i] * scale', 'scale * data[i]'
        )
        require(alternative != text, 'missing internal procedure')
        before, after = [compile_with_proofs(t)[1] for t in (text, alternative)]
        for i, proof in enumerate(before):
            name = proof.procedure
            command = [RUST, 'prove', '-', '--proc', name, '--format', 'smt2']
            queries = [
                subprocess.check_output(command, input=t.encode(), timeout=45) for t in (text, alternative)
            ]
            if i:
                require(
                    proof.query == after[i].query and queries[0] == queries[1],
                    'callee body leaked into a caller proof',
                )
                print('PASS unchanged caller formula', name, flush=True)
            for frontend, data in [('Python', proof.query.encode('ascii')), ('Rust', queries[0])]:
                expected = ([b'sat'] if proof.entry_requirements else []) + [b'unsat'] * proof.conditions
                require(data.count(b'(check-sat') == len(expected), 'wrong query count')
                times = []
                for _ in range(samples):
                    start = perf_counter_ns()
                    result = subprocess.check_output(['z3', '-in', '-smt2'], input=data, timeout=30)
                    times.append((perf_counter_ns() - start) / 1e6)
                    require(result.split() == expected, 'incomplete or failed standalone proof')
                print(
                    f'{name} {frontend} {len(data)} bytes {len(expected)} queries '
                    f'median {median(times):.3f} ms p95 {sorted(times)[ceil(samples * 0.95) - 1]:.3f} ms',
                    'samples',
                    ','.join(f'{v:.3f}' for v in times),
                    flush=True,
                )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target', choices=TARGETS)
    parser.add_argument('--samples', type=int, help='only measure standalone proof replays')
    args = parser.parse_args()
    if args.samples is not None:
        require(not args.target and 1 <= args.samples <= 100, 'expected 1..100 samples without --target')
        measure(args.samples)
        return
    with TemporaryDirectory() as work:
        for width in (32, 64):
            text = source(width)
            reference = None
            for target in [args.target] if args.target else TARGETS:
                for loops in ('expand', 'keep'):
                    checked = run(target, text, width, loops, Path(work))
                    if reference is None:
                        reference = interface(checked)
                    compare(checked, reference)


if __name__ == '__main__':
    main()
