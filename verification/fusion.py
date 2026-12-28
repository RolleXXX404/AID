#!/usr/bin/env python3
"""Check capacity guard fusion against the unfused IR and independent specifications."""
from __future__ import annotations

import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from aidllvm import emit
from check import compile_source
from verification.contracts import declarations
from verification.frontend import checked_ir
from verification.proof import mismatch, require, translate_tree, z3_api

INPUTS = {
    'ring_bytes': (64, ('entries',)),
    'sq_space': (32, ('head', 'tail', 'entries')),
    'cq_space': (32, ('head', 'tail', 'entries')),
    'sq_offset': (32, ('ticket', 'entries')),
    'cq_offset': (32, ('ticket', 'entries')),
}


def functions(ir):
    return {f.split('@', 1)[1].split('(', 1)[0]: f
            for f in ir.strip().split('\n\n') if f.startswith('define ')}


def versions(source, target, rust):
    bodies = []
    for enabled in (False, True):
        m = compile_source(source, target, fuse_guards=enabled)
        raw = checked_ir(source, m, rust, fuse_guards=enabled)
        emit(raw, target, 'ir', 0)
        bodies.append(functions(raw))
    return bodies


def formula(name, ir, observe=False):
    bits, inputs = INPUTS[name]
    return translate_tree(ir, name, inputs, bits, snapshot=name.endswith('_space'),
                          observe_load=observe)


def difference(solver, name, value, expected):
    bits, inputs = INPUTS[name]
    spec = declarations(inputs, bits) + f'(define-fun expected () (_ BitVec {bits}) {expected})\n'
    return mismatch(solver, value, spec=spec, inputs=inputs, bits=bits)


def membership(bits, last, name='entries'):
    # Enumerate admissible values. Independent of subtraction and masking.
    return '(or ' + ' '.join(f'(= {name} (_ bv{1 << j} {bits}))' for j in range(last + 1)) + ')'


def verify_example(stem, target, source, *, rust=False, verbose=False):
    solver = z3_api()
    old, new = versions(source, target, rust)
    changed = {n for n in old if old[n] != new.get(n)}
    expected = {'ring_bytes'} if stem == 'ring' else set(INPUTS) - {'ring_bytes'}
    require(changed == expected and old.keys() == new.keys(), 'unexpected changed procedures')
    for name in sorted(changed):
        before, after = old[name], new[name]
        header = before.splitlines()[0]
        if target == 'aarch64' and INPUTS[name][0] == 32:
            header = header.removesuffix(' {') + ' align 16 {'
        require(header == after.splitlines()[0], 'ABI or expected alignment changed')
        require(before.split('b6:\n', 1)[1] == after.split('b6:\n', 1)[1],
                'changed failure or continuation IR')
        # RV64 signext is part of the call boundary. Both signatures were checked
        # above. The body and all arithmetic use unsigned 32-bit words.
        if target == 'riscv64':
            before, after = (unit.replace('signext ', '') for unit in (before, after))
        for observe in ([False, True] if name.endswith('_space') else [False]):
            a, b = formula(name, before, observe), formula(name, after, observe)
            extra = None
            if name == 'ring_bytes':
                extra = (f'(ite {membership(64, 8)} (bvadd (_ bv64 64) '
                         '(bvmul entries (_ bv128 64))) (_ bv0 64))')
            elif observe:
                extra = f'(ite {membership(32, 8)} (_ bv1 32) (_ bv0 32))'
            witness = difference(solver, name, b, a)
            require(witness is None, f'{name} fusion mismatch {witness}')
            if extra:
                witness = difference(solver, name, b, extra)
                require(witness is None, f'{name} independent contract mismatch {witness}')
            if verbose:
                what = 'acquire presence' if observe else 'result'
                print(f'PASS {name} {what} before/after mismatch: UNSAT ({target})')
                if extra:
                    print(f'PASS {name} {what} contract mismatch: UNSAT ({target})')
    return new


def specimen(width, power):
    return f'''proc fits(entries:u{width})->u{width} uses[] {{
        guard entries >= 1 else {{return 0;}}
        guard entries <= {1 << power} else {{return 0;}}
        guard (entries & (entries - 1)) == 0 else {{return 0;}}
        return 1;
    }}'''


def all_limits(solver, rust):
    if rust:
        from verification.rust_frontend import Corpus, OUT
        corpus = Corpus()
    for bits in (32, 64):
        for power in range(bits):
            src = specimen(bits, power)
            old = compile_source(src, fuse_guards=False).ir
            optimized = (corpus.record(src) if rust else compile_source(src)).ir
            require(old.count('br i1') == 3 and optimized.count('br i1') == 1, 'missed fusion')
            inputs = ('entries',)
            spec = declarations(inputs, bits) + (
                f'(define-fun expected () (_ BitVec {bits}) '
                f'(ite {membership(bits, power)} (_ bv1 {bits}) (_ bv0 {bits})))\n')
            for raw in (old, optimized):
                expr = translate_tree(raw, 'fits', inputs, bits)
                witness = mismatch(solver, expr, spec=spec, inputs=inputs, bits=bits)
                require(witness is None, f'bad bound 2^{power} for u{bits}: {witness}')
        print(f'PASS all {bits} limits in u{bits}: {2*bits} UNSAT results, both IR variants')
    if rust:
        corpus.compare(OUT / 'release/examples/check_corpus')


def controls(solver, ir):
    name = 'sq_space'
    a = formula(name, ir)
    wrong = ir.replace('and i32 %v1, 4294967040', 'and i32 %v1, 4294966784')
    emit('declare { i32, i1 } @llvm.usub.with.overflow.i32(i32, i32)\n' + wrong,
         'aarch64', 'ir', 0)
    w = difference(solver, name, formula(name, wrong), a)
    require(w is not None, 'wrong upper mask went undetected')
    print(f'PASS mutant capacity mask: SAT {w}')

    load = '  %v6 = load atomic i32, ptr %p0 acquire, align 4\n'
    require(ir.count(load) == 1, 'missing pinned acquire')
    early = ir.replace(load, '').replace('entry:\n', 'entry:\n' + load)
    emit('declare { i32, i1 } @llvm.usub.with.overflow.i32(i32, i32)\n' + early,
         'aarch64', 'ir', 0)
    require(difference(solver, name, formula(name, early), a) is None,
            'control must preserve return values')
    print('PASS speculative acquire result mismatch: UNSAT (negative control, result only)')
    w = difference(solver, name, formula(name, early, True), formula(name, ir, True))
    require(w is not None, 'speculative acquire went undetected')
    print(f'PASS mutant speculative acquire: SAT {w}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true', help='also validate Rust IR')
    args = parser.parse_args()
    solver = z3_api()
    all_limits(solver, args.rust)
    for stem in ('ring', 'queue'):
        src = (ROOT / 'examples' / f'{stem}.aid').read_text(encoding='utf-8')
        new = verify_example(stem, 'aarch64', src, rust=args.rust, verbose=True)
        if stem == 'queue':
            controls(solver, new['sq_space'])


if __name__ == '__main__':
    main()
