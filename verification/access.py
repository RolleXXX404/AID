#!/usr/bin/env python3
"""Check conditional ring offsets and the nine compiler-generated specializations."""
from __future__ import annotations

import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from aidllvm import emit
from abi import interface
from check import compile_source
from specialize import specialize
from verification.contracts import by_capacity, declarations
from verification.frontend import checked_ir
from verification.fusion import functions, membership
from verification.guards_a64 import compare
from verification.proof import mismatch, require, translate_tree, z3_api
from verification.publication import instructions

ACCESS = ROOT / 'examples/rings/access.aid'
NAMES = ('sq_write_offset', 'cq_read_offset')
CAPACITIES = (1, 2, 4, 8, 16, 32, 64, 128, 256)


def build_access(work, target, level, *, rust):
    source = ACCESS.read_text(encoding='utf-8')
    copies = [specialize(source, 'n', n, target=target) for n in CAPACITIES]
    combined = '\n'.join([source, *copies])
    module = compile_source(combined, target)
    raw = checked_ir(combined, module, rust)
    obj = work / 'access-all.o'
    obj.write_bytes(emit(raw, target, 'obj', level))
    obj.with_suffix('.h').write_text(interface(module, 'c'), encoding='utf-8')
    return obj


def spec(name, n, observe):
    sq = name.startswith('sq_')
    inputs = ('observed', 'ticket') + (('entries',) if n is None else ())
    domain = declarations(inputs, 32)
    if n is not None:
        domain += f'(define-fun entries () (_ BitVec 32) (_ bv{n} 32))\n'
    valid = membership(32, 8)
    if observe:
        return inputs, domain + f'(define-fun expected () (_ BitVec 32) (ite {valid} #x00000001 #x00000000))\n'

    # Compute length in a wider type, including wrap. Use remainder, not a mask,
    # for physical row selection. Both cursors are completely unconstrained.
    head, tail = ('observed', 'ticket') if sq else ('ticket', 'observed')
    domain += f"""
(define-fun h () (_ BitVec 33) ((_ zero_extend 1) {head}))
(define-fun t () (_ BitVec 33) ((_ zero_extend 1) {tail}))
(define-fun used () (_ BitVec 33)
  (ite (bvult t h) (bvadd t (bvsub (_ bv4294967296 33) h)) (bvsub t h)))
"""

    def expected(cap):
        limit, stride, base = (cap, 64, 64) if sq else (cap * 2, 32, 64 + 64 * cap)
        row = f'(bvurem ticket (_ bv{limit} 32))'
        offset = f'(bvadd (_ bv{base} 32) (bvmul {row} (_ bv{stride} 32)))'
        if sq:
            return f'(ite (bvult used (_ bv{limit} 33)) {offset} #x00000000)'
        return (f'(ite (= used (_ bv0 33)) #x00000000 '
                f'(ite (bvugt used (_ bv{limit} 33)) #x00000001 {offset}))')

    result = by_capacity(32, expected)
    return inputs, domain + f'(define-fun expected () (_ BitVec 32) {result})\n'


def validate(lib, raw, name, n=None, observe=False):
    inputs, contract = spec(name, n, observe)
    expr = translate_tree(raw, name, inputs, 32, snapshot=True, observe_load=observe)
    return mismatch(lib, expr, spec=contract, inputs=inputs, bits=32)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    args = parser.parse_args()
    src = ACCESS.read_text(encoding='utf-8')
    lib = z3_api()
    for n in (None, *CAPACITIES):
        source = src if n is None else specialize(src, 'n', n)
        module = compile_source(source)
        raw = checked_ir(source, module, args.rust)
        parsed = functions(raw)
        expected = [name if n is None else f'{name}__n_{n}' for name in NAMES]
        require(list(parsed) == expected, 'wrong access symbols')
        emit(raw, 'aarch64', 'ir', 0)
        for name in expected:
            for observe in (False, True):
                result = validate(lib, parsed[name], name, n, observe)
                require(result is None, f'{name} mismatch: {result}')
                what = 'acquire' if observe else 'result'
                print(f'PASS access {name} {what} mismatch: UNSAT (all cursor pairs)')
        if n is None or n == 8:
            for opt in (1, 2, 3):
                obj = emit(raw, 'aarch64', 'obj', opt)
                for name in expected:
                    code = instructions(obj, name)
                    checks = compare(lib, name, parsed[name], code)
                    for what, witness in zip(('result', 'acquire'), checks, strict=True):
                        require(witness is None, f'{name} O{opt} {what}: {witness}')
                        print(f'PASS A64 O{opt} {name} {what} mismatch: UNSAT ({len(code)} instructions)')
        if n == 8:
            # Associate the same IR with the wrong capacity. This must change the answer.
            for name in expected:
                witness = validate(lib, parsed[name], name, 16)
                require(witness is not None, 'wrong specialization contract accepted')
                print(f'PASS mutant {name} wrong capacity: SAT {witness}')


if __name__ == '__main__':
    main()
