#!/usr/bin/env python3
"""Translation validation for the exact AArch64 arithmetic leaves deployed in EL0.

Decode the emitted symbol bytes, then compare the register result and whether
an acquire happens with the unfused IR. Unknown instructions are fatal.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from aidllvm import emit
from check import compile_source
from verification.contracts import declarations
from verification.frontend import checked_ir
from verification.fusion import INPUTS, functions
from verification.proof import mismatch, require, translate_tree, z3_api
from verification.publication import instructions

SIGNATURES = {**INPUTS, 'distance': (32, ('tail', 'head')), 'need_wakeup': (32, ('flags',))}
READERS = {'sq_space', 'cq_space', 'need_wakeup', 'distance'}
for base in ('sq_write_offset', 'cq_read_offset'):
    SIGNATURES[base] = (32, ('observed', 'ticket', 'entries'))
    SIGNATURES[base + '__n_8'] = (32, ('observed', 'ticket'))
    READERS.update((base, base + '__n_8'))
MODULES = {'ring': ('ring_bytes',), 'memory': ('distance',),
           'queue': ('sq_space', 'cq_space', 'sq_offset', 'cq_offset', 'need_wakeup')}
REG = r'[wx](?:[0-9]|1[0-5])'
SRC = rf'(?:{REG}|[wx]zr|#(?:[0-9]+|0x[0-9a-f]+))'


def machine(code, name):
    """Symbolic execution for straight-line leaves and forward conditional splits."""
    bits, inputs = SIGNATURES[name]
    prefix = 'w' if bits == 32 else 'x'
    reads = name in READERS
    # In a reader x0 holds the address, never its hypothetical numeric contents.
    initial = {f'{prefix}{i}': var for i, var in enumerate(inputs) if i or not reads}
    require(0 < len(code) <= 24, 'unexpected A64 leaf size')
    require(sum(line.startswith('ldar ') for line in code) == int(reads),
            'wrong number of acquire instructions in A64 symbol')
    seen = set()
    budget = 64

    def literal(k):
        require(0 <= k < 1 << bits, 'literal too wide')
        return f'(_ bv{k} {bits})'

    def subtract_flags(a, b):
        return {cc: f'({op} {a} {b})' for cc, op in (
            ('eq', '='), ('ne', 'distinct'), ('lo', 'bvult'), ('ls', 'bvule'),
            ('hi', 'bvugt'), ('hs', 'bvuge'))}

    def execute(pc, env, flags, loaded):
        nonlocal budget

        def get(s):
            if s.startswith('#'):
                return literal(int(s[1:], 0))
            if s == prefix + 'zr':
                return literal(0)
            require(s in env, f'unknown or wrong-width register {s}')
            return env[s]

        def put(dst, value):
            require(dst.startswith(prefix), 'unexpected register width')
            env[dst] = value

        def shift(value, count):
            require(0 <= count < bits, 'invalid A64 shift')
            return f'(bvshl {value} {literal(count)})'

        while 0 <= pc < len(code):
            budget -= 1
            require(budget >= 0, 'too many A64 paths')
            seen.add(pc)
            line = code[pc]
            if line == 'ret':
                return get(prefix + '0'), literal(int(loaded))
            if m := re.fullmatch(rf'mov ({REG}), ({SRC})', line):
                dst, value = m.groups()
                if bits == 64 and dst.startswith('w'):
                    # The only cross-width operation in ring_bytes is a W
                    # immediate assignment, zero-extending into the X register.
                    require(value.startswith('#') and int(value[1:], 0) < 1 << 32,
                            'unsupported W to X operation')
                    dst = 'x' + dst[1:]
                put(dst, get(value))
            elif m := re.fullmatch(rf'ldar (w[0-9]+), \[x0\]', line):
                require(reads and not loaded and 'w0' not in env and re.fullmatch(REG, m[1]),
                        'unexpected acquire, overwritten base or repeated read')
                put(m[1], inputs[0])
                loaded = True
            elif m := re.fullmatch(rf'lsl ({REG}), ({REG}), #([0-9]+)', line):
                put(m[1], shift(get(m[2]), int(m[3])))
            elif m := re.fullmatch(rf'ubfiz ({REG}), ({REG}), #([0-9]+), #([0-9]+)', line):
                offset, width = int(m[3]), int(m[4])
                require(width > 0 and offset + width <= bits, 'invalid bit insert')
                field = f'(bvand {get(m[2])} {literal((1 << width) - 1)})'
                put(m[1], shift(field, offset))
            elif m := re.fullmatch(rf'cmp ({REG}), ({SRC})', line):
                flags = subtract_flags(get(m[1]), get(m[2]))
            elif m := re.fullmatch(rf'(add|sub|subs|and|orr) ({REG}), ({REG}), ({SRC})(?:, lsl #([0-9]+))?', line):
                op, dst, left, right, amount = m.groups()
                a, b = get(left), get(right)
                if amount:
                    b = shift(b, int(amount))
                operator = {'sub': 'bvsub', 'subs': 'bvsub', 'add': 'bvadd',
                            'and': 'bvand', 'orr': 'bvor'}[op]
                if op == 'subs':
                    flags = subtract_flags(a, b)
                put(dst, f'({operator} {a} {b})')
            elif m := re.fullmatch(rf'tst ({REG}), ({REG})', line):
                zero = f'(= (bvand {get(m[1])} {get(m[2])}) {literal(0)})'
                flags = {'eq': zero, 'ne': f'(not {zero})'}
            elif m := re.fullmatch(rf'csel ({REG}), ({SRC}), ({SRC}), (eq|lo|hs|hi)', line):
                require(m[4] in flags, 'csel without valid flags')
                put(m[1], f'(ite {flags[m[4]]} {get(m[2])} {get(m[3])})')
            elif m := re.fullmatch(r'b\.(eq|ne|ls) #([0-9]+)', line):
                distance = int(m[2])
                require(m[1] in flags and distance > 4 and distance % 4 == 0,
                        'invalid conditional jump')
                condition = flags[m[1]]
                yes = execute(pc + distance // 4, env.copy(), flags, loaded)
                no = execute(pc + 1, env.copy(), flags, loaded)
                return tuple(f'(ite {condition} {a} {b})' for a, b in zip(yes, no, strict=True))
            else:
                raise ValueError(f'unsupported A64 instruction {line}')
            pc += 1
        raise ValueError('A64 control left the symbol')

    result = execute(0, initial, {}, False)
    require(seen == set(range(len(code))), 'unexamined A64 instructions')
    return result


def compare(solver, name, reference, code):
    bits, args = SIGNATURES[name]
    expressions = machine(code, name)
    results = []
    for observe in (False, True):
        if observe and name not in READERS:
            break
        expected = translate_tree(reference, name, args, bits,
                                  snapshot=name in READERS, observe_load=observe)
        spec = declarations(args, bits) + f'(define-fun expected () (_ BitVec {bits}) {expected})\n'
        results.append(mismatch(solver, expressions[observe], spec=spec, inputs=args, bits=bits))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    args = parser.parse_args()
    solver = z3_api()
    for module, names in MODULES.items():
        src = (ROOT / 'examples' / f'{module}.aid').read_text(encoding='utf-8')
        original = compile_source(src, fuse_guards=False)
        old = functions(checked_ir(src, original, args.rust, fuse_guards=False))
        optimized = checked_ir(src, compile_source(src), args.rust)
        for level in (1, 2, 3):
            obj = emit(optimized, 'aarch64', 'obj', level)
            for name in names:
                code = instructions(obj, name)
                checks = compare(solver, name, old[name], code)
                for what, witness in zip(('result', 'acquire'), checks):
                    require(witness is None, f'A64 O{level} {name} {what} mismatch: {witness}')
                    print(f'PASS A64 O{level} {name} {what} mismatch: UNSAT ({len(code)} instructions)')
                if name == 'sq_space' and level == 2:
                    bad = [line.replace('#0xffffff00', '#0xfffffe00') for line in code]
                    result, observed = compare(solver, name, old[name], bad)
                    require(result is not None and observed is not None, 'A64 mask control missed')
                    print(f'PASS mutant A64 upper mask: SAT {result}')
                    print(f'PASS mutant A64 acquire predicate: SAT {observed}')


if __name__ == '__main__':
    main()
