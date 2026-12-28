#!/usr/bin/env python3
"""Check all readiness histories in the retry example's actual AArch64 symbol.

A poll result occurs only as the operand of a zero comparison. The partition
zero/nonzero therefore covers the full u32 value at each independent acquire.
Unsupported instructions and unvisited bytes are errors.
"""

from __future__ import annotations

import argparse
from itertools import product
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from aidllvm import emit
from check import compile_source
from verification.contracts import declarations
from verification.frontend import checked_ir
from verification.proof import mismatch, require, z3_api
from verification.publication import instructions

EXAMPLE = ROOT / 'examples/systems/retry.aid'


def trace(code, observations):
    regs = {'wzr': 0}
    seen = set()
    effects = []
    cursor = 0
    pc = 0
    equal = None
    while True:
        require(0 <= pc < len(code) and pc not in seen, 'unexpected branch or retry cycle')
        seen.add(pc)
        line = code[pc]
        delta = 4
        if m := re.fullmatch(r'ldar (w[89]), \[x3\]', line):
            require(cursor < 4 and not effects, 'extra or late acquire')
            regs[m[1]] = observations[cursor]
            cursor += 1
        elif m := re.fullmatch(r'cmp (w[89]), #0', line):
            equal = regs[m[1]] == 0
        elif m := re.fullmatch(r'cset (w[89]), eq', line):
            require(equal is not None, 'use of unknown flags')
            regs[m[1]] = int(equal)
        elif m := re.fullmatch(r'cb(n?z) (w[89]), #(\d+)', line):
            if (regs[m[2]] == 0) == (m[1] == 'z'):
                delta = int(m[3])
        elif m := re.fullmatch(r'b #(\d+)', line):
            delta = int(m[1])
        elif line == 'str w4, [x0]':
            require('w0' not in regs, 'row pointer already overwritten')
            effects.append('payload')
        elif line == 'stlr w2, [x1]':
            effects.append('release')
        elif line in ('mov w0, wzr', 'mov w0, #1'):
            regs['w0'] = int(line.endswith('1'))
        elif line == 'ret':
            require('w0' in regs, 'missing return value')
            return seen, (cursor, effects, regs['w0'])
        else:
            raise ValueError(f'unknown A64 poll instruction {line}')
        require(delta > 0 and delta % 4 == 0, 'bad branch displacement')
        pc += delta // 4


def offer(code):
    visited = set()
    for signals in product((0, 1), repeat=4):
        seen, observed = trace(code, signals)
        visited |= seen
        expected = (signals.index(1) + 1, ['payload', 'release'], 0) if 1 in signals else (4, [], 1)
        require(observed == expected, f'readiness {signals}: expected {expected}, observed {observed}')
    require(len(visited) == len(code), 'unchecked poll instructions')


def evaluate(code, inputs, signals=()):
    """Symbolically execute all paths of a bounded leaf, including its load count."""
    require(1 <= len(code) <= 64, 'unexpected A64 counter size')
    seen = set()
    budget = 256
    reg = r'w(?:[0-9]|1[0-7])'
    cc = r'lo|hi|hs|ne|eq'

    def increment(x):
        return f'(bvadd {x} #x00000001)'

    def visit(pc, regs, flags, reads):
        nonlocal budget
        budget -= 1
        require(budget >= 0 and pc < len(code), 'counter escaped function or verification bound')
        seen.add(pc)
        line = code[pc]

        def word(v):
            if v.startswith('#'):
                k = int(v[1:])
                require(0 <= k < 2**32, 'invalid 32-bit immediate')
                return f'(_ bv{k} 32)'
            require(v in regs, 'uninitialised counter operand')
            return regs[v]

        def test(name):
            require(name in flags, 'use of undefined counter flags')
            return flags[name]

        if m := re.fullmatch(rf'ldar ({reg}), \[x0\]', line):
            require('w0' not in regs and reads < len(signals), 'invalid acquire address or read count')
            regs[m[1]] = signals[reads]
            reads += 1
        elif m := re.fullmatch(rf'mov ({reg}), (#\d+|wzr)', line):
            regs[m[1]] = '#x00000000' if m[2] == 'wzr' else word(m[2])
        elif m := re.fullmatch(rf'(?:cmp|subs ({reg}),) ({reg}), ({reg}|#\d+)', line):
            x, y = word(m[2]), word(m[3])
            if m[1]:
                regs[m[1]] = f'(bvsub {x} {y})'
            flags = {
                cond: f'({op} {x} {y})'
                for cond, op in [
                    ('lo', 'bvult'),
                    ('hi', 'bvugt'),
                    ('hs', 'bvuge'),
                    ('eq', '='),
                    ('ne', 'distinct'),
                ]
            }
        elif m := re.fullmatch(rf'cinc ({reg}), ({reg}), ({cc})', line):
            v = word(m[2])
            regs[m[1]] = f'(ite {test(m[3])} {increment(v)} {v})'
        elif m := re.fullmatch(rf'add ({reg}), ({reg}), #1', line):
            regs[m[1]] = increment(word(m[2]))
        elif m := re.fullmatch(rf'cs(el|inc) ({reg}), ({reg}), ({reg}), ({cc})', line):
            if_no = word(m[4])
            if m[1] == 'inc':
                if_no = increment(if_no)
            regs[m[2]] = f'(ite {test(m[5])} {word(m[3])} {if_no})'
        elif m := re.fullmatch(rf'b\.({cc}) #(\d+)', line):
            delta = int(m[2])
            require(delta > 0 and delta % 4 == 0, 'bad counter branch')
            taken = visit(pc + delta // 4, regs.copy(), flags, reads)
            other = visit(pc + 1, regs.copy(), flags, reads)
            return tuple(f'(ite {test(m[1])} {a} {b})' for a, b in zip(taken, other, strict=True))
        elif line == 'ret':
            return word('w0'), f'(_ bv{reads} 32)'
        else:
            raise ValueError(f'unknown A64 counter instruction {line}')
        return visit(pc + 1, regs, flags, reads)

    result = visit(0, inputs.copy(), {}, 0)
    require(len(seen) == len(code), 'unchecked counter instructions')
    return result


def compare_counter(lib, code):
    spec = (
        declarations(('need',), 32)
        + """
(define-fun expected () (_ BitVec 32)
  (ite (= need #x00000000) #x00000001 (ite (bvule need #x00000004) need #x00000005)))
"""
    )
    return mismatch(lib, evaluate(code, {'w0': 'need'})[0], spec=spec, inputs=('need',), bits=32)


def compare_sample(lib, code):
    observations = ('s0', 's1', 's2', 's3')
    expected, count = '#x00000007', '#x00000004'
    for i, signal in reversed(list(enumerate(observations, 1))):
        stop = f'(bvule {signal} #x00000006)'
        expected = f'(ite {stop} (bvadd {signal} #x00000001) {expected})'
        count = f'(ite {stop} (_ bv{i} 32) {count})'
    result = []
    actual = evaluate(code, {}, observations)
    for expr, want in zip(actual, (expected, count), strict=True):
        spec = declarations(observations, 32) + f'(define-fun expected () (_ BitVec 32) {want})\n'
        result.append(mismatch(lib, expr, spec=spec, inputs=observations, bits=32))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    args = parser.parse_args()
    src = EXAMPLE.read_text(encoding='ascii')
    ir = checked_ir(src, compile_source(src), args.rust)
    sample = Path(__file__).with_name('sample.aid').read_text(encoding='ascii')
    sample_ir = checked_ir(sample, compile_source(sample), args.rust)
    lib = z3_api()
    for level in (1, 2, 3):
        data = emit(ir, 'aarch64', 'obj', level)
        polls = instructions(data, 'try_offer')
        count = instructions(data, 'attempts')
        offer(polls)
        print(
            f'PASS A64 O{level} try_offer: 16 traces, {len(polls)} instructions, exact acquire count and releases'
        )
        witness = compare_counter(lib, count)
        require(not witness, f'retry count diverged: {witness}')
        print(f'PASS A64 O{level} attempts mismatch: UNSAT ({len(count)} instructions)')
        code = instructions(emit(sample_ir, 'aarch64', 'obj', level), 'sample')
        for label, witness in zip(('result', 'acquire count'), compare_sample(lib, code), strict=True):
            require(witness is None, f'sample {label} diverged: {witness}')
            print(f'PASS A64 O{level} sample {label} mismatch: UNSAT ({len(code)} instructions)')
        if level == 2:
            bad = code.copy()
            bad[bad.index('cmp w8, #7')] = 'cmp w8, #8'
            for label, witness in zip(('result', 'acquire count'), compare_sample(lib, bad), strict=True):
                require(witness, f'missed wrong sample {label}')
                print(f'PASS mutant A64 sample {label}: SAT {witness}')
            # Remove the final increment so need > 4 incorrectly returns 4.
            before = 'cinc w0, w8, ne'
            require(before in count, 'exhausted control changed')
            bad = count.copy()
            bad[bad.index(before)] = 'mov w0, #4'
            witness = compare_counter(lib, bad)
            require(witness, 'wrong exhausted code missed')
            print(f'PASS mutant A64 attempts exhausted: SAT {witness}')
            for before, after in [
                ('cbz w8, #20', 'cbnz w8, #20'),
                ('stlr w2, [x1]', 'mov w0, wzr'),
                ('ldar w8, [x3]', 'ldr w8, [x3]'),
                ('str w4, [x0]', 'str w2, [x0]'),
            ]:
                require(before in polls, 'retry control changed')
                bad = polls.copy()
                bad[bad.index(before)] = after
                try:
                    offer(bad)
                except ValueError:
                    pass
                else:
                    raise ValueError(f'missed changed instruction {after}')
            print('PASS A64 try_offer: four altered control or memory operations rejected')


if __name__ == '__main__':
    main()
