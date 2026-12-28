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


def counter(code):
    regs = {'w0': 'need'}
    flags = {}

    def word(v):
        return f'(_ bv{int(v[1:])} 32)' if v.startswith('#') else regs[v]

    def increment(x):
        return f'(bvadd {x} #x00000001)'

    reg = r'w(?:[0-9]|1[0-7])'
    for line in code[:-1]:
        if m := re.fullmatch(rf'mov ({reg}), (#\d+)', line):
            regs[m[1]] = word(m[2])
        elif m := re.fullmatch(rf'cmp ({reg}), ({reg}|#\d+)', line):
            x, y = word(m[1]), word(m[2])
            flags = {
                cond: f'({op} {x} {y})' for cond, op in [('lo', 'bvult'), ('hi', 'bvugt'), ('hs', 'bvuge')]
            }
        elif m := re.fullmatch(rf'cinc ({reg}), ({reg}), (lo|hi|hs)', line):
            v = word(m[2])
            regs[m[1]] = f'(ite {flags[m[3]]} {increment(v)} {v})'
        elif m := re.fullmatch(rf'add ({reg}), ({reg}), #1', line):
            regs[m[1]] = increment(word(m[2]))
        elif m := re.fullmatch(rf'cs(el|inc) ({reg}), ({reg}), ({reg}), (lo|hi|hs)', line):
            if_no = word(m[4])
            if m[1] == 'inc':
                if_no = increment(if_no)
            regs[m[2]] = f'(ite {flags[m[5]]} {word(m[3])} {if_no})'
        else:
            raise ValueError(f'unknown A64 counter instruction {line}')
    require(code[-1] == 'ret', 'expected a single terminal return')
    return regs['w0']


def compare_counter(lib, code):
    spec = (
        declarations(('need',), 32)
        + """
(define-fun expected () (_ BitVec 32)
  (ite (= need #x00000000) #x00000001 (ite (bvule need #x00000004) need #x00000005)))
"""
    )
    return mismatch(lib, counter(code), spec=spec, inputs=('need',), bits=32)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    args = parser.parse_args()
    src = EXAMPLE.read_text(encoding='ascii')
    ir = checked_ir(src, compile_source(src), args.rust)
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
        if level == 2:
            bad = [s.replace('#5', '#4') for s in count]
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
