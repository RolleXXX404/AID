#!/usr/bin/env python3
"""Check the A64 leaf functions for ordered record publication.

Only the observed O1..O3 dialect is accepted. Follow every direct branch of the
actual disassembly. Compare input reads, complete rows (including padding),
release order, cursor values, and returned code to independent specifications.
"""

from __future__ import annotations

import argparse
from copy import deepcopy
from dataclasses import dataclass, field
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from aidllvm import emit
from check import compile_source
from verification.frontend import checked_ir
from verification.proof import require, z3_api
from verification.publication import REG, MEMORY, instructions

SOURCES = {'forward': 'protocol', 'dispatch': 'protocol', 'relay': 'contracts', 'fanout': 'contracts'}
WORDS = {
    'tag': 64,
    'expected': 64,
    'payload': 64,
    'mode': 32,
    'flags': 32,
    'kind': 32,
    'head_next': 32,
    'tail_next': 32,
    'audit_next': 32,
}


def bv(n, w=32):
    require(0 <= n < 1 << w, 'bad word')
    return f'(_ bv{n} {w})'


def conjunction(parts):
    return '(and ' + ' '.join(parts) + ')' if parts else 'true'


@dataclass
class State:
    name: str
    regs: dict = field(default_factory=dict)
    flags: dict = field(default_factory=dict)
    path: list = field(default_factory=list)
    reads: list = field(default_factory=list)
    effects: list = field(default_factory=list)
    # A pointer is (0, base name). No pointer arithmetic in this dialect.

    def initialize(self):
        self.regs.update(
            x0=(0, 'input'),
            x1=(0, 'head'),
            w2=(32, 'head_next'),
            x3=(0, 'output'),
            x4=(0, 'tail'),
            w5=(32, 'tail_next'),
        )
        if self.name == 'fanout':
            self.regs.update(x6=(0, 'audit'), x7=(0, 'audit_tail'))
        else:
            self.regs['x6'] = (64, 'expected')
        if self.name == 'dispatch':
            self.regs['w7'] = (32, 'mode')

    @staticmethod
    def width(reg):
        return 64 if reg.startswith('x') else 32

    def get(self, reg):
        if reg in ('xzr', 'wzr'):
            w = self.width(reg)
            return w, bv(0, w)
        require(reg in self.regs, f'unknown register {reg}')
        return self.regs[reg]

    def word(self, operand, w):
        if operand.startswith('#'):
            return bv(int(operand[1:]), w)
        width, term = self.get(operand)
        require(width == w, 'mixed width or pointer')
        return term

    def put(self, reg, value):
        require(not reg.endswith('zr') and value[0] in (0, self.width(reg)), 'bad register write')
        require(value[0] or reg[0] == 'x', 'pointer truncation')
        self.regs.pop(('x' if reg[0] == 'w' else 'w') + reg[1:], None)
        self.regs[reg] = value

    def memory(self, op, reg, base, offset):
        w = self.width(reg)
        if base == 'sp':
            # Additional arguments to fanout in the incoming AAPCS64 area.
            key = {(0, 32): 'audit_next', (8, 64): 'expected'}.get((offset, w))
            require(self.name == 'fanout' and op == 'ldr' and key, 'unrecognized stack access')
            self.put(reg, (w, key))
            return
        width, ptr = self.get(base)
        require(width == 0, 'non-pointer base')
        if op == 'ldr':
            cells = {(0, 64): 'tag'}
            if self.name == 'fanout':
                cells.update({(8, 32): 'kind', (12, 32): 'flags'})
            else:
                cells[8, 64] = 'payload'
            key = cells.get((offset, w))
            require(
                ptr == 'input' and key and not self.effects, 'unexpected read or read after publication'
            )
            self.reads.append(key)
            self.put(reg, (w, key))
            return
        if op == 'stlr':
            require(ptr in ('head', 'tail', 'audit_tail') and w == 32 and offset == 0, 'bad release')
        else:
            require(op in ('str', 'stp') and ptr in ('output', 'audit'), 'unexpected external store')
        self.effects.append(('release' if op == 'stlr' else 'write', ptr, offset, w, self.word(reg, w)))

    def step(self, inst):
        if m := MEMORY.fullmatch(inst):
            op, a, b, base, offset = m.groups()
            require((op == 'stp') == bool(b) and op != 'ldp', 'unexpected memory operation')
            off = int(offset or 0)
            self.memory(op, a, base, off)
            if b:
                require(a[0] == b[0], 'different store-pair widths')
                self.memory(op, b, base, off + self.width(a) // 8)
        elif m := re.fullmatch(rf'mov ({REG}), (#[0-9]+|{REG})', inst):
            dst, src = m.groups()
            w = self.width(dst)
            self.put(dst, (w, self.word(src, w)) if src.startswith('#') else self.get(src))
        elif m := re.fullmatch(rf'cmp ({REG}), (#[0-9]+|{REG})', inst):
            w = self.width(m[1])
            a, b = self.word(m[1], w), self.word(m[2], w)
            self.flags = {
                'eq': f'(= {a} {b})',
                'ne': f'(distinct {a} {b})',
                'lo': f'(bvult {a} {b})',
                'hi': f'(bvugt {a} {b})',
            }
        elif m := re.fullmatch(rf'adds ({REG}), ({REG}), #(\d+)', inst):
            w = self.width(m[1])
            a = self.word(m[2], w)
            result = f'(bvadd {a} {bv(int(m[3]), w)})'
            # b.lo after ADDS means carry clear, i.e. no unsigned overflow.
            self.flags = {'lo': f'(bvuge {result} {a})'}
            self.put(m[1], (w, result))
        elif m := re.fullmatch(rf'cinc ({REG}), ({REG}), eq', inst):
            w = self.width(m[1])
            x = self.word(m[2], w)
            self.put(m[1], (w, f'(ite {self.flags["eq"]} (bvadd {x} {bv(1, w)}) {x})'))
        elif m := re.fullmatch(rf'csel ({REG}), ({REG}), ({REG}), eq', inst):
            w = self.width(m[1])
            a, b = self.word(m[2], w), self.word(m[3], w)
            self.put(m[1], (w, f'(ite {self.flags["eq"]} {a} {b})'))
        else:
            raise ValueError(f'unsupported A64 instruction {inst}')


def paths(name, code):
    require(0 < len(code) < 64, 'unexpected function size')
    entry = State(name)
    entry.initialize()
    work = [(0, entry)]
    seen = set()
    results = []
    while work:
        pc, state = work.pop()
        require(0 <= pc < len(code) and pc not in seen, 'unexpected branch target or shared tail')
        seen.add(pc)
        inst = code[pc]
        if inst == 'ret':
            results.append(state)
        elif m := re.fullmatch(r'b\.(ne|hi|lo) #(\d+)', inst):
            delta = int(m[2])
            require(delta > 0 and delta % 4 == 0 and m[1] in state.flags, 'unsupported branch')
            cond = state.flags[m[1]]
            taken = deepcopy(state)
            taken.path.append(cond)
            state.path.append(f'(not {cond})')
            work.extend([(pc + delta // 4, taken), (pc + 1, state)])
        else:
            state.step(inst)
            work.append((pc + 1, state))
    require(len(seen) == len(code) and results, 'unvisited A64 bytes or no exit')
    return results


def expected(name):
    """Each release must follow all and only the stores of the associated row."""
    same = '(= tag expected)'
    yield '(distinct tag expected)', 21 if name == 'fanout' else 1, ['tag'], []
    if name == 'fanout':
        high = f'(bvugt flags {bv(255)})'
        yield f'(and {same} {high})', 22, ['tag', 'flags'], []
        lane = f'(ite (= kind {bv(1)}) {bv(4)} {bv(2)})'
        delivery = {(0, 64): 'tag', (8, 32): lane, (12, 32): 'flags'}
        audit = {(0, 64): 'tag', (8, 32): lane, (12, 32): 'kind'}
        yield (
            f'(and {same} (not {high}))',
            20,
            ['tag', 'flags', 'kind'],
            [
                ('output', delivery, 'tail', 'tail_next'),
                ('audit', audit, 'audit_tail', 'audit_next'),
                (None, {}, 'head', 'head_next'),
            ],
        )
        return
    ok = same
    reads = ['tag', 'payload']
    value = 'payload'
    if name != 'forward':
        maximum = f'(= payload {bv(2**64 - 1, 64)})'
        yield f'(and {same} {maximum})', 2, reads, []
        ok = f'(and {same} (not {maximum}))'
        value = f'(bvadd payload {bv(1, 64)})'
    if name == 'dispatch':
        flag = f'(ite (= mode {bv(17)}) {bv(17)} {bv(0)})'
        fields = {
            (0, 32): 'mode',
            (4, 32): bv(0),
            (8, 64): 'tag',
            (16, 32): flag,
            (20, 32): bv(0),
            (24, 64): value,
        }
    else:
        fields = {(0, 64): 'tag', (8, 64): value}
    yield ok, 0, reads, [('output', fields, 'tail', 'tail_next'), (None, {}, 'head', 'head_next')]


def outcome(state, path, status, reads, groups):
    if state.reads != reads:
        return 'false'
    tests = [path, f'(= {state.word("w0", 32)} {bv(status)})']
    effects = iter(state.effects)
    for row, fields, cursor, ticket in groups:
        remaining = fields.copy()
        while remaining:
            item = next(effects, None)
            if not item or item[:2] != ('write', row) or item[2:4] not in remaining:
                return 'false'
            tests.append(f'(= {item[4]} {remaining.pop(item[2:4])})')
        release = next(effects, None)
        if not release or release[:4] != ('release', cursor, 0, 32):
            return 'false'
        tests.append(f'(= {release[4]} {ticket})')
    return conjunction(tests) if next(effects, None) is None else 'false'


def solve(lib, name, code):
    exits = paths(name, code)
    lines = ['(set-logic QF_BV)', '(set-option :timeout 5000)']
    for var, w in WORDS.items():
        lines.append(f'(declare-const {var} (_ BitVec {w}))')
    if name == 'fanout':
        lines.append(f'(assert (bvule kind {bv(1)}))')
    if name == 'dispatch':
        lines.append(f'(assert (or (= mode {bv(16)}) (= mode {bv(17)})))')
    tests = []
    for state in exits:
        matches = ' '.join(outcome(state, *case) for case in expected(name))
        tests.append(f'(=> {conjunction(state.path)} (or {matches}))')
    lines.extend([f'(assert (not {conjunction(tests)}))', '(check-sat)'])
    cfg = lib.Z3_mk_config()
    ctx = lib.Z3_mk_context(cfg)
    lib.Z3_del_config(cfg)
    try:
        answer = lib.Z3_eval_smtlib2_string(ctx, '\n'.join(lines).encode('ascii')).strip()
        require(answer in (b'sat', b'unsat'), f'inconclusive result {answer!r}')
        return answer.decode('ascii'), len(exits)
    finally:
        lib.Z3_del_context(ctx)


def mutants(name, code):
    def edit(before, after):
        require(code.count(before) == 1, f'{name}: control instruction changed')
        return [after if line == before else line for line in code]

    yield 'wrong ticket', edit('stlr w2, [x1]', 'stlr w5, [x1]')
    order = code.copy()
    i, j = [k for k, line in enumerate(code) if line.startswith('stlr')][-2:]
    order[i], order[j] = order[j], order[i]
    yield 'out of order', order
    if name == 'dispatch':
        yield 'nonzero padding', edit('stp w8, wzr, [x3]', 'stp w8, w8, [x3]')
    if name == 'relay':
        yield 'wrong increment', edit('adds x8, x8, #1', 'adds x8, x8, #2')
    if name == 'fanout':
        yield 'wrong flags', edit('cmp w9, #255', 'cmp w9, #254')
        yield 'wrong audit lane', edit('stp w11, w10, [x6, #8]', 'stp w10, w10, [x6, #8]')
    if name == 'forward':
        yield 'wrong payload', edit('stp x6, x8, [x3]', 'stp x6, x6, [x3]')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    args = parser.parse_args()
    lib = z3_api()
    for name, folder in SOURCES.items():
        src = (ROOT / 'examples' / folder / f'{name}.aid').read_text(encoding='ascii')
        raw = checked_ir(src, compile_source(src), args.rust)
        for level in (1, 2, 3):
            code = instructions(emit(raw, 'aarch64', 'obj', level), name)
            result, n = solve(lib, name, code)
            require(result == 'unsat', f'bad {name} O{level} effect trace')
            print(f'PASS ordered A64 O{level} {name} mismatch: UNSAT ({n} paths, {len(code)} instructions)')
            if level == 2:
                for fault, mutant in mutants(name, code):
                    require(solve(lib, name, mutant)[0] == 'sat', f'missed control {name}: {fault}')
                    print(f'PASS mutant ordered A64 {name}: SAT {fault}')


if __name__ == '__main__':
    main()
