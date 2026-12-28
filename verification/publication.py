#!/usr/bin/env python3
"""Check external writes on all paths of freshly compiled AArch64 functions.

The recognizer knows just the instructions used by these leaf functions. Values
retain their input identity. Decisions cover handle[63:32], modes 0, 1 or other,
and every equality pattern of the four observed and expected CQ words.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from aidllvm import disassemble, emit
from audit import closed
from objectinfo import elf_sections, functions
from verification.aid_core import example_ir


def require(condition, message):
    if not condition:
        raise ValueError(message)


def instructions(data, name):
    """Use the ELF symbol size, and refuse a text section still awaiting relocation."""
    closed(data)
    sections = elf_sections(data, 'aarch64')
    matches = [f for f in functions(data, sections) if f[0] == name]
    require(len(matches) == 1, f'expected one {name} definition')
    _, binding, index, start, code = matches[0]
    require(binding == 1 and sections[index].flags == 6 and start % 4 == 0,
            'expected an aligned global AArch64 function in read-only executable code')
    require(not any(s.kind in (4, 9) and s.info == index and s.size for s in sections),
            'relocations in code section')
    rows = disassemble(code, 'aarch64', start)
    require(all(len(raw) == 4 for _, raw, _ in rows), 'expected fixed-width A64 instructions')
    return [text for _, _, text in rows]


REG = r'[wx](?:[0-9]|1[0-7]|zr)'
MEMORY = re.compile(
    rf'(str|ldr|stp|ldp|stlr) ({REG})(?:, ({REG}))?, '
    r'\[(sp|x[0-9]+)(?:, #([0-9]+))?\]')


class PathState:
    def __init__(self, completion, fits, mode=None, mismatch=None):
        self.completion = completion
        self.mismatch = mismatch
        self.fits = fits
        self.mode = mode
        self.status = 1 if not fits else (2 if mode == 2 else 0)
        self.equal = None
        # The upper half of the 32-bit next argument is intentionally unknown.
        self.regs = {'x0': 'row', 'x1': 'tail', 'w2': 'next', 'xzr': 0, 'wzr': 0}
        if mismatch is not None:
            self.status = (mismatch & -mismatch).bit_length()
            self.regs.update(x0='receipt', x1='head')
            self.regs.update({f'x{3+i}': f'expected{i}' for i in range(4)})
            self.expected = []
        elif completion:
            self.regs['x3'] = 'source'
            self.expected = [f'word{i}' for i in range(4)]
        else:
            self.regs.update(x3='tag', x4='handle', x5='mask')
            self.expected = [28, 'tag', 'handle', 'mask', 0, 0, 0, 0]
            if mode is not None:
                self.regs['w6'] = 'mode'
                if mode == 1:
                    self.expected[0], self.expected[3] = 29, 0
        self.depth = self.frame = 0
        self.stack = {}
        self.reads = []
        self.writes = []
        self.released = False
        self.visited = set()

    def read(self, reg):
        require(reg in self.regs, f'undefined register or unproven width: {reg}')
        return self.regs[reg]

    def assign(self, reg, value):
        require(reg not in ('xzr', 'wzr'), 'discarded register result')
        # A W write zero-extends to X. Only constants and next have known low bits.
        self.regs.pop('x' + reg[1:], None)
        self.regs.pop('w' + reg[1:], None)
        self.regs[reg] = value
        if reg[0] == 'w':
            self.regs['x' + reg[1:]] = value
        if isinstance(value, int):
            self.regs['w' + reg[1:]] = value & 0xffff_ffff

    def memory(self, op, reg, base, offset):
        size = 8 if reg[0] == 'x' else 4
        require(offset % size == 0, 'unaligned access')
        if base == 'sp':
            require(offset + size <= self.depth, 'access outside stack frame')
            location = offset, size
            if op == 'str':
                require(all(pos + width <= offset or offset + size <= pos
                            for pos, width in self.stack), 'overlapping spills')
                self.stack[location] = self.read(reg)
            else:
                require(op == 'ldr' and location in self.stack, 'invalid stack reload')
                self.assign(reg, self.stack[location])
            return
        pointer = self.read(base)
        require(not self.released, 'external memory access after release')
        if pointer == 'receipt':
            require(op == 'ldr' and size == 8 and offset < 32 and offset == 8 * len(self.reads),
                    'unexpected receipt access')
            self.reads.append(offset // 8)
            self.assign(reg, f'word{offset // 8}')
        elif pointer == 'head':
            require(op == 'stlr' and size == 4 and offset == 0 and self.read(reg) == 'next',
                    'incorrect head acknowledgement')
            require(self.status == 0 and len(self.reads) == 4, 'early or invalid consumption')
            self.released = True
        elif pointer == 'source':
            require(op in ('ldr', 'ldp') and size == 8 and offset < 32, 'invalid completion read')
            require(not self.writes, 'source read after first write')
            self.reads.append(offset // 8)
            self.assign(reg, f'word{offset // 8}')
        elif pointer == 'row':
            require(op in ('str', 'stp') and size == 8, 'invalid row access')
            require(self.status == 0, 'row write on cancellation')
            index = offset // size
            require(index < len(self.expected) and index not in self.writes, 'extra row write')
            require(self.read(reg) == self.expected[index], f'wrong value in word {index}')
            self.writes.append(index)
        else:
            require(pointer == 'tail' and op == 'stlr' and size == 4 and offset == 0,
                    'tail must be a release store of u32')
            require(self.status == 0 and len(self.writes) == len(self.expected), 'early or invalid release')
            require(self.read(reg) == 'next', 'tail must receive the next ticket')
            self.released = True

    def execute(self, code):
        pc = 0
        while True:
            require(0 <= pc < len(code) and pc not in self.visited, 'invalid branch or cycle')
            self.visited.add(pc)
            inst = code[pc]
            delta = 4
            if inst == 'ret':
                require(self.depth == 0, 'unbalanced stack on return')
                require(self.read('w0') == self.status, 'incorrect return status')
                require(self.released == (self.status == 0), 'missing or unexpected release')
                n = (self.status or 4) if self.mismatch is not None else (4 if self.completion else 0)
                require(sorted(self.reads) == list(range(n)),
                        'unexpected source reads')
                return
            if m := re.fullmatch(r'(sub|add) sp, sp, #([0-9]+)', inst):
                amount = int(m[2])
                require(amount > 0 and amount % 16 == 0, 'invalid frame alignment')
                if m[1] == 'sub':
                    require(self.frame == 0, 'multiple stack frames')
                    self.depth = self.frame = amount
                else:
                    require(self.depth == amount, 'unexpected stack adjustment')
                    self.depth = 0
            elif m := re.fullmatch(rf'mov ({REG}), (#[0-9]+|{REG})', inst):
                src = m[2]
                if src.startswith('#'):
                    value = int(src[1:])
                    require(value in (0, 1, 2, 3, 4, 28, 29), 'unexpected immediate')
                else:
                    require(src[0] == m[1][0], 'mixed move widths')
                    value = self.read(src)
                self.assign(m[1], value)
            elif m := re.fullmatch(r'lsr (x(?:[0-9]|1[0-7])), (x[0-9]+), #32', inst):
                require(self.read(m[2]) == 'handle', 'unexpected handle test')
                self.assign(m[1], 'upper_handle')
            elif m := re.fullmatch(r'(cbz|cbnz) ([wx][0-9]+), #(-?[0-9]+)', inst):
                test = self.read(m[2])
                require(test in ('upper_handle', 'mode'), 'unmodeled branch condition')
                zero = self.fits if test == 'upper_handle' else self.mode == 0
                if (m[1] == 'cbz') == zero:
                    delta = int(m[3])
            elif m := re.fullmatch(r'(?:cmp|subs (w(?:[0-9]|1[0-7])),) (w[0-9]+), #1', inst):
                require(self.read(m[2]) == 'mode', 'unexpected mode comparison')
                self.equal = self.mode == 1
                if m[1]:
                    self.assign(m[1], 'mode_minus_one')
            elif m := re.fullmatch(r'(?:cmp|subs (x(?:[0-9]|1[0-7])),) (x[0-9]+), (x[0-9]+)', inst):
                require(self.mismatch is not None and self.reads, 'unexpected comparison')
                index = self.reads[-1]
                operands = {self.read(m[2]), self.read(m[3])}
                require(operands == {f'word{index}', f'expected{index}'}, 'wrong receipt comparison')
                self.equal = not (self.mismatch & (1 << index))
                if m[1]:
                    self.assign(m[1], 'word_difference')
            elif m := re.fullmatch(r'b\.(eq|ne) #(-?[0-9]+)', inst):
                require(self.equal is not None, 'branch without a known comparison')
                if (m[1] == 'eq') == self.equal:
                    delta = int(m[2])
            elif m := re.fullmatch(r'b #(-?[0-9]+)', inst):
                delta = int(m[1])
            elif m := MEMORY.fullmatch(inst):
                op, first, second, base, raw_offset = m.groups()
                offset = int(raw_offset or 0)
                require((op in ('stp', 'ldp')) == bool(second), 'wrong memory operands')
                self.memory(op, first, base, offset)
                if second:
                    require(first[0] == second[0] == 'x', 'unexpected pair width')
                    self.memory(op, second, base, offset + 8)
            else:
                raise ValueError(f'unreviewed instruction: {inst}')
            require(delta % 4 == 0, 'unaligned branch target')
            pc += delta // 4


def check_paths(name, code):
    require(name in ('post_signal', 'post_completion', 'post_notify', 'accept_cqe'), 'unsupported ABI')
    if name == 'accept_cqe':
        paths = [PathState(False, True, mismatch=mask) for mask in range(16)]
    elif name == 'post_completion':
        paths = [PathState(True, True)]
    else:
        # 2 denotes the entire class of u32 values distinct from both 0 and 1.
        modes = (0, 1, 2) if name == 'post_notify' else (None,)
        paths = [PathState(False, fits, mode) for fits in (True, False) for mode in modes]
    for path in paths:
        path.execute(code)
    require(set.union(*(p.visited for p in paths)) == set(range(len(code))), 'unexamined instruction')
    return max(path.frame for path in paths)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true', help='use the checked Rust front end')
    args = parser.parse_args()
    for module, name in [('ring', 'post_signal'), ('queue', 'post_completion'),
                         ('notify', 'post_notify'), ('completion', 'accept_cqe')]:
        ir = example_ir(module, 'aarch64', rust=args.rust)
        for opt in range(4):
            obj = emit(ir, 'aarch64', 'obj', opt)
            code = instructions(obj, name)
            frame = check_paths(name, code)
            print(f'PASS AArch64 O{opt} {name}: {len(code)} instructions, '
                  f'frame={frame}, all paths checked', flush=True)


if __name__ == '__main__':
    main()
