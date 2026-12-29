"""Independent symbolic execution of the specific 3x3 and 4x4 AArch64 leaf functions.

Only accept the decoded instruction forms exercised here. Model valid disjoint
outputs, immutable inputs, a private stack and the little-endian Linux ABI.
All jumps must go forward. This is a separate audit, never an emission path.
"""

import argparse
from dataclasses import dataclass, field, replace
import json
from pathlib import Path
import re

from aidllvm import disassemble
from audit import closed
from objectinfo import elf_sections, functions, require
from .agreement import Rejected
from .compiler import build, digest
from .proof import Obligations, bv, joint

MEM = re.compile(r'(ldp|stp|ldr|str) ([qwx](?:\d+|zr))(?:, ([qwx]\d+))?, \[(sp|x\d+)(?:, #(\d+))?\]')


def decode(obj, name, profile):
    closed(obj)
    sections = elf_sections(obj, 'aarch64')
    symbols = list(functions(obj, sections))
    require(len(symbols) == 1, 'one leaf function expected')
    key, binding, idx, start, code = symbols[0]
    require(
        key == name and binding == 1 and sections[idx].flags == 6 and start % 4 == 0, 'unexpected function'
    )
    require(not any(s.kind in (4, 9) and s.info == idx and s.size for s in sections), 'pending relocation')
    rows = disassemble(code, 'aarch64', start, simd=profile)
    require(
        b''.join(raw for _, raw, _ in rows) == code and all(len(b) == 4 for _, b, _ in rows),
        'bad instruction width',
    )
    return tuple(line for _, _, line in rows)


def piece(word, index, width):
    lo = index * width
    return f'((_ extract {lo + width - 1} {lo}) {word})'


def pack(words):
    # Low-addressed lane goes in the least significant bits.
    result = words[-1]
    for v in reversed(words[:-1]):
        result = f'(concat {result} {v})'
    return result


@dataclass
class State:
    regs: dict
    on: str = 'true'
    vectors: dict = field(default_factory=dict)
    stack: dict = field(default_factory=dict)
    frame: int = 0
    compare: tuple | None = None

    def fork(self, active):
        return replace(
            self, on=active, regs=self.regs.copy(), vectors=self.vectors.copy(), stack=self.stack.copy()
        )

    def word(self, operand):
        if operand == 'wzr':
            return bv(0, 32)
        if operand.startswith('#'):
            return bv(int(operand[1:]), 32)
        value = self.regs.get(int(operand[1:]))
        require(operand.startswith('w') and type(value) is str, 'expected a live 32-bit word')
        return value

    def vector(self, dest, word):
        i = int(dest)
        require(0 <= i < 32 and not 8 <= i <= 15, 'unsupported callee-saved vector')
        self.vectors[i] = word

    def spill(self, reg, offset, load):
        size = {'x': 8, 'w': 4}[reg[0]]
        require(offset % size == 0 and 0 <= offset <= self.frame - size, 'stack address outside frame')
        key = offset, size
        if load:
            require(key in self.stack and reg != 'wzr', 'uninitialized stack load')
            self.regs[int(reg[1:])] = self.stack[key]
        else:
            for start, len_ in list(self.stack):
                if start < offset + size and offset < start + len_:
                    del self.stack[start, len_]
            value = self.regs[int(reg[1:])] if reg[0] == 'x' else self.word(reg)
            require(size == 4 or isinstance(value, tuple), 'unexpected wide spill')
            self.stack[key] = value


def memory(q, state, m):
    load = m[1].startswith('ld')
    require(m[1].endswith('p') == bool(m[3]), 'bad pair')
    base = m[4]
    if base != 'sp':
        obj = state.regs.get(int(base[1:]))
        require(isinstance(obj, tuple) and obj[0] == 'pointer', 'not a live pointer')
        name = obj[1]
        view = q.spec.law.views[name]
        require(view.width == 32 and (view.mode == 'loan') == load, 'invalid access mode')
    offset = int(m[5] or 0)
    for reg in (m[2], m[3]):
        if not reg:
            continue
        require(reg[0] == m[2][0], 'mixed register sizes')
        size = {'x': 8, 'w': 4, 'q': 16}[reg[0]]
        if base == 'sp':
            state.spill(reg, offset, load)
        else:
            require(reg[0] != 'x' and offset % 4 == 0 and offset + size <= view.size * 4, 'row bounds')
            keys = [(name, (offset + j) // 4) for j in range(0, size, 4)]
            if load:
                words = [q.inputs[k] for k in keys]
                if size == 4:
                    state.regs[int(reg[1:])] = words[0]
                else:
                    state.vector(reg[1:], q.define(128, pack(words)))
            else:
                for i, key in enumerate(keys):
                    val = state.word(reg) if size == 4 else piece(state.vectors[int(reg[1:])], i, 32)
                    q.writes[key].append((state.on, val))
        offset += size


def neon(q, s, line):
    def lane(v, i, w=32):
        return piece(s.vectors[int(v)], i, w)

    if m := re.fullmatch(r'movi v(\d+)\.2d, #(0x[0-9a-f]+)', line):
        s.vector(m[1], q.define(128, pack([bv(int(m[2], 16), 64)] * 2)))
    elif m := re.fullmatch(r'cmhi v(\d+)\.4s, v(\d+)\.4s, v(\d+)\.4s', line):
        words = [f'(ite (bvugt {lane(m[2], i)} {lane(m[3], i)}) #xffffffff #x00000000)' for i in range(4)]
        s.vector(m[1], q.define(128, pack(words)))
    elif m := re.fullmatch(r'uzp1 v(\d+)\.(8h|16b), v(\d+)\.\2, v(\d+)\.\2', line):
        width = 16 if m[2] == '8h' else 8
        words = [lane(v, i, width) for v in (m[3], m[4]) for i in range(0, 128 // width, 2)]
        s.vector(m[1], q.define(128, pack(words)))
    elif m := re.fullmatch(r'umaxv b(\d+), v(\d+)\.16b', line):
        best = lane(m[2], 0, 8)
        for i in range(1, 16):
            val = lane(m[2], i, 8)
            best = q.define(8, f'(ite (bvugt {val} {best}) {val} {best})')
        s.vector(m[1], q.define(128, f'((_ zero_extend 120) {best})'))
    elif m := re.fullmatch(r'fmov w(\d+), s(\d+)', line):
        s.regs[int(m[1])] = lane(m[2], 0)
    elif m := re.fullmatch(r'(mul|mla) v(\d+)\.4s, v(\d+)\.4s, v(\d+)\.s\[([0-3])\]', line):
        rhs = lane(m[4], int(m[5]))
        columns = []
        for i in range(4):
            value = f'(bvmul {lane(m[3], i)} {rhs})'
            if m[1] == 'mla':
                value = f'(bvadd {lane(m[2], i)} {value})'
            columns.append(q.define(32, value))
        s.vector(m[2], q.define(128, pack(columns)))
    else:
        raise ValueError(f'unsupported A64 instruction {line}')


def simulate(spec, code):
    q = Obligations(spec)
    saved = {i: ('saved', i) for i in range(19, 31)}
    args = {i: ('pointer', v.name) for i, v in enumerate(spec.law.views.values())}
    todo = [(0, State({**saved, **args}))]
    visited = set()
    budget = 4096
    while todo:
        pc, state = todo.pop()
        while True:
            budget -= 1
            require(0 <= pc < len(code) and budget >= 0, 'A64 execution outside budget')
            visited.add(pc)
            line = code[pc]
            pc += 1
            if line == 'ret':
                require(
                    state.frame == 0 and all(state.regs[k] == v for k, v in saved.items()),
                    'unrestored register or SP',
                )
                q.returns.append((state.on, state.word('w0')))
                break
            if match := MEM.fullmatch(line):
                memory(q, state, match)
            elif m := re.fullmatch(r'(sub|add) sp, sp, #(\d+)', line):
                amount = int(m[2])
                require(amount % 16 == 0 and 0 < amount <= 1024, 'bad stack frame')
                if m[1] == 'sub':
                    require(not state.frame, 'nested frame')
                    state.frame = amount
                else:
                    require(state.frame == amount, 'mismatched frame')
                    state.stack.clear()
                    state.frame = 0
            elif m := re.fullmatch(r'mov w(\d+), (w\d+|wzr|#\d+)', line):
                state.regs[int(m[1])] = state.word(m[2])
            elif m := re.fullmatch(r'mov x(\d+), x(\d+)', line):
                state.regs[int(m[1])] = state.regs[int(m[2])]
            elif m := re.fullmatch(r'cmp (w\d+), (#\d+)', line):
                state.compare = state.word(m[1]), state.word(m[2])
            elif m := re.fullmatch(r'subs w(\d+), (w\d+), (#\d+)', line):
                a, b = state.word(m[2]), state.word(m[3])
                state.compare = a, b
                state.regs[int(m[1])] = q.define(32, f'(bvsub {a} {b})')
            elif m := re.fullmatch(r'add w(\d+), (w\d+), (w\d+)', line):
                state.regs[int(m[1])] = q.define(32, f'(bvadd {state.word(m[2])} {state.word(m[3])})')
            elif m := re.fullmatch(r'(mul|madd) w(\d+), (w\d+), (w\d+)(?:, (w\d+))?', line):
                require((m[1] == 'madd') == bool(m[5]), 'unexpected multiply')
                value = f'(bvmul {state.word(m[3])} {state.word(m[4])})'
                if m[5]:
                    value = f'(bvadd {state.word(m[5])} {value})'
                state.regs[int(m[2])] = q.define(32, value)
            elif m := re.fullmatch(r'b #(\d+)', line):
                off = int(m[1])
                require(off and off % 4 == 0, 'unsupported unconditional branch')
                pc += off // 4 - 1
            elif line.startswith(('b.', 'tb')):
                if m := re.fullmatch(r'b\.(hi|hs|lo|ls) #(\d+)', line):
                    require(state.compare, 'missing unsigned compare')
                    left, right = state.compare
                    relation = {'hi': 'bvugt', 'hs': 'bvuge', 'lo': 'bvult', 'ls': 'bvule'}[m[1]]
                    condition = f'({relation} {left} {right})'
                    off = int(m[2])
                else:
                    m = re.fullmatch(r'(tbz|tbnz) (w\d+), #(\d+), #(\d+)', line)
                    require(m and int(m[3]) < 32, 'unexpected test branch')
                    bit = piece(state.word(m[2]), int(m[3]), 1)
                    condition = f'(= {bit} {"#b0" if m[1] == "tbz" else "#b1"})'
                    off = int(m[4])
                require(off and off % 4 == 0, 'unsupported conditional branch')
                taken = q.define(1, joint(state.on, condition))
                todo.append((pc + off // 4 - 1, state.fork(taken)))
                state.on = q.define(1, joint(state.on, f'(not {condition})'))
            else:
                neon(q, state, line)
    require(len(visited) == len(code), 'unchecked instructions in symbol')
    return q.prove()


def controls(spec, code):
    if spec.law.name == 'transform':
        changes = [
            ('cmp w8, #256', 'cmp w8, #255', 'M12'),
            ('mul w11, w11, w8', 'mul w11, w12, w8', 'M12'),
            ('str w8, [x2, #8]', 'str w8, [x2, #4]', 'M12'),
            ('str w8, [x2, #8]', 'str w8, [x2, #12]', 'row bounds'),
        ]
    else:
        changes = [
            ('mul v16.4s, v7.4s, v3.s[0]', 'mul v16.4s, v7.4s, v3.s[1]', 'M12'),
            ('mla v17.4s, v4.4s, v2.s[3]', 'mul v17.4s, v4.4s, v2.s[3]', 'M12'),
            ('tbz w8, #0, #12', 'tbnz w8, #0, #12', 'M12'),
            ('stp q18, q7, [x2, #32]', 'stp q18, q7, [x2, #48]', 'row bounds'),
        ]
    records = []
    for old, new, expected in changes:
        require(code.count(old) == 1, 'missing or ambiguous negative control')
        bad = list(code)
        pos = code.index(old)
        bad[pos] = new
        try:
            simulate(spec, bad)
        except Rejected as ex:
            require(ex.code == expected and 'witness' in ex.detail, 'missing concrete model')
            records.append(dict(index=pos, old=old, new=new, result='sat', **ex.detail))
        except ValueError as ex:
            require(str(ex) == expected, 'wrong control failure')
            records.append(dict(index=pos, old=old, new=new, result=expected))
        else:
            raise ValueError(f'accepted {new}')
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', type=Path)
    parser.add_argument(
        '--export', type=Path, help='new local directory for 16 independent SMT-LIB scripts'
    )
    args = parser.parse_args()
    if args.export:
        args.export.mkdir()
    rows = []
    negatives = []
    for name in ('transform', 'matmul'):
        source = (Path(__file__).parent / 'cases' / f'{name}.aid').read_text(encoding='ascii')
        for opt in range(4):
            for profile in (None, 'neon'):
                checked, files = build(source, target='aarch64', profile=profile, opt=opt, strict=True)
                obj = files['module.o']
                program = decode(obj, name, profile)
                proof = simulate(checked.spec, program)
                label = f'{name}-{profile or "base"}-O{opt}'
                if args.export:
                    (args.export / f'{label}.smt2').write_text(proof.script, encoding='ascii')
                record = proof.summary()
                rows.append(
                    dict(
                        name=name,
                        opt=opt,
                        profile=profile,
                        object_sha256=digest(obj),
                        instructions=len(program),
                        proof=record,
                    )
                )
                print(
                    'PASS',
                    label,
                    len(program),
                    'instructions',
                    len(proof.clauses),
                    'UNSAT',
                    record['bytes'],
                    'bytes',
                    flush=True,
                )
                if opt == 3 and profile == 'neon':
                    negatives.extend(controls(checked.spec, program))
    require(len(rows) == 16 and len(negatives) == 8, 'incomplete control set')
    require(sum(row['proof']['claims'] for row in rows) == 168, 'incorrect proof count')
    require(sum(row['result'] == 'sat' for row in negatives) == 6, 'unexpected control results')
    if args.json:
        with args.json.open('x') as out:
            json.dump(dict(results=rows, controls=negatives), out, indent=2)
            out.write('\n')
    print('PASS 16 ELF symbols, 168 UNSAT, 6 changed listings SAT, 2 out-of-bounds stores rejected')
    print('exit 0')


if __name__ == '__main__':
    main()
