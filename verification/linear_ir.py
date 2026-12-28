#!/usr/bin/env python3
"""Check the ordered traces of the two live AID entry points before optimization.

The input dialect is intentionally small. An edge carries the branch predicate,
a typed SSA environment and the complete read/write/release history. A phi is
resolved against the actual predecessor, including the exit of a nested guard.
"""
from __future__ import annotations

import argparse
import ctypes as C
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from aidllvm import emit
from audit import closed
from verification.aid_core import example_ir
from verification.native import native_target
from verification.proof import mismatch, require, z3_api

SQ = 'post_notify'
CQ = 'accept_cqe'
HEADERS = {
    SQ: 'define i32 @post_notify(ptr %p0, ptr %p0tail, i32 %p0next, i64 %p1, i64 %p2, i64 %p3, i32 %p4) "no-builtins" {',
    CQ: 'define i32 @accept_cqe(ptr %p0, ptr %p0head, i32 %p0next, i64 %p1, i64 %p2, i64 %p3, i64 %p4) {',
}
ARGS = {
    SQ: ('tag', 'handle', 'mask', 'mode'),
    CQ: ('expected_tag', 'status_flags', 'v0', 'v1'),
}
WORDS = ('row0', 'row1', 'row2', 'row3')
NEXT = '((_ extract 31 0) next_ticket)'
ATOM = r'(?:%[pv][0-9]+|%p0next|0|[1-9][0-9]{0,19})'
COMPARE = re.compile(rf'icmp (eq|ule) i(32|64) ({ATOM}), ({ATOM})')
PHI = re.compile(rf'phi i64 \[ ({ATOM}), %(b[0-9]+) \], \[ ({ATOM}), %(b[0-9]+) \]')
ADDRESS = re.compile(r'getelementptr i64, ptr %p0, i(?:32|64) ([0-7])')
LOAD = re.compile(r'load volatile i64, ptr (%v[0-9]+), align 8')
STORE = re.compile(rf'store i64 ({ATOM}), ptr (%v[0-9]+), align 8')
RELEASE = re.compile(rf'store atomic i32 ({ATOM}), ptr %p0(head|tail) release, align 4')
BRANCH = re.compile(r'br i1 (%v[0-9]+), label %(b[0-9]+), label %(b[0-9]+)')
JUMP = re.compile(r'br label %(b[0-9]+)')
RETURN = re.compile(rf'ret i32 ({ATOM})')


def bv(value, width):
    require(0 <= value < 1 << width, 'out of range literal')
    return f'(_ bv{value} {width})'


@dataclass
class Trace:
    guard: str
    status: str
    # Effect identity includes row offset. Reads have no value operand.
    events: list[tuple[str, str | None]]


def paths(ir, name):
    lines = [line.strip() for line in ir.splitlines() if line.strip()]
    require(len(lines) in range(3, 257) and lines[:2] == [HEADERS[name], 'entry:']
            and lines[-1] == '}', 'unexpected IR signature or size')
    blocks = {}
    definitions = set()
    for line in lines[1:-1]:
        if re.fullmatch(r'(entry|b[0-9]+):', line):
            label = line[:-1]
            require(label not in blocks, 'duplicate block')
            blocks[label] = []
        else:
            if line.startswith('%'):
                key = line.split()[0]
                require(re.fullmatch(r'%v[0-9]+', key) and key not in definitions, 'bad SSA definition')
                definitions.add(key)
            blocks[label].append(line)
    scalars = {f'%p{i}': (64, arg) for i, arg in enumerate(ARGS[name], 1)}
    if name == SQ:
        scalars['%p4'] = (32, '((_ extract 31 0) mode)')
    scalars['%p0next'] = (32, NEXT)
    pending = {'entry': [(None, 'true', scalars, [])]}
    traces = []
    visited = set()
    edges = 0

    for label, block in blocks.items():
        incoming = pending.pop(label, [])
        require(block and incoming, 'missing, unreachable or empty block')
        visited.add(label)
        predecessors = {edge[0] for edge in incoming}
        for pred, guard, old, history in incoming:
            env, events = old.copy(), history.copy()

            def value(key, width, bindings=env):
                if key.isdecimal():
                    return bv(int(key), width)
                require(key in bindings and bindings[key][0] == width, f'invalid use of {key}')
                return bindings[key][1]

            allow_phi = True
            for line in block[:-1]:
                dest, sep, rhs = line.partition(' = ')
                require(not sep or re.fullmatch(r'%v[0-9]+', dest), 'invalid assignment')
                if not sep:
                    if m := STORE.fullmatch(line):
                        require(name == SQ, 'write into completion data')
                        events.append((f'write{value(m[2], "address")}', value(m[1], 64)))
                    elif m := RELEASE.fullmatch(line):
                        require(m[2] == ('head' if name == CQ else 'tail'), 'wrong cursor')
                        events.append((m[2], value(m[1], 32)))
                    else:
                        raise ValueError(f'unknown effect {line}')
                elif m := PHI.fullmatch(rhs):
                    require(allow_phi and {m[2], m[4]} == predecessors and len(predecessors) == 2,
                            'incorrect phi edges or position')
                    env[dest] = (64, value(m[1] if pred == m[2] else m[3], 64, old))
                    continue
                elif m := COMPARE.fullmatch(rhs):
                    op, width, left, right = m.groups()
                    a, b = value(left, int(width)), value(right, int(width))
                    test = '=' if op == 'eq' else 'bvule'
                    env[dest] = (1, f'({test} {a} {b})')
                elif m := ADDRESS.fullmatch(rhs):
                    index = int(m[1])
                    require(index < (4 if name == CQ else 8), 'word outside row')
                    env[dest] = ('address', index)
                elif m := LOAD.fullmatch(rhs):
                    require(name == CQ, 'load from submission data')
                    index = value(m[1], 'address')
                    events.append((f'read{index}', None))
                    env[dest] = (64, WORDS[index])
                else:
                    raise ValueError(f'unknown instruction {line}')
                allow_phi = False

            term = block[-1]
            if m := RETURN.fullmatch(term):
                traces.append(Trace(guard, value(m[1], 32), events))
                continue
            if m := JUMP.fullmatch(term):
                targets = [(m[1], guard)]
            elif m := BRANCH.fullmatch(term):
                require(m[2] != m[3], 'duplicate branch edge')
                cond = value(m[1], 1)
                targets = [(m[2], f'(and {guard} {cond})'), (m[3], f'(and {guard} (not {cond}))')]
            else:
                raise ValueError(f'unknown terminator {term}')
            for target, path in targets:
                edges += 1
                require(target not in visited and edges <= 128, 'cycle, backward edge or path limit')
                pending.setdefault(target, []).append((label, path, env, events))
    require(traces and not pending, 'incomplete graph')
    return traces


def contract(name):
    if name == SQ:
        fits = '(= ((_ extract 63 32) handle) #x00000000)'
        signal = '(= ((_ extract 31 0) mode) #x00000000)'
        wait = '(= ((_ extract 31 0) mode) #x00000001)'
        yield Trace(f'(not {fits})', bv(1, 32), [])
        yield Trace(f'(and {fits} (not (or {signal} {wait})))', bv(2, 32), [])
        for mode, opcode, arg in [(signal, 28, 'mask'), (wait, 29, bv(0, 64))]:
            words = [bv(opcode, 64), 'tag', 'handle', arg] + [bv(0, 64)] * 4
            writes = [(f'write{i}', word) for i, word in enumerate(words)]
            yield Trace(f'(and {fits} {mode})', bv(0, 32), writes + [('tail', NEXT)])
    else:
        prefix, reads = 'true', []
        for i, (word, expected) in enumerate(zip(WORDS, ARGS[name], strict=True)):
            reads.append((f'read{i}', None))
            test = f'(= {word} {expected})'
            yield Trace(f'(and {prefix} (not {test}))', bv(i + 1, 32), reads.copy())
            prefix = f'(and {prefix} {test})'
        yield Trace(prefix, bv(0, 32), reads + [('head', NEXT)])


def violation(ir, name):
    actual = paths(ir, name)
    expected = list(contract(name))
    failures = ['(not (or ' + ' '.join(trace.guard for trace in actual) + '))']
    for trace in actual:
        matches = []
        for spec in expected:
            if [key for key, _ in trace.events] != [key for key, _ in spec.events]:
                continue
            terms = [spec.guard, f'(= {trace.status} {spec.status})']
            for (_, left), (_, right) in zip(trace.events, spec.events, strict=True):
                if left is not None:
                    terms.append(f'(= {left} {right})')
            matches.append('(and ' + ' '.join(terms) + ')')
        allowed = '(or ' + ' '.join(matches) + ')' if matches else 'false'
        failures.append(f'(and {trace.guard} (not {allowed}))')
    return '(ite (or ' + ' '.join(failures) + ') (_ bv1 64) (_ bv0 64))'


def counterexample(lib, ir, name):
    # Also validate both deliberate mutations with the real LLVM parser/SSA verifier.
    emit(ir, 'aarch64', 'ir', 0)
    inputs = ARGS[name] + (('next_ticket',) if name == SQ else WORDS + ('next_ticket',))
    spec = '(set-option :timeout 5000)\n(set-logic QF_BV)\n'
    spec += ''.join(f'(declare-const {key} (_ BitVec 64))\n' for key in inputs)
    spec += '(define-fun expected () (_ BitVec 64) (_ bv0 64))\n'
    return mismatch(lib, violation(ir, name), spec=spec, inputs=inputs)


def replay(original, altered, name, witness):
    """Reproduce both specific SAT controls on a native host with independent rows."""
    data = {k: int(v, 16) for k, v in (pair.split('=') for pair in witness.split())}
    require(data['actual'] == 1 and data['expected'] == 0, 'bad violation flag')
    args = [data[k] for k in ARGS[name]]
    ticket = data['next_ticket'] & 0xffff_ffff
    before = (ticket - 1) & 0xffff_ffff
    u32, u64 = C.c_uint32, C.c_uint64
    if name == SQ:
        tag, handle, mask, mode = args
        mode &= 0xffff_ffff
        require(handle <= 0xffff_ffff and mode in (0, 1), 'invalid opcode witness')
        initial = [0xabab_abab_abab_abab] * 8
        fields = [tag, handle, mask if mode == 0 else 0, 0, 0, 0, 0]
        expected = [(0, ticket, [28 + mode, *fields]), (0, ticket, [29 - mode, *fields])]
    else:
        initial = [data[k] for k in WORDS]
        require(initial[0] != args[0], 'invalid tag witness')
        expected = [(1, before, initial), (1, ticket, initial)]

    ir = original + '\n' + altered.replace(f'@{name}(', '@altered(')
    target = native_target()
    with tempfile.TemporaryDirectory(prefix='aid-witness-') as tmp:
        for opt in (0, 2):
            obj = emit(ir, target, 'obj', opt, pic=True)
            closed(obj)
            binary = Path(tmp) / f'comparison{opt}.so'
            (Path(tmp) / 'comparison.o').write_bytes(obj)
            subprocess.run(['cc', '-shared', 'comparison.o', '-o', binary],
                           cwd=tmp, check=True, timeout=30)
            pair = C.CDLL(str(binary))
            for fn, want in zip((getattr(pair, name), pair.altered), expected, strict=True):
                fn.argtypes = [C.POINTER(u64), C.POINTER(u32), u32, u64, u64, u64,
                               u32 if name == SQ else u64]
                fn.restype = u32
                row = (u64 * len(initial))(*initial)
                cursor = u32(before)
                status = fn(row, C.byref(cursor), ticket, *args)
                require((status, cursor.value, list(row)) == want, f'{name} witness failed at O{opt}')
    print(f'PASS {name} witness: original and mutant reproduced on {target} O0 and O2')


def check(lib, ir, name, *, original=None):
    witness = counterexample(lib, ir, name)
    if original is not None:
        require(witness is not None, 'missed a corrupted event trace')
        print(f'PASS mutant {name} trace: SAT {witness}')
        replay(original, ir, name, witness)
    else:
        require(witness is None, f'{name} event mismatch: {witness}')
        print(f'PASS {name} event mismatch: UNSAT (status, ordered accesses, words and cursor)')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true', help='check Rust IR after cross-validation')
    args = parser.parse_args()
    lib = z3_api()
    sq = example_ir('notify', 'aarch64', rust=args.rust)
    cq = example_ir('completion', 'aarch64', rust=args.rust)
    check(lib, sq, SQ)
    check(lib, cq, CQ)
    swapped, count = re.subn(r'phi i64 \[ 28, (%b\d+) \], \[ 29, (%b\d+) \]',
                             r'phi i64 [ 29, \1 ], [ 28, \2 ]', sq)
    require(count == 1, 'expected one opcode phi')
    check(lib, swapped, SQ, original=sq)
    require(cq.count('ret i32 1\n') == 1, 'expected one tag refusal')
    early = cq.replace('ret i32 1\n', 'store atomic i32 %p0next, ptr %p0head release, align 4\n  ret i32 1\n')
    check(lib, early, CQ, original=cq)


if __name__ == '__main__':
    main()
