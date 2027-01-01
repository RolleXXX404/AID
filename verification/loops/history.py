"""Replay independent observations against unmodified AArch64 loop symbols.

This covers a small, explicit integer instruction subset and sequential inputs.
Unsupported opcodes, extra reads, unknown data or unvisited bytes are errors.
"""

import argparse
from itertools import product
from pathlib import Path
import re

from aidllvm import emit
from check import compile_source
from model import run
from objectinfo import require
from verification.frontend import ROOT, checked_ir
from verification.publication import instructions

U32 = (1 << 32) - 1
U64 = (1 << 64) - 1
FIRST = 1 << 41
SECOND = 1 << 42
SIGNAL = 1 << 43
PAYLOAD = 0xCAFEF00D
WORDS = [(17 + 0x9E3779B9 * i) & U32 for i in range(32)]
MODES = ('keep', '2', '4', '8', '16', 'auto')


def branches(prefix=(), other=()):
    for j in range(3):
        wait = prefix + (0,) * j
        yield [*wait, U32], list(other)  # early return from the inner body
        live = wait + (1,)
        yield list(live), [*other, U32]
        if len(other) == 2:
            yield list(live), [*other, 0]
        else:
            yield from branches(live, other + (0,))
    yield [*prefix, 0, 0, 0], list(other)


def histories(name):
    if name == 'sample256':
        for position in range(256):
            for value in range(7):
                yield ([7 if i % 2 else U32 for i in range(position)] + [value],)
        yield ([U32] * 256,)
    elif name == 'poll_count':
        for n in [*range(34), U32, 1 << 32, (1 << 32) + 7, U64]:
            yield ([n],)
    elif name == 'route':
        for position, value, path in product(range(9), (1, U32), (0, 17, U32)):
            yield ([0] * position + [value], [path])
        yield ([0] * 9, [])
    elif name == 'try_offer':
        for steps in product((0, U32), repeat=4):
            yield (list(steps),)
    elif name == 'nested_poll':
        yield from branches()
    else:
        raise ValueError(name)


def reference(module, name):
    cases = []
    for histories_ in histories(name):
        arguments = [dict(reads=h) for h in histories_]
        if name == 'try_offer':
            arguments = [dict(row=[11], tail=U32, next=0), *arguments, PAYLOAD]
        elif name == 'poll_count':
            arguments.append(WORDS)
        result = run(module, name, arguments)
        order = []
        for item in result['events']:
            if item[0] == 'cancel':
                continue  # no write or cursor action in the object
            order.append(tuple(item))
        cases.append((histories_, result['result'], order))
    return cases


def decoded(code):
    result = []
    for line in code:
        op, _, tail = line.partition(' ')
        args = tuple(tail.split(', ')) if tail else ()
        if op in ('ldr', 'ldp'):
            m = re.fullmatch(
                r'(w\d+)(?:, (w\d+))?, \[(x\d+)(?:, #(-?\d+)|, (x\d+), lsl #2)?\](?:, #(\d+))?', tail
            )
            require(m and (op == 'ldp') == bool(m[2]), f'unsupported load {line}')
            args = m.groups()
        result.append((op, args))
    return result


def trace(program, name, observations, seen):
    registers = {0: FIRST}
    sources = {FIRST: ('s', 0, 32)}
    if name == 'poll_count':
        registers[1] = SECOND
        sources[FIRST] = ('s', 0, 64)
    elif name in ('route', 'nested_poll', 'wait_both', 'wait_either'):
        registers[1] = SECOND
        names = ('ready', 'path') if name == 'route' else ('a', 'b')
        sources = {FIRST: (names[0], 0, 32), SECOND: (names[1], 1, 32)}
    elif name == 'try_offer':
        registers.update({1: SECOND, 2: 0, 3: SIGNAL, 4: PAYLOAD})
        sources = {SIGNAL: ('ready', 0, 32)}

    def mask(reg):
        return U32 if reg[0] == 'w' else U64

    def read(arg):
        if arg.startswith('#'):
            return int(arg[1:], 0)
        if arg in ('xzr', 'wzr'):
            return 0
        require(arg[0] in 'wx' and arg[1:].isdigit(), 'unknown operand')
        reg = int(arg[1:])
        require(reg in registers, f'uninitialized {arg}')
        return registers[reg] & mask(arg)

    def write(reg, value):
        require(reg[0] in 'wx' and reg[1:].isdigit(), 'unexpected register')
        registers[int(reg[1:])] = value & mask(reg)

    cursor = [0] * len(observations)
    events = []
    pc = 0
    zero = carry = None
    for _ in range(4096):
        require(0 <= pc < len(program), f'{name} bad branch')
        seen.add(pc)
        op, args = program[pc]
        target = pc + 1
        if op == 'ret':
            require(not args, 'unexpected return register')
            return read('w0'), events
        if op == 'mov':
            write(args[0], read(args[1]))
        elif op == 'eor':
            dest, a, b = args
            write(dest, read(a) ^ read(b))
        elif op == 'cset':
            dest, cond = args
            require(zero is not None and cond in ('eq', 'ne'), 'unknown cset condition')
            write(dest, int(zero == (cond == 'eq')))
        elif op == 'ldar':
            reg, operand = args
            require(operand.startswith('[x') and operand.endswith(']'), 'bad acquire address')
            ptr = read(operand[1:-1])
            require(ptr in sources, 'wrong signal address')
            signal, index, width = sources[ptr]
            require(
                mask(reg) == (1 << width) - 1 and cursor[index] < len(observations[index]),
                'extra or wrong acquire',
            )
            write(reg, observations[index][cursor[index]])
            cursor[index] += 1
            events.append(('acquire', signal))
        elif op in ('ldr', 'ldp'):
            first, second, base, offset, scaled, post = args
            require(
                name == 'poll_count' and events and events[0] == ('acquire', 's'),
                'speculative or non-atomic read',
            )
            address = read(base) + int(offset or 0) + (read(scaled) * 4 if scaled else 0)
            for reg in (first, second):
                if not reg:
                    continue
                pos, align = divmod(address - SECOND, 4)
                require(not align and 0 <= pos < len(WORDS), 'invalid data address')
                write(reg, WORDS[pos])
                events.append(('read', 'a', pos))
                address += 4
            if post:
                write(base, read(base) + int(post))
        elif op in ('str', 'stlr'):
            reg, operand = args
            require(
                name == 'try_offer'
                and mask(reg) == U32
                and operand.startswith('[x')
                and operand.endswith(']'),
                'unknown write',
            )
            ptr = read(operand[1:-1])
            if op == 'str':
                require(ptr == FIRST and read(reg) == PAYLOAD, 'wrong publication')
                events.append(('write', 'q', 0))
            else:
                require(ptr == SECOND and read(reg) == 0, 'wrong release')
                events.append(('release', 'q', 0))
        elif op in ('cmp', 'cmn'):
            left, right = args
            a, b = read(left), read(right)
            if op == 'cmp':
                zero, carry = a == b, a >= b
            else:
                zero, carry = (a + b) & mask(left) == 0, a + b > mask(left)
        elif op in ('add', 'sub', 'subs', 'ands', 'orr'):
            reg, x, y, *shift = args
            require(not shift or (op == 'add' and shift == ['lsl #2']), 'unknown shifted operation')
            a, b = read(x), read(y) << (2 if shift else 0)
            if op in ('sub', 'subs'):
                value = a - b
                if op == 'subs':
                    zero, carry = (value & mask(reg)) == 0, a >= b
            elif op == 'ands':
                value = a & b
                zero, carry = value == 0, False
            elif op == 'orr':
                value = a | b
            else:
                value = a + b
            write(reg, value)
        elif op in ('b', 'b.eq', 'b.ne', 'b.hi', 'b.hs', 'b.lo', 'cbz', 'cbnz', 'tbz', 'tbnz'):
            if op == 'b':
                take = True
            elif op.startswith('cb'):
                take = (read(args[0]) == 0) == (op == 'cbz')
            elif op.startswith('tb'):
                take = bool(read(args[0]) & (1 << read(args[1]))) == (op == 'tbnz')
            else:
                require(zero is not None and carry is not None, 'branch with unknown flags')
                take = {
                    'b.eq': zero,
                    'b.ne': not zero,
                    'b.hi': carry and not zero,
                    'b.hs': carry,
                    'b.lo': not carry,
                }[op]
            offset = read(args[-1])
            require(offset % 4 == 0, 'unaligned branch')
            if take:
                target = pc + offset // 4
        else:
            raise ValueError(f'unknown AArch64 instruction {op} {args}')
        pc = target
    raise ValueError('loop exceeded instruction budget')


def compare(code, name, cases):
    seen = set()
    program = decoded(code)
    for streams, expected, events in cases:
        got, observed = trace(program, name, streams, seen)
        if name == 'poll_count':
            require(observed[0] == events[0], 'wrong capture order')
            observed[1:] = sorted(observed[1:])  # ordinary independent loads may be scheduled in pairs
        require((got, observed) == (expected, events), f'{name} mismatch for {streams}')
    require(len(seen) == len(code), f'uncovered instructions in {name}: {set(range(len(code))) - seen}')


def negative(code, name, cases):
    # Corrupt only the copy of the decoded listing passed to the test oracle.
    if name == 'try_offer':
        bad = [s.replace('stlr ', 'str ') for s in code]
    elif name == 'sample256':
        bad = [s.replace('b.lo ', 'b.hs ') for s in code]
    else:
        bad = [s.replace('ldar ', 'ldr ') for s in code]
    require(bad != code, 'negative control did not change any instruction')
    try:
        compare(bad, name, cases)
    except ValueError:
        return
    raise ValueError(f'{name} accepted negative control')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    args = parser.parse_args()
    sources = [
        ((ROOT / 'examples/systems/retry.aid').read_text(), ['try_offer']),
        (
            (Path(__file__).with_name('protocol.aid')).read_text(),
            ['sample256', 'poll_count', 'route', 'nested_poll'],
        ),
    ]
    unique = set()
    total = checks = 0
    for source, names in sources:
        module = compile_source(source, loops='keep')
        cases = {name: reference(module, name) for name in names}
        print('model', {name: len(rows) for name, rows in cases.items()}, flush=True)
        for mode in MODES:
            raw = checked_ir(source, module, args.rust, loops=mode)
            for opt in (1, 2, 3):
                obj = emit(raw, 'aarch64', 'obj', opt)
                for name in names:
                    code = tuple(instructions(obj, name))
                    if (name, code) not in unique:
                        compare(code, name, cases[name])
                        unique.add((name, code))
                        checks += len(cases[name])
                    if mode == 'keep' and opt == 2:
                        negative(code, name, cases[name])
                    total += 1
            print(f'PASS AArch64 {mode} O1-O3 {names}', flush=True)
    print(
        f'PASS {total} symbols, {len(unique)} distinct listings, {checks} trace comparisons, 5 negative controls'
    )
    print('exit 0')


if __name__ == '__main__':
    main()
