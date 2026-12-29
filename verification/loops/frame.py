"""Replay both FrameGate retries and all three linear publications on decoded AArch64."""

from itertools import product
import json
import re

from aidllvm import emit_bundle
from check import compile_source
from loopir import Selection
from model import run
from objectinfo import require
from verification.frontend import ROOT, checked_ir
from verification.publication import instructions

LAB = ROOT / 'verification/lab'
MODES = (
    'expand',
    'auto',
    'keep',
    '2',
    Selection.parse('expand', ['60:5=keep']),
    Selection.parse('keep', ['53:5=2']),
    Selection.parse('keep', ['60:5=expand']),
)
FIELDS = {
    'cmd': {0: ('frame', 'x'), 8: ('surface', 'x'), 16: ('target', 'x')},
    'log': {0: ('frame', 'x'), 8: ('buffer_id', 'w'), 12: ('plane_id', 'w')},
}


def cases(module, fixture):
    for ready in product((0, 1, 2, 99), repeat=4):
        for route in product((0, 1, 99), repeat=3):
            args = [*fixture[:3], dict(reads=list(ready)), dict(reads=list(route)), *fixture[5:]]
            result = run(module, 'queue_frame', args)
            expected = []
            for event in result['events']:
                op, name, *field = event
                if op in ('retain', 'cancel'):
                    continue
                if op == 'write':
                    event = [*event, result['slots'][name]['row'][field[0]]]
                expected.append(tuple(event))
            yield {'ready': ready, 'route': route}, (result['result'], expected)


def execute(code, fixture, streams, seen):
    # The first eight physical arguments are in x0..x7. Stack arguments
    # occupy eight-byte slots. Keep pointer identities distinct from words.
    req, cmd, log, _, _, surfaces, targets = fixture
    regs = {
        0: 'req',
        1: 'req.head',
        2: req['next'],
        3: 'cmd',
        4: 'cmd.tail',
        5: cmd['next'],
        6: 'log',
        7: 'log.tail',
    }
    stack = {0: log['next'], 8: 'ready', 16: 'route', 24: 'surfaces', 32: 'targets'}
    counts = {'ready': 0, 'route': 0}
    events = []
    z = c = None

    def mask(reg):
        return 0xFFFFFFFF if reg.startswith('w') else 0xFFFFFFFFFFFFFFFF

    def val(arg):
        if arg.startswith('#'):
            return int(arg[1:])
        if arg in ('xzr', 'wzr'):
            return 0
        require(arg[0] in 'wx' and arg[1:].isdigit(), 'bad integer operand')
        word = regs[int(arg[1:])]
        require(type(word) is int, 'unexpected integer operation on a pointer')
        return word & mask(arg)

    def ptr(arg):
        require(arg[0] == 'x' and arg[1:].isdigit(), 'expected 64-bit pointer')
        obj = regs[int(arg[1:])]
        require(type(obj) is str, 'expected a live pointer')
        return obj

    def put(reg, value):
        require(reg[0] in 'wx' and reg[1:].isdigit(), 'bad destination')
        require(type(value) is int or reg.startswith('x'), 'truncated pointer')
        regs[int(reg[1:])] = value & mask(reg) if type(value) is int else value

    pc = 0
    for _ in range(160):
        require(0 <= pc < len(code), 'unexpected branch')
        seen.add(pc)
        line = code[pc]
        op = line.split()[0]
        step = 1
        if line == 'ret':
            return val('w0'), events
        if op == 'mov':
            dst, src = line[4:].split(', ')
            put(dst, val(src))
        elif op in ('cmp', 'subs'):
            args = line.split(' ', 1)[1].split(', ')
            a, b = args[-2:]
            left, right = val(a), val(b)
            z, c = left == right, left >= right
            if op == 'subs':
                put(args[0], left - right)
        elif op in ('b.lo', 'b.ls', 'b.eq', 'b.ne', 'tbnz'):
            args = line.split(' ', 1)[1].split(', ')
            if op == 'tbnz':
                take = val(args[0]) & (1 << val(args[1]))
            else:
                require(z is not None and c is not None, 'undefined flags')
                take = {'b.lo': not c, 'b.ls': not c or z, 'b.eq': z, 'b.ne': not z}[op]
            offset = val(args[-1])
            require(offset % 4 == 0, 'bad branch displacement')
            if take:
                step = offset // 4
        elif m := re.fullmatch(r'(ldp|ldr) ([xw]\d+)(?:, (x\d+))?, \[sp(?:, #(\d+))?\]', line):
            off = int(m[4] or 0)
            require(
                (op == 'ldp') == bool(m[3]) and (off == 0) == m[2].startswith('w'), 'bad incoming argument'
            )
            put(m[2], stack[off])
            if m[3]:
                put(m[3], stack[off + 8])
        elif m := re.fullmatch(r'ldar (w\d+), \[(x\d+)\]', line):
            name = ptr(m[2])
            require(name in streams and counts[name] < len(streams[name]), 'unknown or extra acquire')
            put(m[1], streams[name][counts[name]])
            counts[name] += 1
            events.append(('acquire', name))
        elif m := re.fullmatch(r'ldr (x\d+), \[(x\d+)(?:, (w\d+), uxtw #3)?\]', line):
            obj = ptr(m[2])
            if m[3]:
                index = val(m[3])
                table = {'surfaces': surfaces, 'targets': targets}[obj]
                require(index < len(table), 'array index outside input')
                value = table[index]
            else:
                require(obj == 'req', 'unexpected scalar load')
                index, value = 0, req['row'][0]
            put(m[1], value)
            events.append(('read', obj, index))
        elif m := re.fullmatch(r'(str|stp) ([xw]\d+)(?:, ([xw]\d+))?, \[(x\d+)(?:, #(\d+))?\]', line):
            obj = ptr(m[4])
            off = int(m[5] or 0)
            require(obj in FIELDS and (op == 'stp') == bool(m[3]), 'invalid publication target')
            for arg in (m[2], m[3]):
                if arg:
                    field, width = FIELDS[obj][off]
                    require(arg[0] == width, 'wrong record field width')
                    events.append(('write', obj, field, val(arg)))
                    off += 8 if width == 'x' else 4
        elif m := re.fullmatch(r'stlr (w\d+), \[(x\d+)\]', line):
            obj = ptr(m[2])
            require(obj in ('cmd.tail', 'log.tail', 'req.head'), 'unexpected cursor')
            events.append(('release', obj.split('.')[0], val(m[1])))
        else:
            raise ValueError(f'unknown instruction {line}')
        pc += step
    raise ValueError('FrameGate exceeded the step limit')


def compare(code, fixture, inputs):
    seen = set()
    for streams, expected in inputs:
        actual = execute(code, fixture, streams, seen)
        require(actual == expected, f'FrameGate mismatch on {streams}, got {actual}, expected {expected}')
    require(len(seen) == len(code), 'not all instructions covered')


def controls(code, fixture, inputs):
    first = next(i for i, s in enumerate(code) if s.startswith('ldar '))
    stores = [i for i, s in enumerate(code) if s.startswith('stlr ')]
    require(len(stores) == 3, 'expected three releases')
    for fault in ('ordinary', 'order', 'index', 'limit'):
        bad = list(code)
        if fault == 'ordinary':
            bad[first] = bad[first].replace('ldar ', 'ldr ')
        elif fault == 'order':
            a, b = stores[0], stores[-1]
            bad[a], bad[b] = bad[b], bad[a]
        elif fault == 'index':
            a, b = [i for i, line in enumerate(bad) if 'uxtw #3' in line]
            reg = bad[b].split(', ')[2]
            bad[a] = re.sub(r'w\d+, uxtw', reg + ', uxtw', bad[a])
            require(bad[a] != code[a], 'unchanged index control')
        else:
            index = next(i for i, s in enumerate(bad) if s.startswith('mov ') and s.endswith(', #4'))
            bad[index] = bad[index][:-1] + '3'
        try:
            compare(bad, fixture, inputs)
        except ValueError:
            continue
        raise ValueError('accepted corrupted ' + fault)


def main():
    source = (LAB / 'FrameGateOrdered.aid').read_text(encoding='ascii')
    fixture = json.loads((LAB / 'framegate.json').read_text())['args']
    module = compile_source(source, loops='keep')
    inputs = list(cases(module, fixture))
    require(len(inputs) == 6912, 'incomplete FrameGate input space')
    require(len(module.procs['queue_frame'].ensures) == 20, 'expected ordered FrameGate contracts')
    queued = run(module, 'queue_frame', fixture)
    require(
        queued['result'] == 0
        and queued['slots']['cmd']['row'] == dict(frame=42, surface=303, target=902)
        and queued['slots']['log']['row'] == dict(frame=42, buffer_id=2, plane_id=1),
        'wrong late selection',
    )
    print('PASS ready=[99,99,99,2], route=[99,99,1], surface=303, target=902')
    unique = set()
    total = 0
    for mode, expected in zip(MODES, (0, 0, 2, 1, 1, 2, 1), strict=True):
        for profile in (None, 'neon'):
            raw = checked_ir(source, module, True, simd=profile, loops=mode)
            for level in (1, 2, 3):
                counts = {}
                out = emit_bundle(raw, 'aarch64', level, simd=profile, loop_counts=counts)
                require(
                    all(counts[k]['queue_frame'] == expected for k in ('raw', 'target')),
                    'unexpected FrameGate backedge count',
                )
                code = tuple(instructions(out['obj'], 'queue_frame'))
                total += 1
                if code not in unique:
                    compare(code, fixture, inputs)
                    unique.add(code)
                if mode == 'keep' and not profile and level == 2:
                    controls(code, fixture, inputs)
        print(
            f'PASS {mode if isinstance(mode, str) else mode.arguments()} O1-O3 default/NEON, edges={expected}',
            flush=True,
        )
    print(
        f'PASS FrameGate {total} symbols, {len(unique)} distinct listings, {len(inputs) * len(unique)} traces, 4 rejected controls'
    )
    print('exit 0')


if __name__ == '__main__':
    main()
