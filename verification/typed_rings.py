#!/usr/bin/env python3
"""Compare typed SQ and CQ procedures with the original word interfaces."""

import argparse
from itertools import product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from aidllvm import emit
from audit import closed
from check import compile_source
from model import run
from objectinfo import inspect_elf, require
from syntax import AidError
from verification.aid_core import example_module
from verification.frontend import checked_ir
from verification.live import TYPED, check_protocol

MAX = (1 << 64) - 1
HIGH = (1 << 32) - 1


def trials(sq):
    if sq:
        for tag, handle, mask, mode in product(
            (0, HIGH, 1 << 63, MAX),
            (0, 1, HIGH, HIGH + 1, MAX),
            (0, 1, 1 << 63, MAX),
            (0, 1, 2, HIGH - 1, HIGH),
        ):
            yield (
                [MAX - i for i in range(8)],
                [tag, handle, mask, mode],
                1 if handle > HIGH else 2 if mode > 1 else 0,
            )
    else:
        for tag, change, delta in product((0, HIGH, 1 << 63, MAX), range(16), (1, 1 << 32, 1 << 63)):
            words = [tag, (tag << 1 & MAX) ^ HIGH, MAX - tag, tag ^ 0x1234]
            args = [v ^ (delta if change & (1 << i) else 0) for i, v in enumerate(words)]
            yield words, args, (change & -change).bit_length()


def compare_trace(sq, old, new):
    key, label, cursor = ('q', 'slots', 'tail') if sq else ('c', 'receipts', 'head')
    (proc,) = new.procs.values()
    fields = [f.name.s for f in proc.params[0][1].record.fields]
    count = 0
    for words, args, code in trials(sq):
        before = {cursor: HIGH, 'next': 0}
        left = run(old, proc.name.s, [dict(before, row=words), *args])
        right = run(new, proc.name.s, [dict(before, row=dict(zip(fields, words, strict=True))), *args])
        require(
            left['result'] == right['result'] == code and right.pop('variant') == proc.returns.label(code),
            'typed status mismatch',
        )
        row = right[label][key]
        require(row[cursor] == (HIGH if code else 0), 'incorrect cursor')
        row['row'] = [row['row'][k] for k in fields]
        if code or not sq:
            require(row['row'] == words, 'modified retained or cancelled row')
        else:
            tag, handle, mask, mode = args
            require(row['row'] == [28 + mode, tag, handle, 0 if mode else mask, 0, 0, 0, 0], 'bad SQ words')
        for event in right['events']:
            if event[0] in ('read', 'write'):
                event[2] = fields.index(event[2])
        require(right == left, 'typed events differ from word interface')
        count += 1
    return count


def controls(name, source):
    if name == 'notify':
        mutations = [
            ('stage q.mask = mask;', 'stage q.mask = 0;'),
            ('stage q.user_data = tag;', 'stage q.user_data = mask;'),
            ('stage q.command = NotifyCommand.Wait;', 'stage q.command = NotifyCommand.Signal;'),
            ('stage q.arg5 = 0;', 'stage q.arg5 = 1;'),
            ('cancel q -> NotifyResult.BadMode;', 'cancel q -> NotifyResult.WideHandle;'),
        ]
    else:
        mutations = [
            ('guard c.user_data == tag', 'guard c.user_data == v0'),
            (
                'guard c.status_flags == status_flags',
                'guard bits(c.status_flags,0,32) == bits(status_flags,0,32)',
            ),
            ('guard c.value0 == v0', 'guard c.value0 == v1'),
            ('guard c.value1 == v1', 'guard c.value1 == v0'),
            ('retain c -> CqeResult.Tag;', 'retain c -> CqeResult.Status;'),
        ]
    for old, new in mutations:
        require(source.count(old) == 1, 'ring control changed')
        try:
            compile_source(source.replace(old, new))
        except AidError as ex:
            require(ex.code == 'E72' and ex.counterexample['cause'] == 'false', f'unexpected failure {ex}')
        else:
            raise ValueError(f'accepted incorrect ring behavior: {new}')
    return len(mutations)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    args = parser.parse_args()
    for name, typed in TYPED.items():
        objects = 0
        sizes = {}
        for target in ('aarch64', 'riscv64', 'x86_64'):
            old, before = example_module(name, target)
            new, after = example_module(typed, target)
            check_protocol(name, after)
            a, b = (checked_ir(src, mod, args.rust) for src, mod in [(old, before), (new, after)])
            if target == 'aarch64':
                count = compare_trace(name == 'notify', before, after)
                rejected = controls(name, new)
            for opt in range(4):
                ref = emit(a, target, 'obj', opt)
                obj = emit(b, target, 'obj', opt)
                closed(obj)
                require(ref == obj, f'{name} {target} O{opt}: object drift')
                if opt == 2:
                    info, _ = inspect_elf(obj, target, {})
                    (fn,) = info['functions']
                    sizes[target] = fn['bytes']
                objects += 1
        print(
            f'PASS typed {name}: {count} snapshots, {rejected} rejected changes, '
            f'{objects} identical ELF objects, O2 function bytes {sizes}',
            flush=True,
        )


if __name__ == '__main__':
    main()
