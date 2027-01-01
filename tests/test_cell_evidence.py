"""A comparison projects operand bounds without redefining a captured memory cell."""

from dataclasses import replace
from pathlib import Path
import unittest

from check import compile_source
from flow import Compute, Ref
from flowcheck import InvalidGraph, verify_graph
from model import run
from syntax import AidError

TICKETS = (Path(__file__).resolve().parents[1] / 'examples/models/tickets.aid').read_text(encoding='ascii')
SAMPLE = """record R { h:u32; } proc f(s:loan R,x:u32)->u32 uses[read(s)] {
    guard x!=0 else return 7;
    guard x==s.h else return 7;
    guard s.h<=0 else return 7;
    return s.h+1;
}"""
PROVED = SAMPLE.replace('uses[read(s)] {', 'uses[read(s)] ensures [result==7] {')
CARRY = """record R { h:u32; } proc f(s:loan R,x:u32)->u32 uses[read(s)] {
    guard s.h<=7 else return 0;
    guard x==s.h else return 0;
    return s.h+x;
}"""


def cases():
    changed = 'guard s.head <= 2 else return 1;\n                let next'
    if TICKETS.count(changed) != 1:
        raise ValueError('missing completion bound in ticket example')
    yield (
        TICKETS.replace(changed, changed.replace('<= 2', '<= 0')),
        'OK',
    )
    yield PROVED, 'OK'
    yield PROVED.replace('guard x!=0 else return 7;', ''), 'E72'
    yield SAMPLE.replace('x==s.h', 's.h==x'), 'OK'
    yield SAMPLE.replace('guard x==s.h else return 7;', 'if x!=s.h { return 7; }'), 'OK'
    yield SAMPLE.replace('x==s.h', 's.h!=0'), 'E16'
    yield SAMPLE.replace('x==s.h', 's.h!=0').replace('s.h<=0', 's.h in 0..1'), 'E16'
    yield SAMPLE.replace('s.h<=0', 's.h<=4294967295'), 'E16'
    yield SAMPLE.replace('s.h+1', 's.h-1'), 'E16'
    yield SAMPLE.replace('s.h+1', '1/s.h'), 'E17'
    yield SAMPLE.replace('s.h<=0', 's.h>0'), 'E16'
    yield SAMPLE.replace('s.h<=0', 's.h>0').replace('s.h+1', 's.h-1'), 'OK'
    for bits in (32, 64):
        for kind, place in [
            ('R', 's.h'),
            ('view<R,2>', 's[1].h'),
            ('view<u32,2>', 's[1]'),
            ('buffer<u32,2>', 's[1]'),
        ]:
            for text in [SAMPLE, SAMPLE.replace('s.h<=0', 's.h in 0..=0'), CARRY]:
                yield (
                    text.replace('loan R', 'loan ' + kind).replace('s.h', place).replace('u32', f'u{bits}'),
                    'OK',
                )
            for bound in ['<=0', ' in -8..=0']:
                yield (
                    SAMPLE.replace('loan R', 'loan ' + kind)
                    .replace('x!=0', 'x>0')
                    .replace('s.h<=0', 's.h' + bound)
                    .replace('s.h', place)
                    .replace('u32', f'i{bits}'),
                    'OK',
                )
    yield CARRY.replace('guard s.h<=7 else return 0;', ''), 'E16'
    yield CARRY.replace('x==s.h', 'x!=s.h'), 'E16'
    # Disjoint arithmetic facts never discharge a live slot.
    yield (
        (
            SAMPLE.replace('x:u32', 'x:u32,q:slot<u32,1>')
            .replace('read(s)', 'read(s),publish(q) on 0')
            .replace('return 7;', 'cancel q->7;')
            .replace('return s.h+1;', 'publish q->0;')
        ),
        'E32',
    )
    yield (
        (
            SAMPLE.replace('loan R', 'edit R')
            .replace('read(s)', 'read(s),write(s)')
            .replace('return s.h+1;', 's.h=x;return s.h+1;')
        ),
        'E16',
    )


class CellEvidence(unittest.TestCase):
    def test_decisions(self):
        for text, expected in cases():
            with self.subTest(text=text):
                try:
                    compile_source(text)
                except AidError as ex:
                    self.assertEqual(ex.code, expected, str(ex))
                else:
                    self.assertEqual(expected, 'OK')

    def test_proof_and_reached_variant(self):
        m = compile_source(PROVED)
        for h in (0, 1, 7, 2**32 - 1):
            for x in (0, 1, 7, 2**32 - 1):
                self.assertEqual(run(m, 'f', [dict(h=h), x])['result'], 7)
        with self.assertRaisesRegex(AidError, 'E72') as rejected:
            compile_source(PROVED.replace('guard x!=0 else return 7;', ''))
        self.assertEqual(rejected.exception.counterexample['cause'], 'false')
        m = compile_source(CARRY)
        self.assertEqual(run(m, 'f', [dict(h=7), 7])['result'], 14)

    def test_widened_or_reversed_guard_still_needs_an_arithmetic_proof(self):
        for text, source, target in [(SAMPLE, '<=', '>'), (SAMPLE, '<=', '<='), (CARRY, '<=', '<=')]:
            m = compile_source(text)
            blocks = []
            matched = 0
            graph = m.graphs['f']
            for block in graph.blocks:
                instructions = []
                for op in block.instructions:
                    if isinstance(op, Compute) and op.op == source:
                        matched += 1
                        args = op.args if target != source else (op.args[0], Ref(2**32 - 1, 32))
                        op = replace(op, op=target, args=args)
                    instructions.append(op)
                blocks.append(replace(block, instructions=tuple(instructions)))
            self.assertEqual(matched, 1)
            with self.assertRaisesRegex(InvalidGraph, 'outside 32 bits'):
                verify_graph(m.procs['f'], replace(graph, blocks=tuple(blocks)), m.target)
