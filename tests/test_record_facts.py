"""A direct store retires only that member of one record, even on joined paths."""

from dataclasses import replace
import unittest

from check import compile_source
from flow import Store
from flowcheck import InvalidGraph, verify_graph
from model import run
from syntax import AidError

RECORD = 'record Cursor {mark:u32; tail:u32; count:u32;} '
ENTRY = 'proc bump(s:edit Cursor, delta:u32)->u32 uses[read(s), write(s)]'
GUARD = 'guard s.count < 64 else return 1;'
END = 's.count += 1; return 0;'
TYPES = 'value class Bin(val index:u32) in 0..4; '
SIMPLE = (
    RECORD
    + ENTRY
    + """ ensures [
    old(s.count)>=64 => result==1 && unwritten(s),
    old(s.count)<64 => result==0 && s.count==old(s.count)+1
        && s.tail==delta && s.mark==old(s.mark)
] {"""
    + GUARD
    + 's.tail=delta;'
    + END
    + '}'
)


def cases():
    yield SIMPLE, 'OK'
    for change, code in [
        ('s.mark=delta; s.tail=s.mark;', 'OK'),
        ('s.count=delta;', 'E16'),
        ('s.count=s.count;', 'E16'),
        ('if delta == 1 {s.mark=2;}else{s.tail=3;}', 'OK'),
        ('if delta == 1 {s.mark=2;}else{s.count=delta;}', 'E16'),
        ('if delta > 4 {s.count=delta; return 1;}s.tail=delta;', 'OK'),
        ('edit s as tmp {tmp.mark=delta;}', 'E16'),
        ('edit s as tmp {tmp.count=delta;}', 'E16'),
        ('loan s as tmp {let c=tmp.count;}', 'OK'),
        ('do limit 2 {s.mark=delta;} when delta>3 exhausted return 1;', 'OK'),
    ]:
        yield RECORD + ENTRY + '{' + GUARD + change + END + '}', code
    for target, code in [('mark', 'OK'), ('count', 'E16')]:
        body = 'edit s as a {guard a.count<7 else return 1; a.' + target + '=delta; a.count+=1;} return 0;'
        yield RECORD + ENTRY + '{' + body + '}', code
    fn = 'internal proc reset(u:edit Cursor)->u32 uses[write(u)]{u.mark=0;return 0;} '
    yield RECORD + fn + ENTRY + '{' + GUARD + 'let code=reset(&mut s);' + END + '}', 'E16'
    yield (
        RECORD
        + ENTRY.replace('edit Cursor', 'own Cursor')
        + (
            '{guard s.count < 64 else {drop s;return 1;} let t=move s;t.mark=delta;t.count+=1;drop t;return 0;}'
        ),
        'E16',
    )
    for field in ('tail', 'count'):
        code = 'OK' if field == 'tail' else 'E24'
        header = ENTRY.replace('delta:u32', 'delta:u32, data:view<u32,4>').replace(
            'write(s)', 'write(s),read(data)'
        )
        yield (
            RECORD
            + header
            + '{guard (s.count & 4294967292)==0 else return 1; s.'
            + field
            + '=delta; return data[s.count];}',
            code,
        )
        yield (
            TYPES
            + RECORD
            + ENTRY
            + '{guard s.count is Bin else return 1;s.'
            + field
            + '=delta; return s.count.index;}',
            ('OK' if field == 'tail' else 'E91'),
        )
    layout = 'struct Cursor layout(size=16,align=4){mark:u32 at 0,tail:u32 at 8,count:u32 at 12,} '
    yield SIMPLE.replace(RECORD, layout), 'OK'


class RecordFacts(unittest.TestCase):
    def test_decisions(self):
        for text, expected in cases():
            with self.subTest(text=text):
                try:
                    compile_source(text)
                except AidError as ex:
                    self.assertEqual(expected, ex.code, str(ex))
                else:
                    self.assertEqual(expected, 'OK')

    def test_model_and_checked_contract(self):
        module = compile_source(SIMPLE)
        for count in (0, 1, 63, 64, 2**32 - 1):
            before = dict(mark=29, tail=55, count=count)
            got = run(module, 'bump', [before.copy(), 2**32 - 1])
            expected = before if count >= 64 else dict(mark=29, tail=2**32 - 1, count=count + 1)
            self.assertEqual(got['result'], int(count >= 64))
            self.assertEqual(got['objects']['s'], expected)

    def test_cfg_verifier_rechecks_store_identity(self):
        module = compile_source(RECORD + ENTRY + '{' + GUARD + 's.tail=delta;' + END + '}')
        graph = module.graphs['bump']
        changed = 0
        blocks = []
        for block in graph.blocks:
            code = []
            for inst in block.instructions:
                if isinstance(inst, Store) and inst.index == 1:
                    inst = replace(inst, index=2)
                    changed += 1
                code.append(inst)
            blocks.append(replace(block, instructions=tuple(code)))
        self.assertEqual(changed, 1)
        with self.assertRaises(InvalidGraph):
            verify_graph(module.procs['bump'], replace(graph, blocks=tuple(blocks)), module.target)
