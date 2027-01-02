"""A checked frame for a record must cover stores, aliases, callees and prior iterations."""

from dataclasses import replace
from pathlib import Path
from types import MappingProxyType
import unittest

from abi import describe
from check import compile_source
from flow import Store, render
from flowcheck import InvalidGraph, verify_graph
from model import run
from specialize import specialize
from syntax import AidError

SAMPLE = (Path(__file__).resolve().parents[1] / 'examples/systems/field_writes.aid').read_text('ascii')
RECORD = 'record Pair {left:u32; right:u32; key:u32;} '
HELPER = """internal proc put(t:edit Pair, x:u32)->u32 uses[write(t.left)] {
    t.left=x;
    return 0;
} """
ENTRY = 'proc save(s:edit Pair, x:u32)->u32 uses[read(s), write(s.left, s.right)] '
PRESERVE = 'ensures [s.key==old(s.key)] '
CALL = '{return put(&mut s,x);}'
BASE = RECORD + HELPER + ENTRY + PRESERVE + CALL
LOOP = 'for k in 0..79 invariant [k<=79] {let p=put(&mut s,k);s.right=k;}'


def cases():
    yield BASE, 'OK'
    yield BASE.replace('write(t.left)', 'write(t)'), 'E21'
    yield BASE.replace('write(s.left, s.right)', 'write(s.right)'), 'E21'
    yield BASE.replace('write(s.left, s.right)', 'write(s)').replace('write(t.left)', 'write(t)'), 'E72'
    yield (
        BASE.replace('write(s.left, s.right)', 'write(s)').replace('write(t.left)', 'write(t.left,t.key)'),
        'E72',
    )
    yield BASE.replace('t.left=x;', 't.key=x;'), 'E21'
    yield BASE.replace('t.left=x;', 'if false {t.key=x;}'), 'E21'
    yield BASE.replace('t.left=x;', 'edit t as q {q.key=x;}'), 'E21'
    yield BASE.replace('t.left=x;', 'edit t as q {q.left=x;}'), 'OK'
    yield BASE.replace(CALL, '{edit s as q {return put(&mut q,x);}}'), 'OK'
    yield (
        BASE.replace(CALL, '{edit s as q {return put(&mut q,x);}}').replace('write(t.left)', 'write(t)'),
        'E21',
    )
    yield BASE.replace(CALL, '{s.key=s.key;return 0;}'), 'E21'
    yield (
        BASE.replace(CALL, '{s.left=s.left;return 0;}').replace(PRESERVE, 'ensures [unwritten(s)] '),
        'E72',
    )
    yield (
        BASE.replace('s.left, s.right', 's.left, s.right, s.key')
        .replace('write(t.left)', 'write(t)')
        .replace(PRESERVE, ''),
        'OK',
    )
    yield BASE.replace('s.left, s.right', 's.left,s.left'), 'E23'
    yield BASE.replace('s.left, s.right', 's.left,x.right'), 'E23'
    yield BASE.replace('s.left, s.right', 's.left),write(s.right'), 'E23'
    yield BASE.replace('s.left, s.right', 's.left),write(s'), 'E23'
    yield BASE.replace('s.left, s.right', 's.missing'), 'E51'
    yield BASE.replace('s.left, s.right', 'x.left'), 'E51'
    yield BASE.replace('s:edit Pair', 's:edit view<Pair,1>'), 'E51'
    yield BASE.replace('s:edit Pair', 's:edit buffer<Pair,100>'), 'E51'
    yield BASE.replace('s:edit Pair', 's:loan Pair'), 'E98'
    yield BASE.replace('read(s)', 'read(s.key)'), 'E02'
    yield (
        BASE.replace('s:edit Pair', 's:own Pair').replace(CALL, '{let b=move s;b.left=x;drop b;return 0;}'),
        'OK',
    )
    yield (
        BASE.replace('s:edit Pair', 's:own Pair').replace(CALL, '{let b=move s;b.key=x;drop b;return 0;}'),
        'E21',
    )
    yield (
        BASE.replace(
            RECORD, 'struct Pair layout(size=16,align=4){left:u32 at 0,right:u32 at 4,key:u32 at 12,} '
        ),
        'OK',
    )
    yield 'module store {pub ' + BASE.replace('proc save', 'pub proc save') + '}', 'OK'
    widened = BASE.replace('write(s.left, s.right)', 'write(s)')
    loop = widened.replace(CALL, '{' + LOOP + 'return 0;}')
    yield loop, 'OK'
    yield loop.replace('s.right=k;', 'if k==0 {s.key=k;}'), 'E72'
    yield loop.replace('write(t.left)', 'write(t)'), 'E72'
    yield loop.replace('write(t.left)', 'write(t.left, t.key)'), 'E72'
    yield loop.replace('s.right=k;', 'for j in 0..2 invariant [j<=2] {s.right=j;}'), 'OK'
    yield loop.replace('s.right=k;', 'for j in 0..2 invariant [j<=2] {s.key=j;}'), 'E72'
    yield loop.replace(PRESERVE, 'ensures[unwritten(s)] '), 'E72'
    yield SAMPLE.replace('s.count, s.tag', 's.count'), 'E21'
    yield SAMPLE.replace('s.mode + 1;', 's.mode + 2;'), 'E72'
    for before, after, code in [
        ('guard s.key<4 else return 0;', 'return s.key+1;', 'E16'),
        ('guard (s.key & 4294967292)==0 else return 0;', 'return s.key+1;', 'E16'),
        ('guard s.key is Bin else return 0;', 'return s.key.index;', 'E91'),
    ]:
        value = 'value class Bin(val index:u32) in 0..4; ' if ' is ' in before else ''
        text = value + widened.replace(PRESERVE, '').replace(
            CALL, '{' + before + 'let r=put(&mut s,x);' + after + '}'
        )
        yield text, 'OK'
        yield text.replace('write(t.left)', 'write(t.left,t.key)'), code
        yield text.replace('write(t.left)', 'write(t)'), code
    wide = 'record Wide {' + ''.join(f'f{i}:u32;' for i in range(64)) + '} '
    wide += """internal proc reset(v:edit Wide)->u32 uses[write(v.f63)] {v.f63=0;return 0;}
               proc init(s:edit Wide)->u32 uses[read(s),write(s.f63)] ensures[s.f0==old(s.f0)] {return reset(&mut s);}"""
    yield wide, 'OK'
    yield wide.replace('v.f63=0', 'v.f0=0'), 'E21'
    yield wide.replace('write(s.f63)', 'write(s.f0)'), 'E21'
    yield wide.replace('write(v.f63)', 'write(v)'), 'E21'


class FieldWrites(unittest.TestCase):
    def test_decisions(self):
        for text, expected in cases():
            with self.subTest(text=text):
                try:
                    compile_source(text)
                except AidError as ex:
                    self.assertEqual(expected, ex.code, str(ex))
                else:
                    self.assertEqual(expected, 'OK')

    def test_actual_state(self):
        m = compile_source(SAMPLE)
        for mode in [0, 3, 4, 2**32 - 1]:
            before = dict(count=2**32 - 1, tag=8, mode=mode)
            actual = run(m, 'sweep', [before.copy()])
            self.assertEqual(actual['result'], mode + 1 if mode < 4 else 0)
            self.assertEqual(
                actual['objects']['s'], dict(count=78, tag=78, mode=mode) if mode < 4 else before
            )

    def test_contract_metadata_and_unchanged_program(self):
        source = BASE.replace('s.left, s.right', 's.right, s.left')
        m = compile_source(source)
        effect = describe(m)['procedures'][0]['effects'][1]
        self.assertEqual(effect, dict(effect='write', parameter='s', fields=['left', 'right']))
        self.assertIn('write(s.left, s.right)', render(m.procs['save'], m.graphs['save']))
        clone = compile_source(specialize(source, 'x', 7))
        self.assertEqual(describe(clone)['procedures'][0]['effects'][1], effect)
        old = compile_source(
            source.replace('s.right, s.left', 's')
            .replace('write(t.left)', 'write(t)')
            .replace(PRESERVE, '')
        )
        self.assertNotIn('fields', describe(old)['procedures'][0]['effects'][1])
        self.assertEqual(m.ir, old.ir)

    def test_recheck_declarations_store_and_call(self):
        m = compile_source(BASE)
        put = m.procs['put']
        graph = m.graphs['put']
        for fields in [dict(t=frozenset([0])), MappingProxyType({'u': frozenset([0])})] + [
            MappingProxyType({'t': members})
            for members in [{0}, frozenset(), frozenset([False]), frozenset([-1]), frozenset([3])]
        ]:
            with self.assertRaises(InvalidGraph):
                verify_graph(replace(put, write_fields=fields), graph, m.target)
        (block,) = graph.blocks
        (store,) = block.instructions
        self.assertIsInstance(store, Store)
        changed = replace(block, instructions=(replace(store, index=1),))
        with self.assertRaises(InvalidGraph):
            verify_graph(put, replace(graph, blocks=(changed,)), m.target)
        entry = m.procs['save']
        earlier = {'put': verify_graph(put, graph, m.target)}
        with self.assertRaises(InvalidGraph):
            verify_graph(
                replace(entry, write_fields=MappingProxyType({'s': frozenset([1])})),
                m.graphs['save'],
                m.target,
                earlier,
            )
        broad = replace(put, write_fields=MappingProxyType({}))
        with self.assertRaises(InvalidGraph):
            verify_graph(entry, m.graphs['save'], m.target, {'put': verify_graph(broad, graph, m.target)})
