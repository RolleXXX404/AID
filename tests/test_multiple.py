"""One explicit decision per endpoint, preserving identity across every join."""

from dataclasses import replace
from pathlib import Path
import unittest

from abi import describe
from check import compile_source
from flow import Graph, Phi
from flowcheck import InvalidGraph, verify_graph
from model import run
from syntax import AidError

SAMPLE = (Path(__file__).resolve().parents[1] / 'examples/protocol/forward.aid').read_text()
TWO = """proc route(a:slot<u32,1>, b:slot<u64,1>, i:u32)->u32
uses [publish(a) on 0,publish(b) on 0] ordered [b,a] {
 if i==0 {stage a[0]=1; stage b[0]=2;} else {stage b[0]=3;stage a[0]=4;}
 finish [publish b,publish a]->0;
}"""
IN = dict(row=[7, 42], head=0xFFFF_FFFF, next=0)
OUT = dict(row=[88, 99], tail=8, next=9)


class MultipleTests(unittest.TestCase):
    def reject(self, src, code):
        with self.assertRaises(AidError) as err:
            compile_source(src)
        self.assertEqual(err.exception.code, code)

    def test_release_order_and_unmodified_error(self):
        m = compile_source(SAMPLE)
        release = [s for s in m.ir.splitlines() if 'store atomic' in s]
        self.assertEqual(len(release), 2)
        self.assertIn('%p1tail release', release[0])
        self.assertIn('%p0head release', release[1])
        out = run(m, 'forward', [IN, OUT, 7])
        self.assertEqual(
            out['events'],
            [
                ['read', 'src', 0],
                ['read', 'src', 1],
                ['write', 'dst', 0],
                ['write', 'dst', 1],
                ['release', 'dst', 9],
                ['release', 'src', 0],
            ],
        )
        self.assertEqual(out['slots']['dst']['row'], IN['row'])
        bad = run(m, 'forward', [IN, OUT, 0])
        self.assertEqual(bad['events'], [['read', 'src', 0], ['cancel', 'dst'], ['retain', 'src']])
        self.assertEqual((bad['receipts']['src'], bad['slots']['dst']), (IN, OUT))
        (proc,) = describe(m)['procedures']
        self.assertEqual(proc['completion_order'], ['dst', 'src'])
        self.assertFalse(proc['group_atomic'])

    def test_declaration_and_disposition_failures(self):
        for old, new, code in [
            ('ordered [dst, src]', '', 'E22'),
            ('ordered [dst, src]', 'ordered [dst, dst]', 'E60'),
            ('ordered [dst, src]', 'ordered [dst]', 'E60'),
            ('ordered [dst, src]', 'ordered [dst, tag]', 'E60'),
            (', publish(dst) on 0', '', 'E21'),
            (', consume(src) on 0', '', 'E21'),
            ('cancel dst, retain src', 'retain src, cancel dst', 'E61'),
            ('publish dst, consume src', 'publish dst', 'E61'),
            ('publish dst, consume src', 'publish dst, consume dst', 'E61'),
            ('publish dst, consume src', 'publish dst, cancel src', 'E20'),
            ('publish dst, consume src', 'publish dst, retain src', 'E33'),
            ('finish [cancel dst, retain src]', 'cancel dst', 'E61'),
            ('finish [publish dst, consume src] ->', 'return', 'E30'),
            ('stage dst[0] = tag;', '', 'E32'),
            ('stage dst[1] = src[1];', 'stage dst[1] = src[0];', 'E38'),
            ('consume(src) on 0', 'consume(src) on 2', 'E31'),
        ]:
            with self.subTest(old=old, new=new):
                self.reject(SAMPLE.replace(old, new), code)

    def test_two_slots_same_index_different_widths(self):
        m = compile_source(TWO)
        self.assertEqual(m.ir.count('phi i32'), 1)
        self.assertEqual(m.ir.count('phi i64'), 1)
        for i, expected in ((0, [1, 2]), (1, [4, 3])):
            args = [dict(row=[9], tail=1, next=2), dict(row=[8], tail=2, next=3), i]
            out = run(m, 'route', args)
            self.assertEqual([out['slots'][k]['row'][0] for k in ('a', 'b')], expected)
            self.assertEqual([event[1] for event in out['events']], ['b', 'b', 'a', 'a'])
        self.reject(TWO.replace('stage b[0]=3;', ''), 'E37')
        self.reject(TWO.replace('stage b[0]=3;', 'stage a[0]=3;'), 'E35')

    def test_explicit_partial_outcome(self):
        source = TWO.replace('publish(a) on 0', 'publish(a) on 8').replace('publish a]', 'cancel a]')
        out = run(
            compile_source(source),
            'route',
            [dict(row=[5], tail=1, next=2), dict(row=[6], tail=9, next=10), 1],
        )
        self.assertEqual(out['slots']['a'], dict(row=[5], tail=1, next=2))
        self.assertEqual(out['slots']['b'], dict(row=[3], tail=10, next=10))
        self.assertEqual(out['events'][-1], ['cancel', 'a'])

    def test_receipt_reads_are_per_endpoint(self):
        src = """proc f(a:receipt<u32,1>,b:receipt<u32,1>,i:u32)->u32
        uses[read(a),read(b),consume(a) on 0,consume(b) on 0] ordered [a,b] {
            if i==0 {let v=a[0];} else {let v=b[0];}
            let x=a[0]; finish [consume a,consume b]->0;}"""
        self.reject(src, 'E38')
        compile_source(src.replace('let x=a[0];', 'let x=a[0];let y=b[0];'))
        self.reject(src.replace('let x=a[0];', 'let x=b[0];'), 'E38')

    def test_checked_failure_and_multiple_early_exits(self):
        src = SAMPLE.replace(
            'stage dst[1] = src[1];',
            'let value=add_checked(src[1],1) else {finish [cancel dst,retain src]->2;} stage dst[1]=value;',
        )
        m = compile_source(src)
        for value, code in ((12, 0), (2**64 - 1, 2)):
            out = run(m, 'forward', [dict(IN, row=[7, value]), OUT, 7])
            self.assertEqual(out['result'], code)
            self.assertEqual(sum(event[0] == 'release' for event in out['events']), 0 if code else 2)

    def test_bad_graph_resolution_or_swapped_phi(self):
        m = compile_source(TWO)
        proc, blocks = m.procs['route'], m.graphs['route'].blocks
        last = blocks[-1]
        a, b = last.instructions
        self.assertIsInstance(a, Phi)
        for actions in (
            (),
            last.end.actions[::-1],
            (last.end.actions[0],) * 2,
            (('consume', 'b'), ('publish', 'a')),
        ):
            with self.subTest(actions=actions), self.assertRaises(InvalidGraph):
                end = replace(last.end, actions=actions)
                verify_graph(proc, Graph(blocks[:-1] + (replace(last, end=end),)), m.target)
        for bad in (replace(a, slot=b.slot), replace(a, incoming=b.incoming)):
            with self.assertRaises(InvalidGraph):
                verify_graph(proc, Graph(blocks[:-1] + (replace(last, instructions=(bad, b)),)), m.target)

    def test_shared_rows_rejected(self):
        with self.assertRaisesRegex(ValueError, 'aliases'):
            run(compile_source(SAMPLE), 'forward', [IN, dict(OUT, row=IN['row']), 7])
