"""Record layout, closed constants and nominal status codes."""

from dataclasses import replace
from pathlib import Path
import unittest

from abi import describe, interface
from check import compile_source
from flow import Graph, Ref
from flowcheck import InvalidGraph, verify_graph
from model import run
from specialize import specialize
from syntax import AidError

HERE = Path(__file__).resolve().parents[1]
DISPATCH = (HERE / 'examples/protocol/dispatch.aid').read_text(encoding='utf-8')
SOURCE = dict(row={'tag': 7, 'value': 9}, head=0xFFFF_FFFF, next=0)
DEST = dict(row={'kind': 0, 'tag': 0, 'flags': 99, 'value': 10}, tail=4, next=5)
NAMES = """enum Mode: u32 {Read=0, Write=1}
error Status: u32 {Ok=0; Bad=1;}
const GOOD: Status = Status.Ok;
"""


class TypeTests(unittest.TestCase):
    def reject(self, src, code):
        with self.assertRaises(AidError) as err:
            compile_source(src)
        self.assertEqual(err.exception.code, code)
        return err.exception

    def test_constants_in_types_and_expressions(self):
        src = """const COUNT:u32=1<<2;const POS:u32=COUNT-1;
                 const LAST:u32=0xffff_ffff +% COUNT;
                 proc get(v:view<u32,COUNT>,i:u32)->u32 uses[read(v)] {
                    guard i<COUNT else {return LAST;}
                    return v[i]; }"""
        m = compile_source(src)
        self.assertEqual(m.constants['LAST'].value, 3)
        self.assertEqual([run(m, 'get', [[8, 7, 6, 5], x])['result'] for x in (3, 4)], [5, 3])
        self.assertEqual(m.ir.count('load i32'), 1)
        m = compile_source(
            'const I:u32=0; const OK:u32=9; proc p(q:slot<u32,1>)->u32 '
            'uses[publish(q) on OK]{stage q[I]=OK;publish q->OK;}'
        )
        self.assertIn('ret i32 9', m.ir)
        self.assertIn('Aid_const_OK', interface(m, 'c'))

    def test_closed_arithmetic_errors(self):
        for expression, code in [
            ('1 - 2', 'E16'),
            ('0x1_0000_0000', 'E10'),
            ('missing', 'E53'),
            ('acquire(a)', 'E53'),
            ('K', 'E53'),
            ('1 << 32', 'E15'),
            ('0xffff_ffff * 9', 'E16'),
            ('x[0]', 'E53'),
        ]:
            with self.subTest(expr=expression):
                self.reject(f'const K:u32={expression};proc f()->u32 uses[]{{return K;}}', code)
        self.reject('const K:u32=1; proc f(K:u32)->u32 uses[]{return K;}', 'E11')

    def test_nominal_tags_and_explicit_extraction(self):
        text = (
            NAMES
            + """proc status(m:Mode)->Status uses[]{
          if m==Mode.Read { let v:Status=GOOD; return v; } else { return Status.Bad; }}
          proc raw(m:Mode)->u32 uses[]{return code(m);}"""
        )
        m = compile_source(text)
        for arg, result in [('Mode.Read', 0), ('Mode.Write', 1), (0, 0), (1, 1)]:
            out = run(m, 'status', [arg])
            self.assertEqual(out['result'], result)
            self.assertEqual(out['variant'], ('Status.Ok', 'Status.Bad')[result])
            self.assertEqual(run(m, 'raw', [arg])['result'], result)
        for bad in (2, 'Read', 'Status.Ok', True):
            with self.assertRaises(ValueError):
                run(m, 'status', [bad])

    def test_nominal_domain_cannot_be_forged(self):
        for expr in ('1', 'Mode.Write', 'code(Mode.Write)', '0 + 1'):
            self.reject(NAMES + f'proc f()->Status uses[]{{return {expr};}}', 'E55')
        for body in (
            'return Mode.Write;',
            'return code(1);',
            'let x=Mode.Write + Mode.Read;return 0;',
            'let x=Mode.Write < Mode.Read;return 0;',
            'let x=Status.Ok == Mode.Read;return 0;',
            'let x=Mode.Write == 1;return 0;',
            'let x:Mode=Status.Ok;return 0;',
        ):
            self.reject(NAMES + 'proc f()->u32 uses[]{' + body + '}', 'E55')
        for code in ('0', 'Mode.Read'):
            self.reject(
                NAMES
                + 'proc f(q:slot<u32,1>)->Status uses[publish(q) on '
                + code
                + ']{cancel q->Status.Bad;}',
                'E55',
            )
        self.reject(NAMES + 'proc f()->Status uses[]{return Status.Oked;}', 'E52')
        self.reject(NAMES + 'proc f()->Status uses[]{return 0;}', 'E55')

    def test_invalid_module_declarations(self):
        for item, code in [
            ('record X{}', 'E50'),
            ('struct X{_:u32;}', 'E50'),
            ('record X{v:u32;v:u64;}', 'E50'),
            ('enum X:u32{}', 'E52'),
            ('enum X:u32{A=0;B=0;}', 'E52'),
            ('error X:u32{A=1;A=2;}', 'E52'),
            ('enum X:u32{A=0x100000000;}', 'E10'),
            ('record X{v:u32;} const X:u32=8;', 'E11'),
            ('const X:u32=1; enum X:u32{A=1;}', 'E11'),
        ]:
            with self.subTest(item=item):
                self.reject(item + 'proc f()->u32 uses[]{return 0;}', code)
        self.reject(
            'record X{' + ''.join(f'a{i}:u32;' for i in range(65)) + '}proc f()->u32 uses[]{return 0;}',
            'E50',
        )

    def test_layout_and_padding(self):
        m = compile_source(DISPATCH)
        rec = m.records['Output']
        self.assertEqual(
            [(x.name.s, x.offset, x.width) for x in rec.fields],
            [('kind', 0, 32), ('tag', 8, 64), ('flags', 16, 32), ('value', 24, 64)],
        )
        self.assertEqual((rec.size, rec.alignment, rec.padding), (32, 8, (4, 20)))
        self.assertEqual(m.ir.count('store i32 0, ptr'), 2)
        self.assertIn('phi i32 [ 17,', m.ir)
        self.assertLess(m.ir.rindex('store i32 0, ptr'), m.ir.index('store atomic'))
        d = describe(m)
        self.assertEqual(d['version'], 2)
        (proc,) = d['procedures']
        self.assertEqual(proc['result']['domain'], 'Status')
        self.assertEqual(proc['arguments'][3]['element'], 'Output')
        self.assertEqual(proc['arguments'][3]['bytes'], 32)
        self.assertEqual(proc['arguments'][3]['alignment'], 8)
        self.assertEqual(proc['effects'][1]['variant'], 'Status.Ok')
        self.assertIn('offsetof(Aid_Output, value) == 24', interface(m, 'c'))
        self.assertIn('offset_of!(Aid_Output, value) == 24', interface(m, 'rust'))

    def test_model_and_retry(self):
        m = compile_source(DISPATCH)
        for mode, flags in [(16, 0), ('Kind.Notice', 17)]:
            out = run(m, 'dispatch', [SOURCE, DEST, 7, mode])
            self.assertEqual(out['variant'], 'Status.Ok')
            self.assertEqual(
                out['slots']['dst']['row'], dict(kind=17 if flags else 16, tag=7, flags=flags, value=10)
            )
            self.assertEqual(out['events'][-2:], [['release', 'dst', 5], ['release', 'src', 0]])
            self.assertEqual(out['events'][0], ['read', 'src', 'tag'])
        for tag, value, variant in [(8, 0, 'Status.WrongTag'), (7, 2**64 - 1, 'Status.Overflow')]:
            src = dict(SOURCE, row=dict(tag=7, value=value))
            out = run(m, 'dispatch', [src, DEST, tag, 16])
            self.assertEqual(out['variant'], variant)
            self.assertEqual((out['slots']['dst'], out['receipts']['src']), (DEST, src))
        with self.assertRaises(ValueError):
            run(m, 'dispatch', [dict(SOURCE, row=dict(tag=7)), DEST, 7, 16])

    def test_empty_or_malformed_domains_do_not_enter_graph_proofs(self):
        m = compile_source(DISPATCH)
        proc = m.procs['dispatch']
        tag, ty = proc.params[-1]
        member = ty.domain.variants[0]
        for rows in ((), (member, member), ((member[0], 1 << ty.width),)):
            domain = replace(ty.domain, variants=rows)
            params = [*proc.params[:-1], (tag, replace(ty, domain=domain))]
            with self.assertRaisesRegex(InvalidGraph, 'domain'):
                verify_graph(replace(proc, params=params), m.graphs['dispatch'], m.target)

    def test_named_view_and_bad_field(self):
        code = 'record Pair{a:u64;b:u32;}proc f(v:view<Pair>)->u32 uses[read(v)]{return v.b;}'
        for data in (code, code.replace('view<Pair>', 'Pair')):
            m = compile_source(data, 'wasm32')
            self.assertEqual(run(m, 'f', [{'a': 0, 'b': 42}])['result'], 42)
            self.assertEqual(m.records['Pair'].padding, (12,))
        self.reject(code.replace('v.b', 'v[0]'), 'E51')
        error = self.reject(code.replace('v.b', 'v.unknown'), 'E51')
        self.assertTrue(error.notes)
        self.reject(DISPATCH.replace('dst.kind', 'dst[0]'), 'E51')
        self.reject(DISPATCH.replace('stage dst.tag = tag;', ''), 'E32')
        self.reject(DISPATCH.replace('src.value', 'tag'), 'E38')
        self.reject(DISPATCH.replace('dst.kind = Kind.Data', 'dst.kind = FLAG'), 'E55')
        self.reject(DISPATCH.replace('dst.flags = FLAG', 'dst.flags = Kind.Data'), 'E55')

    def test_graph_cannot_change_types_or_layout(self):
        m = compile_source(DISPATCH)
        proc = m.procs['dispatch']
        g = m.graphs['dispatch']
        rec = m.records['Output']
        dst, ty = proc.params[1]
        bad = replace(ty, record=replace(rec, size=28))
        with self.assertRaisesRegex(InvalidGraph, 'layout'):
            verify_graph(replace(proc, params=[proc.params[0], (dst, bad), *proc.params[2:]]), g, m.target)
        for value in (Ref(0, 32), Ref(16, 32, m.domains['Kind']), Ref(17, 32, m.domains['Status'])):
            end = replace(g.blocks[-1].end, result=value)
            with self.assertRaises(InvalidGraph):
                verify_graph(proc, Graph(g.blocks[:-1] + (replace(g.blocks[-1], end=end),)), m.target)

    def test_specialization_checks_declarations_and_nominal_values(self):
        src = specialize(DISPATCH, 'tag', 7)
        self.assertIn('record Output', src)
        self.assertEqual(
            run(compile_source(src), 'dispatch__tag_7', [SOURCE, DEST, 16])['variant'], 'Status.Ok'
        )
        with self.assertRaisesRegex(ValueError, 'nominal'):
            specialize(DISPATCH, 'mode', 16)
