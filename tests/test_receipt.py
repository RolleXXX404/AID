"""Linear completion receipts: definite reads, release and retry after retention."""
from dataclasses import replace
from pathlib import Path
import unittest

from abi import describe, interface
from check import compile_source
from flow import Graph, Stage, Ref
from flowcheck import InvalidGraph, verify_graph
from model import run
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
ACCEPT = (ROOT / 'examples/completion.aid').read_text(encoding='utf-8')
PREFIX = 'proc f(c:receipt<u32,2>, x:u32)->u32 uses[read(c), consume(c) on 7]{'
READS = 'let a=c[0]; let b=c[1];'
MAX = (1 << 32) - 1


class ReceiptTests(unittest.TestCase):
    def reject(self, source, code):
        with self.assertRaises(AidError) as ex:
            compile_source(source)
        self.assertEqual(ex.exception.code, code)

    def test_exact_cqe_or_retain_without_advancing(self):
        module = compile_source(ACCEPT)
        row = [0x8000000000000000, 0xffff_ffff, 3, 0xffff_ffff_ffff_ffff]
        c = dict(row=row, head=MAX, next=0)
        for i in range(4):
            expected = row.copy()
            expected[i] ^= 1 << (63-i)
            out = run(module, 'accept_cqe', [c, *expected])
            self.assertEqual(out['receipts']['c'], c)
            self.assertEqual(out['events'], [['read', 'c', j] for j in range(i+1)] + [['retain', 'c']])
            self.assertEqual(out['result'], i + 1)
        out = run(module, 'accept_cqe', [c, *row])
        self.assertEqual(out['receipts']['c'], dict(row=row,head=0,next=0))
        self.assertEqual(out['events'][-1], ['release', 'c', 0])
        self.assertEqual(out['result'], 0)
        self.assertEqual(c['head'], MAX)

    def test_linear_exits_and_permissions(self):
        for body, code in [
            ('return 7;', 'E30'), ('retain c->7;', 'E33'), ('retain c->x;', 'E33'),
            (READS+'consume c->0;', 'E31'), ('consume c->7;', 'E38'),
            ('stage c[0]=1; retain c->1;', 'E20'), ('publish c->7;', 'E20'),
            ('cancel c->1;', 'E20'), ('let a=c; retain c->1;', 'E13'),
            (READS+'consume c->7; retain c->0;', 'E34'),
            ('let a=c[0]; let b=c[0]; consume c->7;', 'E38'),
            ('let n=add_checked(x,1) else{return 1;} retain c->0;', 'E30'),
        ]:
            with self.subTest(body=body):
                self.reject(PREFIX + body + '}', code)
        self.reject(PREFIX.replace('read(c),', '') + READS + 'consume c->7;}', 'E21')
        self.reject(PREFIX.replace(', consume(c) on 7', '') + 'retain c->1;}', 'E21')
        self.reject(PREFIX.replace('x:u32', 'x:slot<u32,1>') + 'retain c->1;}', 'E22')
        self.reject(PREFIX.replace('x:u32', 'x:receipt<u32,1>') + 'retain c->1;}', 'E22')
        self.reject(PREFIX.replace('receipt','view') + 'retain c->1;}', 'E20')
        self.reject(PREFIX.replace('receipt','slot').replace('read(c), ','').replace('consume(c)','publish(c)') +
                    'retain c->1;}', 'E20')

    def test_intersection_on_live_edges(self):
        source = PREFIX + 'if x==0 {let a=c[0];}else{let b=c[1];}consume c->7;}'
        self.reject(source, 'E38')
        good = PREFIX + 'if x==0 {let a=c[0];}else{let b=c[1];}'+READS+'consume c->7;}'
        m = compile_source(good)
        self.assertEqual(m.ir.count('store atomic'), 1)
        self.assertEqual(m.ir.count('load volatile i32'), 4)
        for i in (0,1):
            c = dict(row=[9,2],head=6,next=7)
            out = run(m, 'f', [c,i])
            self.assertEqual(out['events'][0], ['read','c',i])
            self.assertEqual(out['receipts']['c']['head'], 7)

    def test_retained_arm_excluded_from_required_reads(self):
        mod = compile_source(PREFIX + 'if x==0 {retain c->1;}else{let a=c[0];}let b=c[1]; consume c->7;}')
        c = dict(row=[3,4],head=0,next=1)
        self.assertEqual(run(mod,'f',[c,0])['events'], [['retain','c']])
        self.assertEqual(run(mod,'f',[c,1])['result'], 7)

    def test_index_must_name_one_word_to_count(self):
        self.reject(PREFIX + 'guard x<2 else{retain c->1;} let a=c[x];let b=c[1];consume c->7;}', 'E38')
        compile_source(PREFIX + 'guard x==0 else{retain c->1;} let a=c[x];let b=c[1];consume c->7;}')

    def test_abi(self):
        module = compile_source(ACCEPT,'riscv64')
        fn, = describe(module)['procedures']
        slot, head, nxt = fn['arguments'][:3]
        self.assertEqual((slot['role'],slot['writable'],slot['bytes']), ('receipt',False,32))
        self.assertEqual((head['role'],head['writable'],head['atomic']), ('head',True,True))
        self.assertEqual(nxt['extension'], 'signext')
        self.assertIn('const uint64_t *p0, _Atomic uint32_t *p0head', interface(module,'c'))
        self.assertIn('p0: *const u64, p0head: *mut u32', interface(module,'rust'))
        self.assertIn('store atomic i32 %p0next, ptr %p0head release, align 4',module.ir)
        self.assertNotIn('store i64', module.ir)
        with self.assertRaisesRegex(AidError, 'E07'):
            compile_source(ACCEPT, 'wasm32')

    def test_model_rejects_bad_snapshots(self):
        m = compile_source(ACCEPT)
        for item in [dict(row=[0]*4,tail=0,next=1),dict(row=[0]*4,head=True,next=1),
                     dict(row=[0]*4,head=0,next=1<<32), dict(row=[0]*3,head=0,next=1)]:
            with self.assertRaises(ValueError):
                run(m,'accept_cqe',[item,0,0,0,0])

    def test_graph_rechecks_receipt_independently(self):
        m = compile_source(PREFIX + 'if x==0 {let a=c[0];}else{let a=c[0];}let b=c[1];consume c->7;}')
        proc, graph = m.procs['f'], m.graphs['f']
        e,a,b,j = graph.blocks
        bad_arm = replace(b, instructions=())
        for blocks in [
            (e,a,bad_arm,j),
            (e,a,b,replace(j,end=replace(j.end,op='retain'))),
            (e,a,b,replace(j,end=replace(j.end,op='publish'))),
            (e,a,b,replace(j,instructions=(Stage(j.end.token,'c',0,Ref(1,32)),)+j.instructions)),
        ]:
            with self.assertRaises(InvalidGraph):
                verify_graph(proc, Graph(blocks), m.target)
        with self.assertRaisesRegex(InvalidGraph,'declared effect'):
            verify_graph(replace(proc,effects=proc.effects[1:]), graph, m.target)

    def test_contextual_identifiers(self):
        m = compile_source('proc consume(receipt:u64)->u64 uses[]{let retain=receipt;return retain;}')
        self.assertEqual(run(m,'consume',[5])['result'], 5)
