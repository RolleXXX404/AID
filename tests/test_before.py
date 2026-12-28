"""Strict local event order. Deliberately independent of the memory model."""

from dataclasses import replace
from itertools import combinations
from pathlib import Path
import unittest

from abi import describe
from check import compile_source, compile_with_proofs
from flow import Compute, Graph
from model import run
from specialize import specialize
from syntax import AidError

LAB = Path(__file__).resolve().parents[1] / 'verification/lab'
LIMITS = (1, 4, 16, 64, 256)


def source(stem):
    return (LAB / f'{stem}.aid').read_text(encoding='ascii')


ORDER_AB = source('OrderAB')
ORDER_BA = source('OrderBA')
SNAPSHOT = source('Snapshot')
FRAME = source('FrameGateHistory')
ORDERED_FRAME = source('FrameGateOrdered')
REVERSED = ORDER_BA.replace('\n    ] {', ',\n        before(epoch, 0, payload, 0)\n    ] {')
ABA = """proc aba(a:signal<u32>,b:signal<u64>,i:u64,j:u32)->u32 uses[acquire(a),acquire(b)]
   ensures [reads(a)==2 && reads(b)==1, result==observed(a,0),
            before(a,0,b,0), before(b,0,a,1), before(a,0,a,1),
            !before(a,0,a,0), !before(a,1,b,0),
            i<2 && j<2 => (i==0 && j==1 => before(a,i,a,j)),
            i<2 => (i==0 || before(b,0,a,i)),
            j==0 => before(a,j,b,reads(b)-1)] {
    let v=acquire(a);
    let saved=v;
    let x=acquire(b);
    let y=acquire(a);
    return saved;
}"""

EXCLUSIVE = """proc select_one(a:signal<u32>,b:signal<u32>,mode:u32)->u32
    uses[acquire(a),acquire(b)] ensures [CLAIM] {
    if mode==0 {return acquire(a);} else {return acquire(b);}
}"""
BRANCH = """proc split(a:signal<u32>,b:signal<u32>,mode:u32)->u32 uses[acquire(a),acquire(b)]
    ensures [reads(a)==1 && reads(b)==1,
             mode==0 => before(a,0,b,0), mode!=0 => before(b,0,a,0)] {
    if mode==0 {let x=acquire(a);let y=acquire(b);}
    else {let y=acquire(b);let x=acquire(a);}
    return 0;
}"""
NESTED = """proc nested(a:signal<u32>,b:signal<u32>,c:signal<u32>)->u32
    uses[acquire(a),acquire(b),acquire(c)]
    ensures [reads(a)>0 && reads(c)==1,
             before(a,reads(a)-1,c,0), reads(b)>0 => before(a,0,b,0),
             reads(b)>0 => before(b,reads(b)-1,c,0),
             reads(b)==2 => before(b,0,a,reads(a)-1),
             reads(b)==2 => before(a,reads(a)-1,b,1)] {
    do limit 2 {
        do limit 2 {let x=acquire(a);} when x==0 exhausted return acquire(c);
    } when acquire(b)==0 exhausted return acquire(c);
    return acquire(c);
}"""
LAZY = """proc choose(a:signal<u32>, b:signal<u32>, c:signal<u32>)->u32
    uses[acquire(a),acquire(b),acquire(c)]
    ensures [observed(a,0)==0 => before(a,0,b,0) && before(b,0,a,1) && reads(c)==0,
             observed(a,0)!=0 => before(a,0,c,0) && before(c,0,a,1) && reads(b)==0] {
    let v=when(val x=acquire(a)){0 -> acquire(b);else -> acquire(c);};
    return v+%acquire(a);
}"""
EARLY = """proc early(a:signal<u32>, b:signal<u32>)->u32 uses[acquire(a),acquire(b)]
    ensures [reads(a)>0, reads(b)==0 || before(a,0,b,0),
             reads(b)>0 => before(b,0,a,1)] {
    let v=acquire(a);
    if v==0 {return v;}
    let w=acquire(b);
    return acquire(a);
}"""


def bounded(limit, *, ordered=True):
    clause = 'before(a,reads(a)-1,b,0),' if ordered else ''
    return f"""proc bounded(a:signal<u32>, b:signal<u64>)->u64 uses[acquire(a),acquire(b)]
     ensures [reads(a)>=1 && reads(a)<={limit},reads(b)==1,
              {clause}result==observed(b,0)] {{
     do {{let x=acquire(a);}} when x==0 limit {limit} exhausted return acquire(b);
     return acquire(b);
    }}"""


def schedules(text):
    """Shuffle writer and reader in SC. Run each event history in the AID model."""
    module = compile_source(text)
    order = [event[1] for event in run(module, 'snapshot', [0, 0])['events'] if event[0] == 'acquire']
    for pos in combinations(range(4), 2):
        mem = {'epoch': 0, 'payload': 0}
        writer = iter([('payload', 42), ('epoch', 1)])
        reader = iter(order)
        trace = []
        words = {}
        for i in range(4):
            if i in pos:
                name, value = next(writer)
                mem[name] = value
                trace.append(['writer', name, value])
            else:
                name = next(reader)
                words[name] = mem[name]
                trace.append(['reader', name, mem[name]])
        out = run(module, 'snapshot', [{'reads': [words[n]]} for n in ('epoch', 'payload')])
        assert out['events'] == [['acquire', n] for n in order]
        yield dict(trace=trace, result=out['result'], stale=words['epoch'] == 1 and out['result'] != 42)


def order_cases():
    for src in (ORDER_AB, ORDER_BA, SNAPSHOT, ORDERED_FRAME, ABA, BRANCH, NESTED, LAZY, EARLY):
        yield src, 'OK'
    for limit in LIMITS:
        yield bounded(limit), 'OK'
    yield REVERSED, 'E72'
    yield SNAPSHOT.replace('epoch, 0, payload, 0', 'epoch, 0, epoch, 0'), 'E72'
    yield SNAPSHOT.replace('before(epoch, 0, payload, 0)', 'before(epoch, 1, payload, 0)'), 'E72'
    yield BRANCH.replace('mode!=0 => before(b,0,a,0)', 'before(a,0,b,0)'), 'E72'
    yield LAZY.replace('before(a,0,c,0)', 'before(a,0,b,0)'), 'E72'
    yield NESTED.replace('before(a,reads(a)-1,c,0)', 'before(c,0,a,reads(a)-1)'), 'E72'
    yield NESTED.replace('before(b,0,a,reads(a)-1)', 'before(a,reads(a)-1,b,0)'), 'E72'
    yield EARLY.replace('reads(b)==0 || ', ''), 'E72'
    yield ORDERED_FRAME.replace('reads(route) > 0 => before', 'before'), 'E72'
    yield (
        ORDERED_FRAME.replace(
            'before(ready, reads(ready) - 1, route, 0)', 'before(route, 0, ready, reads(ready) - 1)'
        ),
        'E72',
    )
    for clause, status in (
        ('before(a,0,b,0)', 'E72'),
        ('!before(a,0,b,0)', 'E72'),
        ('reads(a)==0 || reads(b)==0 || before(a,0,b,0)', 'OK'),
        ('reads(a)>0 && reads(b)>0 => before(a,0,b,0)', 'OK'),
        ('!(reads(a)>0 && reads(b)>0 && before(a,0,b,0))', 'OK'),
        ('reads(a)==0 || !before(a,0,a,0)', 'OK'),
        ('reads(a)==0 || !before(a,reads(a)-1,a,0)', 'OK'),
        ('reads(a)==0 => before(a,reads(a)-1,b,0)', 'E72'),
        ('reads(a)==0 || before(a,0,mode,0)', 'E70'),
        ('before(a,0,b,reads(b)==0)', 'E71'),
        ('before(a,before(a,0,a,0),a,0)', 'E71'),
        ('before(unknown,0,b,0)', 'E70'),
        ('before(a,0,b)', 'E02'),
        ('before(a,0,b,0,0)', 'E02'),
        ('before(a,0,b,0)==0', 'E71'),
    ):
        yield EXCLUSIVE.replace('CLAIM', clause), status
    for sub, status in (
        ('a,0,b,0', 'OK'),
        ('b,0,a,1', 'OK'),
        ('a,1,b,0', 'E72'),
        ('a,i,b,0', 'E72'),
        ('a,0,b,j', 'E72'),
        ('a,0,b,1', 'E72'),
        ('a,0x1_0000_0000,b,0', 'E72'),
        ('a,0,b,0xffff_ffff_ffff_ffff', 'E72'),
        ('a,reads(a)-2,b,0', 'OK'),
        ('a,reads(a)-3,b,0', 'E72'),
        ('a,0,b,reads(b)-%1', 'OK'),
        ('a,observed(b,0)&0,b,0', 'OK'),
        ('b,0,a,reads(b)', 'OK'),
        ('a,(observed(a,0)&0),b,0', 'OK'),
    ):
        yield ABA.replace('before(a,0,b,0)', f'before({sub})', 1), status
    yield ABA.replace('before(a,0,b,0)', 'i==0x1_0000_0000 => before(a,i,b,0)', 1), 'E72'
    yield ABA.replace('before(a,0,b,0)', 'j==0 => before(a,i&0,b,j)', 1), 'OK'
    yield ABA.replace('before(a,0,b,0)', 'before(a,i,b,0) || i>0', 1), 'E72'
    yield ABA.replace('before(a,0,b,0)', 'i>0 || before(a,i,b,0)', 1), 'OK'
    yield 'fn g(x:u32)->u32 requires [before(x,0,x,0)] = x;', 'E75'
    yield 'proc f(x:signal<u32>)->u32 uses[]{return before(x,0,x,0);}', 'E70'
    yield 'fn before(x:u32)->u32=x;proc f(x:u32)->u32 uses[]{return before(x);}', 'OK'
    yield 'value class I(u32) in 0..4;' + ABA.replace('before(a,0,b,0)', 'before(a,I(0),b,0)', 1), 'E71'
    yield 'module ipc {pub ' + SNAPSHOT[SNAPSHOT.index('proc snapshot') :] + '}', 'OK'
    yield specialize(ABA, 'i', 0), 'OK'


class OrderTests(unittest.TestCase):
    def test_decisions(self):
        for i, (src, expected) in enumerate(order_cases()):
            with self.subTest(case=i, program=src):
                try:
                    compile_source(src)
                except AidError as ex:
                    self.assertEqual(ex.code, expected, ex)
                else:
                    self.assertEqual(expected, 'OK')

    def test_counterexamples_preserve_exact_order(self):
        for src, cause, order in (
            (REVERSED, 'false', ['payload', 'epoch']),
            (EARLY.replace('reads(b)==0 || ', ''), 'undefined', ['a']),
            (
                SNAPSHOT.replace('epoch, 0, payload, 0', 'payload, 0, payload, 0'),
                'false',
                ['epoch', 'payload'],
            ),
        ):
            with self.assertRaises(AidError) as err:
                compile_source(src)
            example = err.exception.counterexample
            self.assertEqual(err.exception.code, 'E72')
            self.assertEqual(example['cause'], cause)
            self.assertEqual(example['acquire_order'], order)
        with self.assertRaises(AidError) as err:
            compile_source(EXCLUSIVE.replace('CLAIM', 'before(a,0,b,0)'))
        self.assertEqual(err.exception.counterexample['cause'], 'undefined')
        self.assertEqual(len(err.exception.counterexample['acquire_order']), 1)

    def test_order_is_verified_again_after_cfg_mutation(self):
        m, (proof,) = compile_with_proofs(SNAPSHOT)
        self.assertEqual(proof.conditions, 4)
        self.assertNotRegex(proof.query, r'\((forall|exists|Array)\b')
        self.assertIn('before(epoch, 0, payload, 0)', describe(m)['procedures'][0]['ensures'])
        graph = m.graphs['snapshot']
        inst = list(graph.blocks[0].instructions)
        sites = [i for i, v in enumerate(inst) if isinstance(v, Compute) and v.op == 'acquire']
        a, b = sites
        inst.insert(a, inst.pop(b))
        m.graphs['snapshot'] = Graph(
            (replace(graph.blocks[0], instructions=tuple(inst)), *graph.blocks[1:])
        )
        with self.assertRaises(AidError) as err:
            _ = m.ir
        self.assertEqual(err.exception.counterexample['acquire_order'], ['payload', 'epoch'])

    def test_sc_control(self):
        for source_text, failures in ((ORDER_AB, 0), (ORDER_BA, 1), (SNAPSHOT, 0)):
            traces = list(schedules(source_text))
            self.assertEqual(len(traces), 6)
            self.assertEqual(sum(r['stale'] for r in traces), failures)
