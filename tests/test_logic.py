"""Both edges of a condition have separate evidence and separate read histories."""

from dataclasses import replace
from itertools import product
from pathlib import Path
import unittest

from check import compile_source
from flow import Branch, Compute
from flowcheck import InvalidGraph, verify_graph
from loopir import POLICIES
from model import run
from postcheck import group_claims
from semantic_verify import analyze, replay
from syntax import AidError

EXAMPLE = (Path(__file__).resolve().parents[1] / 'examples/systems/short_circuit.aid').read_text('ascii')
DIVIDE = """proc f(n:u32,d:u32)->bool uses[]
    ensures[result==(d!=0 && n/d>2)] {
    return d!=0 && n/d>2;
}"""
GUARD = """proc f(n:u32,d:u32)->u32 uses[]{
    guard d!=0 && n/d>2 else return 7;
    return n%d;
}"""
BOUND = """proc f(x:u32,a:view<u32,4>)->u32 uses[read(a)]{
    if x>=4 || a[x]==0 {return 0;}
    return a[x];
}"""
MIXED = """proc f(x:u32,a:view<u32,4>)->u32 uses[read(a)]{
    return when{!(x>=4 || a[x]==0) -> a[x];else->0;};
}"""
INDEPENDENT = """proc f(a:signal<u32>,b:signal<u32>,enable:bool)->bool uses[acquire(a),acquire(b)]
    ensures[!enable=>reads(a)==0, enable=>reads(a)==1,
            reads(b)>0=>before(a,0,b,0),
            result==(enable && observed(a,0)!=0 && observed(b,0)!=0)] {
    return enable && acquire(a)!=0 && acquire(b)!=0;
}"""
POLL = """proc f(a:signal<u32>,b:signal<u32>)->u32 uses[acquire(a),acquire(b)] {
    let mut x:u32=0;
    do limit 7 { x=acquire(a); } when x>6 || acquire(b)==0 exhausted return 7;
    return x+1;
}"""
RECEIPT = """proc f(r:receipt<u32,1>,g:bool)->u32 uses[read(r),consume(r) on 0] {
    guard g && r[0]!=0 else retain r->1;
    consume r->0;
}"""
CALL = """fn check(x:u32)->bool requires[x!=0] ensures[result==(10/x>0)]=10/x>0;
proc f(y:u32)->bool uses[] ensures [result==(y!=0 && 10/y>0)] {
    return y!=0 && check(y);
}"""
CAST = """value class I(val k:u32) in 0..4;
proc f(x:u32,a:view<u32,4>)->bool uses[read(a)]{return x is I && a[x.k]==0;}"""
CELL = """proc f(x:edit view<u32,1>,g:bool)->u32 uses[read(x),write(x)]{
    guard g && x[0]<10 else return 7;
    return x[0]+1;
}"""
MASK = """proc f(a:u32,b:u32)->u32 uses[]{
    guard (a&1)==1 && (b&1)==1 else return 0;
    return a/(b&1);
}"""
CHAIN = 'proc f(x:bool,y:bool,z:bool)->bool uses[]{return x || y && !z;}'
COUNTER = """proc f(x:bool,y:bool)->bool uses[]{
    let mut flag:bool=false;
    for i in 0..5 {flag=flag || (x && i==2) || y;}
    return flag;
}"""


def cases():
    for src in (
        DIVIDE,
        GUARD,
        BOUND,
        MIXED,
        INDEPENDENT,
        POLL,
        RECEIPT,
        CALL,
        CAST,
        CELL,
        MASK,
        CHAIN,
        COUNTER,
    ):
        yield src, 'OK'
    for text, source, replacement, expected in (
        (DIVIDE, 'd!=0 && n/d>2;', 'd==0 || n/d>2;', 'E72'),
        (DIVIDE, 'd!=0 && n/d>2;', 'd!=0 || n/d>2;', 'E17'),
        (GUARD, 'd!=0 &&', 'd==0 ||', 'E17'),
        (GUARD, 'd!=0 &&', '!(d==0) &&', 'OK'),
        (GUARD, 'd!=0 &&', 'd>=1 &&', 'OK'),
        (GUARD, 'n/d>2', '(n<9 || n/d>2)', 'OK'),
        (GUARD, 'n/d>2', '(n==0 || d==n)', 'OK'),
        (BOUND, '||', '&&', 'E24'),
        (BOUND, '>=4', '>4', 'E24'),
        (MIXED, '||', '&&', 'E24'),
        (MIXED, '!(x>=4 || a[x]==0)', 'x<4 && a[x]!=0', 'OK'),
        (INDEPENDENT, 'enable && acquire', 'enable || acquire', 'E72'),
        (INDEPENDENT, 'before(a,0,b,0)', 'before(b,0,a,0)', 'E72'),
        (INDEPENDENT, 'acquire(b)!=0', 'true', 'E72'),
        (POLL, '||', '&&', 'E16'),
        (POLL, 'x>6 || acquire(b)==0', '!(x<=6 && acquire(b)!=0)', 'OK'),
        (POLL, 'x+1', 'acquire(a)+1', 'E16'),
        (RECEIPT, '&&', '||', 'E38'),
        (RECEIPT, 'g && r[0]!=0', 'r[0]!=0 || g', 'OK'),
        (CALL, 'y!=0 && check', 'y==0 && check', 'E76'),
        (CALL, 'y!=0 && check', 'y!=0 || check', 'E76'),
        (CAST, '&&', '||', 'E91'),
        (CELL, '&&', '||', 'E16'),
        (CELL, 'return x[0]+1;', 'x[0]=10;return x[0]+1;', 'E16'),
        (MASK, '&&', '||', 'E17'),
        (CHAIN, 'y && !z', 'y && 1', 'E10'),
        (CHAIN, 'x ||', 'false ||', 'OK'),
        (CHAIN, '||', '=>', 'E02'),
    ):
        yield text.replace(source, replacement), expected
    for limit in (1, 4, 16, 64, 256):
        yield POLL.replace('limit 7', f'limit {limit}'), 'OK'
    for w in (32, 64):
        yield f'proc f(n:i{w},d:i{w})->bool uses[]{{return d!=0 && d!= -1 && n/d>0;}}', 'OK'
        yield f'proc f(n:i{w},d:i{w})->bool uses[]{{return d!=0 && n/d>0;}}', 'E16'
        yield f'proc f(n:i{w},d:i{w})->i{w} uses[]{{if d==0 || d== -1{{return 0;}}return n%d;}}', 'OK'
    for val, op in [('false', '&&'), ('true', '||')]:
        yield f'proc f(x:u32)->bool uses[]{{return {val} {op} x+1==0;}}', 'E16'
        yield f'proc f(s:signal<u32>)->bool uses[]{{return {val} {op} acquire(s)==1;}}', 'E21'
        yield f'proc f(x:u32)->bool uses[]{{return {val} {op} x;}}', 'E12'
    yield 'const MODE:bool=true || false && false;proc f()->bool uses[]{return MODE;}', 'OK'
    yield 'proc f(x:bool)->bool uses[]{return when{x->false || x\n!x ->true\nelse->false};}', 'OK'
    for op in ('&&', '||'):
        for count, expected in [(128, 'OK'), (129, 'E90')]:
            expr = op.join(['x'] * count)
            yield f'proc f(x:bool)->bool uses[]{{if {expr}{{return true;}}return false;}}', expected


class ShortCircuit(unittest.TestCase):
    def test_decisions(self):
        for source, code in cases():
            with self.subTest(source=source):
                if code == 'OK':
                    compile_source(source)
                else:
                    with self.assertRaises(AidError) as err:
                        compile_source(source)
                    self.assertEqual(err.exception.code, code)

    def test_priority_and_conditional_execution(self):
        module = compile_source(CHAIN)
        counter = compile_source(COUNTER)
        for x, y, z in product((False, True), repeat=3):
            self.assertIs(run(module, 'f', [x, y, z])['result'], x or y and not z)
            self.assertIs(run(counter, 'f', [x, y])['result'], x or y)
        mod = compile_source(BOUND)
        for x in (0, 1, 2, 3, 4, 2**32 - 1):
            values = [11, 0, 13, 14]
            r = run(mod, 'f', [x, values])
            self.assertEqual(r['result'], values[x] if x < 4 else 0)
            self.assertEqual(len(r['events']), 0 if x >= 4 else 1 if x == 1 else 2)

    def test_predicate_does_not_duplicate_a_call_or_read(self):
        for group in (1, 8):
            with group_claims(group):
                m = compile_source(INDEPENDENT)
                self.assertEqual(m.ir.count('load atomic i32'), 2)
                for x, y, z in product((False, True), repeat=3):
                    a, b = [int(y)] if x else [], [int(z)] if x and y else []
                    result = run(m, 'f', [dict(reads=a), dict(reads=b), x])
                    self.assertIs(result['result'], x and y and z)
                    self.assertEqual(
                        result['events'], [['acquire', 'a']] * len(a) + [['acquire', 'b']] * len(b)
                    )
        m = compile_source(CALL)
        self.assertEqual(m.ir.count('call i1'), 1)
        self.assertIs(run(m, 'f', [0])['result'], False)
        self.assertIs(run(m, 'f', [5])['result'], True)

    def test_repeated_observations_in_retry(self):
        for src in (POLL, POLL.replace('x>6 || acquire(b)==0', '!(x<=6 && acquire(b)!=0)')):
            m = compile_source(src)
            for a, b, want in [
                ([9, 5, 1], [0, 1], 2),
                ([9] * 7, [], 7),
                ([0], [1], 1),
                ([6] * 7, [0] * 7, 7),
            ]:
                result = run(m, 'f', [dict(reads=a), dict(reads=b)])
                self.assertEqual(result['result'], want)
                self.assertEqual(len(result['events']), len(a) + len(b))
            for mode in POLICIES:
                ir = m.llvm_ir(loops=mode)
                self.assertEqual(ir.count('load atomic i32') % 2, 0)
                if mode == 'keep':
                    self.assertEqual(ir.count('load atomic i32'), 2)

    def test_cfg_verifies_the_dominating_edge(self):
        for source, index in ((DIVIDE, 0), (BOUND, 0), (CAST, 0), (MASK, 1)):
            m = compile_source(source)
            real = m.graphs['f']
            entry = real.blocks[index]
            self.assertIsInstance(entry.end, Branch)
            flipped = replace(entry.end, yes=entry.end.no, no=entry.end.yes)
            blocks = (*real.blocks[:index], replace(entry, end=flipped), *real.blocks[index + 1 :])
            with self.subTest(src=source), self.assertRaises(InvalidGraph):
                verify_graph(m.procs['f'], replace(real, blocks=blocks), m.target)
        m = compile_source(RECEIPT)
        graph = m.graphs['f']
        retain, consume = graph.blocks[-2:]
        # A change in the gate alone still reaches the required read before
        # consuming. Changing the disposition puts consume on a skipped path.
        blocks = (*graph.blocks[:-2], replace(retain, end=consume.end), replace(consume, end=retain.end))
        with self.assertRaisesRegex(InvalidGraph, 'incomplete receipt observation'):
            verify_graph(m.procs['f'], replace(graph, blocks=blocks), m.target)
        for block in compile_source(GUARD).graphs['f'].blocks:
            self.assertFalse(
                any(isinstance(op, Compute) and op.op in ('&&', '||') for op in block.instructions)
            )

    def test_mutation_and_witness_replay(self):
        src = 'proc f(x:bool,y:bool)->bool uses[] ensures[result==(x && y)]{return x && y;}'
        report = analyze(src, operators=['invert'])
        self.assertGreaterEqual(report['counts']['contract_rejected'], 2)
        for mutation in report['mutations']:
            self.assertTrue(replay(report, mutation['id'])['verified'])
