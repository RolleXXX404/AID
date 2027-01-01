"""Checked membership, label lists and their complements on the selected word."""

from dataclasses import replace
from itertools import permutations
import unittest

from check import compile_source
from flow import Compute, Ref
from flowcheck import InvalidGraph, verify_graph
from model import run
from mutation_sites import Body
from syntax import AidError

LOOKUP = """proc f(x:u32, data:view<u32,4>)->u32 uses[read(data)] {
    return when(x){in 0..4 -> data[x]; else -> 9;};
}"""
READ = """proc f(s:signal<u32>, a:view<u32,4>)->u32 uses[acquire(s), read(a)]
    ensures[reads(s)==1, observed(s,0) !in 0..4 => result==7] {
    return when (val x=acquire(s)) { 2, in 0..2, 3 -> a[x]; else -> 7; };
}"""
DIV = """proc f(x:i32, d:i32)->i32 uses[] {
    return when (d) { -1, 0 -> 9; else -> x/d; };
}"""
NOMINAL = """enum Mode:u32 { A=1; B=2; C=4294967295; }
proc f(x:u32)->u32 uses[]{
    guard x is Mode else return 7;
    return when(x){Mode.A, Mode.B ->code(x)+1;else->0;};
}"""
STMT = """proc f(n:u32)->u32 uses[] {
    let mut x=n;
    when(x){in 0..4 -> return 9; else -> { x -= 4; }}
    return x;
}"""


def cases():
    for w in (32, 64):
        for labels in ('in 0..4', 'in 0..=3', '3', '0,3', '2,in 0..2,3', '1,0,3,2', 'in 1..4,0'):
            yield LOOKUP.replace('x:u32', f'x:u{w}').replace('in 0..4', labels), 'OK'
        for labels in ('4', 'in 0..5', 'in 0..=4', '3,4', '0,in 1..5', f'2,{2**w - 1}'):
            yield LOOKUP.replace('x:u32', f'x:u{w}').replace('in 0..4', labels), 'E24'
        for labels in ('-1, 0', '0,-1', 'in -1..1', 'in -1..=0', 'in -2..0,0', '2,0,-1'):
            yield DIV.replace('i32', f'i{w}').replace('-1, 0', labels), 'OK'
        yield DIV.replace('i32', f'i{w}').replace('-1, 0', 'in -2..0'), 'E17'
        yield DIV.replace('i32', f'i{w}').replace('-1, 0', '0,1'), 'E16'
        yield DIV.replace('i32', f'i{w}').replace('-1, 0 -> 9; else -> x/d', '-2,2 -> x/d; else -> 9'), 'OK'
        yield DIV.replace('i32', f'i{w}').replace('-1, 0', '0,0'), 'E92'
        yield DIV.replace('i32', f'i{w}').replace('-1, 0', 'in -1..=0,0'), 'E92'
        for select in ('in 0..4', '0,1,2,3', '3,2,1,0', '3,in 0..3'):
            yield STMT.replace('u32', f'u{w}').replace('in 0..4', select), 'OK'
        yield STMT.replace('u32', f'u{w}').replace('in 0..4', '0,2,3'), 'E16'
        yield STMT.replace('u32', f'u{w}').replace('x -= 4', 'x=n;x -= 4'), 'E16'
        yield STMT.replace('u32', f'u{w}').replace('in 0..4', f'in 0..={2**w - 2},{2**w - 1}'), 'E16'
        for ty in (f'f{w}', 'float' if w == 32 else 'double'):
            src = (
                LOOKUP.replace('x:u32', 'x:' + ty)
                .replace('read(data)', 'fp,read(data)')
                .replace('data[x]', '1')
            )
            yield src, 'E12'
            yield src.replace('in 0..4', '0,1'), 'OK'
    yield NOMINAL, 'OK'
    yield NOMINAL.replace('x:u32', 'x:Mode').replace('guard x is Mode else return 7;', ''), 'OK'
    yield NOMINAL.replace('Mode.A, Mode.B', 'Mode.A, Mode.C'), 'E16'
    yield READ, 'OK'
    yield READ.replace('a[x]', 'a[acquire(s)]'), 'E24'
    yield READ.replace('reads(s)==1', 'reads(s)==2'), 'E72'
    yield LOOKUP.replace('(x)', '(val k=x)').replace('data[x]', 'data[k]'), 'OK'
    yield LOOKUP.replace('(x)', '(val k=x)'), 'E24'
    yield LOOKUP.replace('in 0..4', 'in 0..=4294967296'), 'E10'
    yield LOOKUP.replace('in 0..4', 'in 1..1'), 'E92'
    yield LOOKUP.replace('in 0..4', 'in 0..4,2'), 'E92'
    yield 'const ONE:i32= -1;' + DIV.replace('-1, 0', '0,ONE'), 'OK'
    yield 'const ONE:i32= -1;' + DIV.replace('-1, 0', '0,in ONE..0'), 'OK'


class PatternFacts(unittest.TestCase):
    def test_numeric_selector_keeps_and_checks_the_actual_capture(self):
        src = LOOKUP.replace('x:u32', 'x:u32,y:u32').replace('in 0..4', '2')
        m = compile_source(src)
        graph = m.graphs['f']
        entry = graph.blocks[0]
        capture, test = entry.instructions
        self.assertEqual((capture.op, test.op), ('bind', '=='))
        self.assertEqual(test.args[0], capture.result)
        self.assertEqual(capture.args, (Ref('p0', 32),))
        bad = replace(capture, args=(Ref('p1', 32),))
        blocks = (replace(entry, instructions=(bad, test)), *graph.blocks[1:])
        with self.assertRaises(InvalidGraph):
            verify_graph(m.procs['f'], replace(graph, blocks=blocks), m.target)

    def test_decisions(self):
        for source, code in cases():
            with self.subTest(source=source):
                if code == 'OK':
                    compile_source(source)
                else:
                    with self.assertRaises(AidError) as err:
                        compile_source(source)
                    self.assertEqual(err.exception.code, code)

    def test_complement_order_and_extremes(self):
        for labels in permutations('0123'):
            src = STMT.replace('in 0..4', ','.join(labels))
            m = compile_source(src)
            for x in range(7):
                self.assertEqual(run(m, 'f', [x])['result'], 9 if x < 4 else x - 4)
        src = 'proc f(x:u64)->u64 uses[]{return when(x){18446744073709551615,0 -> 7;else->x+1;};}'
        m = compile_source(src)
        for x in (0, 1, 2**64 - 2, 2**64 - 1):
            self.assertEqual(run(m, 'f', [x])['result'], 7 if x in (0, 2**64 - 1) else x + 1)

    def test_acquire_once_and_no_spurious_pattern_mutation(self):
        m = compile_source(READ)
        self.assertEqual(m.ir.count('load atomic i32'), 1)
        for n in (0, 1, 2, 3, 4, 2**32 - 1):
            res = run(m, 'f', [dict(reads=[n, 99]), [100, 101, 102, 103]])
            self.assertEqual(res['result'], 100 + n if n <= 3 else 7)
            self.assertEqual(res['events'].count(['acquire', 's']), 1)
        self.assertFalse(list(Body(READ, m, 'f').generate(['invert', 'boundary'])))

    def test_cfg_verifies_word_and_members_of_disjunction(self):
        src = LOOKUP.replace('x:u32', 'x:u32,y:u32').replace('in 0..4', '0,in 1..4')
        m = compile_source(src)
        graph = m.graphs['f']
        entry = graph.blocks[0]
        for arg in (0, 2):
            changed = 0
            instructions = []
            for op in entry.instructions:
                if isinstance(op, Compute) and op.op == 'in':
                    args = list(op.args)
                    args[arg] = Ref('p1', 32) if arg == 0 else Ref(4, 32)
                    op = replace(op, args=tuple(args))
                    changed += 1
                instructions.append(op)
            self.assertEqual(changed, 1)
            blocks = (replace(entry, instructions=tuple(instructions)), *graph.blocks[1:])
            with self.assertRaises(InvalidGraph):
                verify_graph(m.procs['f'], replace(graph, blocks=blocks), m.target)
