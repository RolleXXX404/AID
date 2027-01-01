"""Bounds from both evaluated operands, with no second read or wraparound."""

from dataclasses import replace
from itertools import product
from typing import get_type_hints
import unittest

from check import State, Value, compile_source, compile_with_proofs
from flow import Compute, Graph, Ref
from flowcheck import InvalidGraph, verify_graph
from model import run
from syntax import AidError, Node

SIZE = """proc f(n:u32, bytes:u32)->u32 uses[] {
    guard n <= 65536 else return 0;
    guard bytes >= 32 + 8*n else return 0;
    return (bytes - 32) >> 2;
}"""
INDEX = 'proc f(a:view<u32,4>,x:u32,n:u32)->u32 uses[read(a)]{guard n<=4 else return 0;guard x<n else return 0;return a[x];}'
FAMILY = 'const TRIES:u32=4;proc f()->u32 uses[] ensures [all i in 0..TRIES-1 {i<3}] {return 1;}'
RETRY = 'proc f(s:signal<u32>,n:u32)->u32 uses[acquire(s)]{guard n<=7 else return 0;let mut x:u32=0;do limit 3{x=acquire(s);}when x>=n exhausted return 0;return x+1;}'
SAME = """proc f(x:u32, y:u32)->u32 uses[] {
    let d:u32 = when { x!=x -> 4294967295; else -> 1; };
    return d+1;
}"""
SAVED = """proc f(s:signal<u32>)->u32 uses[acquire(s)] {
    let n=acquire(s);
    let d:u32=when {n!=n -> 4294967295; else -> 1;};
    return d+1;
}"""


def self_comparisons():
    for ty in ('u32', 'u64', 'i32', 'i64'):
        start = f'proc f(x:{ty})->{ty} uses[]{{'
        for cond in ('x<x', 'x>x', 'x!=x'):
            for expr in ('x+1', 'x-1'):
                yield start + f'guard {cond} else return 0;return {expr};}}', 'E16'
            yield start + f'let mut d:{ty}=1;if {cond}{{d=x;}}return d+1;}}', 'OK'
        for cond in ('x>=x', 'x<=x', 'x==x'):
            yield start + f'if {cond}{{return 0;}}return x+1;}}', 'E16'
            yield start + f'let mut d=x;if {cond}{{d=1;}}return d+1;}}', 'OK'
    yield SAME, 'OK'
    yield SAME.replace('x!=x', 'x!=y'), 'E16'
    yield SAVED, 'OK'
    yield SAVED.replace('n!=n', 'n!=acquire(s)'), 'E16'
    yield SAVED.replace('let n=acquire(s);', '').replace('n!=n', 'acquire(s)!=acquire(s)'), 'E16'
    for ty in ('float', 'double'):
        yield SAME.replace('x:u32', 'x:' + ty).replace('uses[]', 'uses[fp]'), 'E16'
    yield (
        'proc f(x:u32,q:slot<u32,1>)->u32 uses[publish(q) on 0]{if x!=x {publish q->0;} cancel q->1;}',
        'E32',
    )


def computed_cases():
    yield from self_comparisons()
    for src in [SIZE, INDEX, RETRY, FAMILY]:
        yield src, 'OK'
    for old, new, status in [
        ('bytes >= 32 + 8*n', '32 + 8*n <= bytes', 'OK'),
        ('bytes >= 32 + 8*n', 'bytes == 32 + 8*n', 'OK'),
        ('bytes >= 32 + 8*n', 'bytes > 31 + 8*n', 'OK'),
        ('bytes >= 32 + 8*n', 'bytes >= 31 + 8*n', 'E16'),
        ('bytes >= 32 + 8*n', 'bytes >= 32 +% 8*n', 'E16'),
        ('n <= 65536', 'n <= 0xffff_ffff', 'E16'),
        ('guard bytes >= 32 + 8*n else return 0;', 'if 32+8*n > bytes {return 0;}', 'OK'),
        ('guard bytes >= 32 + 8*n else return 0;', 'if n!=1 {guard bytes >= 32+8*n else return 0;}', 'E16'),
    ]:
        yield SIZE.replace(old, new), status
    yield SIZE.replace('u32', 'u64'), 'OK'
    yield (
        SIZE.replace('n:u32, bytes:u32', 'n:u32, b:u32')
        .replace('guard n', 'let mut bytes=b;guard n')
        .replace('return (bytes', 'bytes=0;return (bytes'),
        'E16',
    )
    for test, status in [
        ('x<=n', 'E24'),
        ('n>x', 'OK'),
        ('x<(n&3)', 'OK'),
        ('x==n', 'E24'),
        ('x<=n-1', 'E16'),
        ('x!=n', 'E24'),
    ]:
        yield INDEX.replace('x<n', test), status
    yield INDEX.replace('guard x<n else return 0;', 'if x>=n {return 0;}'), 'OK'
    yield INDEX.replace('n<=4', 'n<4').replace('x<n', 'n==x'), 'OK'
    yield RETRY.replace('x+1', 'acquire(s)+1'), 'E16'
    yield RETRY.replace('return x+1', 'x=acquire(s);return x+1'), 'E16'
    yield RETRY.replace('x>=n', 'x>n'), 'OK'
    yield RETRY.replace('guard n<=7 else return 0;', ''), 'OK'
    yield RETRY.replace('guard n<=7 else return 0;', '').replace('x>=n', 'x>n'), 'E16'
    yield FAMILY.replace('0..TRIES-1', '1-1..1+2'), 'OK'
    yield FAMILY.replace('0..TRIES-1', '0..0-1'), 'E16'
    yield FAMILY.replace('0..TRIES-1', '0..0xffff_ffff_ffff_ffff+1'), 'E16'
    yield FAMILY.replace('0..TRIES-1', '0..TRIES+253'), 'E80'
    yield FAMILY.replace('0..TRIES-1', '0..TRIES-1-1'), 'E02'
    yield FAMILY.replace('0..TRIES-1', '0..TRIES-TRIES'), 'OK'
    yield (
        FAMILY.replace('const TRIES:u32=4;', 'module hw {pub const TRIES:u32=4;}').replace(
            '..TRIES-1', '..hw::TRIES-1'
        ),
        'OK',
    )
    yield 'proc f(x:u32,n:u32)->u32 uses[]{let y=n&0;guard x!=y else return 0;return x-1;}', 'OK'
    yield 'proc f(x:u32,n:u32)->u32 uses[]{let y=n&1;guard x!=y else return 0;return x-1;}', 'E16'
    yield (
        'proc f(q:slot<u32,1>,x:u32,n:u32)->u32 uses[publish(q) on 0]{guard x<n else {cancel q->1;}publish q->0;}',
        'E32',
    )


class ComputedTests(unittest.TestCase):
    def test_self_comparison_depends_on_definition(self):
        m = compile_source(SAME)
        graph = m.graphs['f']
        self.assertEqual(run(m, 'f', [1, 0])['result'], 2)
        entry = graph.blocks[0]
        (test,) = entry.instructions
        self.assertEqual(test.args[0], test.args[1])
        different = replace(test, args=(test.args[0], Ref('p1', 32)))
        blocks = (replace(entry, instructions=(different,)), *graph.blocks[1:])
        with self.assertRaisesRegex(InvalidGraph, 'outside 32 bits'):
            verify_graph(m.procs['f'], replace(graph, blocks=blocks), m.target)
        m = compile_source(SAVED)
        self.assertEqual(m.ir.count('load atomic i32'), 1)
        self.assertEqual(run(m, 'f', [dict(reads=[0, 1])])['events'], [['acquire', 's']])

    def test_comparison_type_can_be_resolved_by_tools(self):
        self.assertEqual(get_type_hints(State)['comparison'], tuple[Node, Value, Value] | None)

    def test_examples(self):
        for i, (src, status) in enumerate(computed_cases()):
            with self.subTest(case=i):
                try:
                    compile_source(src)
                except AidError as ex:
                    self.assertEqual(ex.code, status, str(ex))
                else:
                    self.assertEqual(status, 'OK')

    def test_value_bounds_and_single_acquisition(self):
        m = compile_source(SIZE)
        for k, n in product((0, 1, 7, 65536, 65537), (0, 31, 32, 33, 40, 64, 65536 * 8 + 32, 2**32 - 1)):
            self.assertEqual(
                run(m, 'f', [k, n])['result'], (n - 32) // 4 if k <= 65536 and n >= 32 + 8 * k else 0
            )
        m = compile_source(RETRY)
        self.assertEqual(m.ir.count('load atomic i32'), 3)
        for seq, res, used in [([5], 6, 1), ([10, 7, 6], 7, 3), ([7, 7, 7], 0, 3)]:
            out = run(m, 'f', [{'reads': seq}, 7])
            self.assertEqual((out['result'], len(out['events'])), (res, used))

    def test_independent_graph_rejects_reversed_order(self):
        for src, old, new in [(SIZE, '>=', '<'), (INDEX, '<', '>=')]:
            m = compile_source(src)
            graph = m.graphs['f']
            changed = Graph(
                tuple(
                    replace(
                        block,
                        instructions=tuple(
                            replace(inst, op=new) if isinstance(inst, Compute) and inst.op == old else inst
                            for inst in block.instructions
                        ),
                    )
                    for block in graph.blocks
                )
            )
            with self.assertRaises(InvalidGraph):
                verify_graph(m.procs['f'], changed, m.target)

    def test_compact_bound_does_not_change_proof_or_code(self):
        a, pa = compile_with_proofs(FAMILY)
        b, pb = compile_with_proofs(FAMILY.replace('TRIES-1', '3'))
        self.assertEqual(pa[0].query, pb[0].query)
        self.assertEqual(a.ir, b.ir)
        self.assertEqual(a.procs['f'].families, {1: ('i', 0), 2: ('i', 1), 3: ('i', 2)})
