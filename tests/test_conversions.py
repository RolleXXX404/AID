"""Checked and proven integral conversion, including open IEEE boundaries."""

from dataclasses import replace
from math import nextafter, inf
from pathlib import Path
import unittest

from check import compile_source
from flow import Graph
from flowcheck import InvalidGraph, verify_graph
from model import run
from syntax import AidError

EXAMPLE = Path(__file__).resolve().parents[1] / 'examples/arithmetic/conversions.aid'


def cases():
    for source in ('int', 'long', 'u32', 'u64', 'float', 'double'):
        profile = 'fp' if source in ('float', 'double') else ''
        for dest in ('i32', 'i64', 'u32', 'u64'):
            header = f'proc f(x:{source})->{dest} uses[{profile}] '
            body = f'{{let n:{dest}=fit(x) else return 0;return n;}}'
            yield header + body, 'OK'
            same = {'int': 'i32', 'long': 'i64'}.get(source, source)
            fits = same == dest or (same, dest) in (('i32', 'i64'), ('u32', 'u64'), ('u32', 'i64'))
            yield header + f'{{return {dest}(x);}}', 'OK' if fits else 'E16'
            if not profile:
                yield header + f'ensures [fits_{dest}(x) => result == {dest}(x)]' + body, 'OK'
    start = 'proc f(x:double)->int uses[fp] '
    yield start + '{return int(-2.75);}', 'OK'
    yield start + '{return int(2147483648.0);}', 'E16'
    yield start + '{let n = fit(x) else return 0; return n;}', 'E19'
    yield start + '{let n:f32 = fit(x) else return 0; return 0;}', 'E19'
    yield start + '{let n:int = fit(x,x) else return 0; return n;}', 'E02'
    yield start + '{let mut n:int=fit(x) else return 0;return n;}', 'E82'
    yield start + '{let n:int=fit(x==0.0) else return 0;return n;}', 'E19'
    yield start + '{let n:int=fit(x) else return n;return n;}', 'E13'
    yield start + '{let n:int=fit(x) else {let m=1;} return n;}', 'E36'
    yield start + 'ensures [is_nan(x) => result == int(x)] {return 1;}', 'E72'
    yield 'proc f(x:u32)->int uses[]{guard x<=2147483647 else return 0; return int(x);}', 'OK'
    yield 'proc f(x:i64)->u32 uses[]{guard x<=1024 else return 0; return u32(x);}', 'E16'
    yield (
        'proc f(x:i64)->u32 uses[]{guard x>=0 else return 0; guard x<=1024 else return 0; return u32(x);}',
        'OK',
    )
    yield 'proc f(x:f64)->u64 uses[fp]{guard is_finite(x) else return 0;return u64(x);}', 'E16'
    yield 'enum T:u32{A=0;} proc f(x:T)->u32 uses[]{return u32(x);}', 'E19'
    yield 'address P:u64; proc f(x:P)->u64 uses[]{let n:u64=fit(x) else return 0;return n;}', 'E19'
    yield (
        'value class K(val v:u32) in 0..4;proc f(x:u32)->u32 uses[]{let a:K=fit(x) else return 0;return 0;}',
        'E19',
    )
    yield 'fn fit(x:u32)->u32=x;proc f(x:u32)->u32 uses[]{let n=fit(x);return n;}', 'OK'
    yield 'fn int(x:u32)->u32=x;proc f(x:u32)->u32 uses[]{return int(x);}', 'OK'
    yield (
        'proc f(x:i32,q:slot<u32,1>)->u32 uses[publish(q) on 0]{let n:u32=fit(x) else {cancel q->1;} stage q[0]=n; publish q->0;}',
        'OK',
    )
    yield (
        'proc f(x:i32,q:slot<u32,1>)->u32 uses[publish(q) on 0]{let n:u32=fit(x) else return 1; stage q[0]=n; publish q->0;}',
        'E30',
    )


class ConversionTests(unittest.TestCase):
    def test_witness_is_bound_to_both_operand_and_destination(self):
        src = 'proc f(x:double,y:double)->int uses[fp]{let n:int=fit(x) else return 0;return n;}'
        m = compile_source(src)
        first, failed, success = m.graphs['f'].blocks
        (flag,) = first.instructions
        (cast,) = success.instructions
        different = replace(cast.args[0], key='p1')
        for test, source in (
            (replace(flag, op='fits_u32'), cast),
            (flag, replace(cast, args=(different,))),
        ):
            graph = Graph(
                (replace(first, instructions=(test,)), failed, replace(success, instructions=(source,)))
            )
            with self.assertRaises(InvalidGraph):
                verify_graph(m.procs['f'], graph, m.target)
        with self.assertRaises(AidError) as err:
            compile_source(
                'proc f(s:signal<u64>)->u32 uses[acquire(s)]{'
                'let n:u32=fit(acquire(s)) else return 0;return u32(acquire(s));}'
            )
        self.assertEqual(err.exception.code, 'E16')

    def test_partial_cast_in_a_loop_is_lazy(self):
        src = """proc sum(a:loan view<u64,4>)->u32 uses[read(a)]{
            let mut r:u32=0;
            for i in 0..4 {
                let n:u32=fit(a[i]) else return 42;
                r +%= n;
            }
            return r;
        }"""
        for mode in ('expand', 'keep', 'auto'):
            m = compile_source(src, loops=mode)
            self.assertEqual(run(m, 'sum', [[1, 2, 3, 4]])['result'], 10)
            early = run(m, 'sum', [[1, 2, 2**32, 0]])
            self.assertEqual(early['result'], 42)
            self.assertEqual([e[2] for e in early['events'] if e[0] == 'read'], [0, 1, 2])
            self.assertIn('trunc i64', m.ir)

    def test_examples(self):
        for source, code in cases():
            with self.subTest(source=source):
                try:
                    compile_source(source)
                except AidError as ex:
                    self.assertEqual(ex.code, code, str(ex))
                else:
                    self.assertEqual(code, 'OK')

    def test_fp_bounds_and_unchanged_rejection(self):
        m = compile_source(EXAMPLE.read_text())
        for name, lo, hi in (
            ('to_count', 0, 2**32 - 1),
            ('to_level', -(2**31), 2**31 - 1),
            ('truncate64', -(2**63), 2**63 - 1),
            ('unsigned64', 0, 2**64 - 1),
        ):
            first = float(lo - 1)
            last = float(hi + 1)
            for x in (
                first,
                nextafter(first, -inf),
                nextafter(first, inf),
                float(lo),
                float(hi),
                nextafter(last, -inf),
                last,
                nextafter(last, inf),
                -0.75,
                -1.0,
                1.875,
                -1.875,
            ):
                ok = lo <= int(x) <= hi
                result = run(m, name, [x, [17]])
                self.assertEqual(result['result'], int(not ok))
                self.assertEqual(result['objects']['out'], [int(x) if ok else 17])
            for bad in ('inf', '-inf', 'nan', '0xfff0000000000001'):
                result = run(m, name, [bad, [17]])
                self.assertEqual(result['result'], 1)
                self.assertEqual(result['objects']['out'], [17])

    def test_guard_dominates_conversion_and_no_duplicate_observation(self):
        src = 'proc f(x:double)->int uses[fp]{let n:int=fit(x) else return 0;return n;}'
        m = compile_source(src)
        self.assertLess(m.ir.index('br i1'), m.ir.index('fptosi'))
        start, failed, success = m.graphs['f'].blocks
        damaged = replace(start, end=replace(start.end, yes=start.end.no, no=start.end.yes))
        with self.assertRaises(InvalidGraph):
            verify_graph(m.procs['f'], Graph((damaged, failed, success)), m.target)
        src = (
            'proc f(s:signal<u64>)->u32 uses[acquire(s)]{let n:u32=fit(acquire(s)) else return 0;return n;}'
        )
        m = compile_source(src)
        self.assertEqual(m.ir.count('load atomic'), 1)
        self.assertEqual(run(m, 'f', [{'reads': [43]}])['result'], 43)
        self.assertEqual(run(m, 'f', [{'reads': [2**32]}])['result'], 0)

    def test_integer_precision_and_undefined_contract(self):
        m = compile_source('proc f(n:int)->i64 uses[]{return long(n);}')
        self.assertIn('sext i32', m.ir)
        self.assertNotIn('br i1', m.ir)
        self.assertEqual(run(m, 'f', [-19])['result'], -19)
        with self.assertRaises(AidError) as err:
            compile_source('proc f(x:f32)->u32 uses[fp] ensures[is_inf(x)=>result==u32(x)]{return 0;}')
        self.assertEqual(err.exception.counterexample['cause'], 'undefined')
