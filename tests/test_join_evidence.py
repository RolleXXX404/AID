"""Preserve only common evidence when control paths choose a scalar word."""

from dataclasses import replace
from itertools import product
import unittest

from check import compile_source
from flow import Compute, Ref, ScalarPhi
from flowcheck import InvalidGraph, verify_graph
from model import run
from syntax import AidError

CHOICE = """proc f(n:i32, b:u32)->i32 uses[] {
    let d:i32 = when { b==0 -> -2; else -> 2; };
    return n/d;
}"""
GUARDS = """proc f(n:i32, d:i32, b:u32)->i32 uses[] {
    if b==0 {guard d>0 else return 7;}
    else {guard d< -1 else return 7;}
    return n/d;
}"""
CELL = """record R { d:i32; side:i32; }
proc f(n:i32, s:edit R, b:u32)->i32 uses[read(s), write(s)] {
    if b==0 {guard s.d>0 else return 7;}
    else {guard s.d< -1 else return 7;}
    s.side=0;
    return n/s.d;
}"""
MASK = """proc f(x:u32, y:u32, b:u32)->u32 uses[] {
    guard x&1==1 else return 0;
    guard y&1==1 else return 0;
    let d=when {b==0->x;else->y;};
    return x/(d&1);
}"""
RETRY = """proc f(n:i32, x:i32, b:u32)->i32 uses[] {
    guard x !in -1..1 else return 7;
    let mut d:i32=2;
    do limit 4 {
        if b==0 { d=x; } else { d= -3; }
    } when b==2 exhausted return 7;
    return n%d;
}"""


def cases():
    for width in (32, 64):
        for op, a, b in product(('/', '%'), (-2, -1, 0, 1, 2), (-2, -1, 0, 1, 2)):
            text = CHOICE.replace('i32', f'i{width}').replace('n/d', f'n{op}d')
            text = text.replace('-> -2;', f'-> {a};').replace('-> 2;', f'-> {b};')
            code = 'E17' if 0 in (a, b) else 'E16' if -1 in (a, b) else 'OK'
            yield text, code
        for src, code in (
            (GUARDS, 'OK'),
            (GUARDS.replace('d>0', 'd>=0'), 'E17'),
            (GUARDS.replace('d< -1', 'd<= -1'), 'E16'),
            (GUARDS.replace('d>0', 'd !in -1..1'), 'OK'),
            (GUARDS.replace('d>0', 'd!=0'), 'E16'),
            (CELL, 'OK'),
            (CELL.replace('s.side=0', 's.d=0'), 'E17'),
            (CELL.replace('s.d< -1', 's.d<= -1'), 'E16'),
            (RETRY, 'OK'),
            (RETRY.replace('d= -3', 'd= -1'), 'E16'),
            (RETRY.replace('d= -3', 'd=0'), 'E17'),
            (RETRY.replace('return n%d;', 'd=n;return n%d;'), 'E17'),
            (CHOICE.replace('b==0 -> -2', 'n !in -1..1 -> n'), 'OK'),
            (CHOICE.replace('b==0 -> -2', 'n!=0 -> n'), 'E16'),
            (CHOICE.replace('-> -2;', '-> when {b==1->0;else-> -2;};'), 'OK'),
            (CHOICE.replace('-> -2;', '-> when {b==0->0;else-> -2;};'), 'E17'),
            (CHOICE.replace('-> -2;', '-> when {b==1->n/0;else-> -2;};'), 'E17'),
            (CHOICE.replace('uses[]', 'uses[] ensures [b==0=>result==n/ -2,b!=0=>result==n/2]'), 'OK'),
            (CHOICE.replace('uses[]', 'uses[] ensures [result==n/2]'), 'E72'),
        ):
            yield src.replace('i32', f'i{width}'), code
        for n, code in ((0, 'E17'), (-1, 'E16')):
            for condition in (f'd!={n}', f'd !in {n}..={n}', 'd !in -1..1'):
                yield (
                    f'proc f(n:i{width})->i{width} uses[]{{let d:i{width}={n};'
                    f'guard {condition} else return 0;return n/d;}}',
                    code,
                )
        yield MASK.replace('u32', f'u{width}'), 'OK'
        yield MASK.replace('u32', f'u{width}').replace('y&1==1', 'y&1==0'), 'E17'
        yield MASK.replace('u32', f'u{width}').replace('y&1==1', 'y&2==2'), 'E17'


class JoinEvidence(unittest.TestCase):
    def test_decisions(self):
        for source, code in cases():
            with self.subTest(source=source):
                if code == 'OK':
                    compile_source(source)
                else:
                    with self.assertRaises(AidError) as err:
                        compile_source(source)
                    self.assertEqual(err.exception.code, code)

    def test_quotient_and_remainder_keep_sign_and_no_dynamic_check(self):
        for w, op in product((32, 64), ('/', '%')):
            src = CHOICE.replace('i32', f'i{w}').replace('n/d', f'n{op}d')
            m = compile_source(src)
            self.assertEqual(m.ir.count('br i1'), 1)
            self.assertIn('sdiv ' if op == '/' else 'srem ', m.ir)
            edge = 1 << (w - 1)
            for n, b in product((-edge, -edge + 1, -3, -1, 0, 1, 3, edge - 1), (0, 1)):
                d = 2 if b else -2
                q = abs(n) // 2 * (-1 if (n < 0) != (d < 0) else 1)
                self.assertEqual(run(m, 'f', [n, b])['result'], q if op == '/' else n - q * d)

    def test_cfg_verifies_each_operand_and_mask_edge(self):
        for source, cause in ((CHOICE, 'nonzero'), (CHOICE, 'minimum'), (MASK, 'nonzero')):
            module = compile_source(source)
            graph = module.graphs['f']
            changed = 0

            def change(op):
                nonlocal changed
                if source == CHOICE and isinstance(op, ScalarPhi):
                    changed += 1
                    (label, ref), other = op.incoming
                    ref = replace(ref, key=-1 if cause == 'minimum' else 0)
                    return replace(op, incoming=((label, ref), other))
                if source == MASK and isinstance(op, Compute) and op.op == '==' and not changed:
                    changed += 1
                    return replace(op, args=(op.args[0], Ref(0, 32)))
                return op

            blocks = tuple(
                replace(b, instructions=tuple(change(i) for i in b.instructions)) for b in graph.blocks
            )
            self.assertEqual(changed, 1)
            with self.assertRaisesRegex(InvalidGraph, cause):
                verify_graph(module.procs['f'], replace(graph, blocks=blocks), module.target)
