"""Independent range reconstruction for finite-width left shifts."""

from dataclasses import replace
from itertools import combinations_with_replacement, product
from random import Random
import unittest

from check import Value, compile_source, left_shift
from flow import Graph, Ref
from flowcheck import InvalidGraph, shifted_bounds, verify_graph
from model import run
from syntax import AidError


def source(width, expr, guards=()):
    prefix = ''.join(f'guard {condition} else return 0;\n' for condition in guards)
    return f'proc f(x:u{width}, k:u{width})->u{width} uses[] {{\n{prefix}return {expr};}}'


def cases(w):
    # Each entry supplies the expected result independently of the checker.
    maximum = (1 << w) - 1
    half = 1 << (w - 1)
    yield source(w, '(x << 2) + (k & 3)'), None
    yield source(w, '(x << 2) + 4'), 'E16'
    yield source(w, '(x << 2) + 4', ('x < 1000',)), None
    yield source(w, '(x << k) + 3', ('k>=2', f'k<{w}')), None
    yield source(w, '(x << k) + 3', ('k>=1', f'k<{w}')), 'E16'
    yield source(w, '(x << k) + 1', (f'k<={w - 1}',)), 'E16'
    yield source(w, '(x << k) + 1', (f'k<={w}',)), 'E15'
    yield source(w, f'x << {w}'), 'E15'
    yield source(w, '(x << 0) - 5', ('x>=5',)), None
    yield source(w, '(x << 1) - 2', ('x>=1',)), 'E16'
    yield source(w, '(x << 1) - 2', ('x>=1', f'x < {half}')), None
    yield source(w, f'(x << 1) + {maximum - 6}', (f'x >= {half}', f'x <= {half + 3}')), None
    yield source(w, f'(x << 1) + {maximum - 5}', (f'x >= {half}', f'x <= {half + 3}')), 'E16'
    yield source(w, '(x << 1) + 2', (f'x >= {half - 1}', f'x <= {half}')), 'E16'
    yield source(w, f'(x << {w - 1}) + {half - 1}'), None
    yield source(w, f'(x << {w - 1}) + {half}'), 'E16'
    yield source(w, '((x << 2) & 3) + ' + str(maximum)), None
    yield source(w, '((x << k) & 3) + ' + str(maximum), ('k>=2', f'k<{w}')), None
    yield source(w, '((x << 1) & 2) - 2', ('(x & 1)==1',)), None
    yield source(w, '((x << 1) & 2) - 2'), 'E16'
    yield source(w, '((x << 2) & 4) + ' + str(maximum), ('(x & 1)==0',)), None
    yield source(w, '((x << k) & 4) + ' + str(maximum), ('k>=1', 'k<=2', '(x & 1)==0')), 'E16'
    for k in (0, 1, 2, 3, 7, 15, w - 1):
        for size in (1, 2, 4, 8, 16, 32, 64):
            bound = (size - 1) >> k
            for extra in (0, 1):
                high = bound + extra
                text = f"""proc f(a:view<u32,{size}>, x:u{w})->u32 uses[read(a)]{{
                 guard x<={high} else return 0; return a[x << {k}];}}"""
                yield text, 'E24' if extra else None


class ShiftTests(unittest.TestCase):
    def assert_bounds(self, width, lo, hi, c, d):
        mask = (1 << width) - 1
        word = Value(Ref('t1', width), lo, hi)
        count = Value(Ref('t2', width), c, d)
        values = [(x << k) & mask for x in range(lo, hi + 1) for k in range(c, d + 1)]
        exact = min(values), max(values)
        bounds = left_shift(word, count)
        self.assertEqual(bounds[:2], exact)
        self.assertEqual(shifted_bounds(lo, hi, c, d, width), exact)
        self.assertTrue(all(not v & bounds[2] and v & bounds[3] == bounds[3] for v in values))

    def test_all_intervals_for_small_words(self):
        for w in range(1, 6):
            for (lo, hi), (c, d) in product(
                combinations_with_replacement(range(1 << w), 2), combinations_with_replacement(range(w), 2)
            ):
                self.assert_bounds(w, lo, hi, c, d)

    def test_word_boundaries_and_variable_counts(self):
        random = Random(139)
        for width in (32, 64):
            for k in range(width):
                period = 1 << (width - k)
                for center in (0, period, (1 << width) - period, 1 << width, random.randrange(1 << width)):
                    self.assert_bounds(
                        width,
                        max(0, center - 5),
                        min((1 << width) - 1, center + 5),
                        max(0, k - 2),
                        min(width - 1, k + 3),
                    )

    def test_source_controls(self):
        for width in (32, 64):
            for src, expected in cases(width):
                with self.subTest(source=src):
                    if expected:
                        with self.assertRaises(AidError) as failed:
                            compile_source(src)
                        self.assertEqual(failed.exception.code, expected)
                    else:
                        compile_source(src)

    def test_shifted_facts_expire(self):
        for width in (32, 64):
            head = f'proc f(x:u{width}, s:signal<u{width}>)->u{width} uses[acquire(s)]{{'
            for prefix in (
                'let mut n=x<<2; n=acquire(s);',
                'let mut n=x<<2; if acquire(s)>0 {n=x;}',
                'let y=acquire(s); guard (y&3)==0 else return 0; let n=acquire(s);',
            ):
                with self.assertRaises(AidError) as failed:
                    compile_source(head + prefix + 'return n+3;}')
                self.assertEqual(failed.exception.code, 'E16')
            good = head + 'let mut n=x<<2; if acquire(s)>0 {n=x<<3;} return n+3;}'
            module = compile_source(good)
            for x, k in product([0, 1, (1 << width) - 1], [0, 1]):
                expected = ((x << (2 + k)) & ((1 << width) - 1)) + 3
                self.assertEqual(run(module, 'f', [x, k])['result'], expected)

    def test_graph_recomputes_bounds_and_known_bits(self):
        for w in (32, 64):
            for expr in ('(x << 2) + 3', f'((x << 2) & 3) + {(1 << w) - 1}'):
                module = compile_source(source(w, expr))
                (block,) = module.graphs['f'].blocks
                shift, *rest = block.instructions
                self.assertEqual(shift.op, '<<')
                changed = replace(shift, args=(shift.args[0], Ref(1, w)))
                graph = Graph((replace(block, instructions=(changed, *rest)),))
                with self.assertRaisesRegex(InvalidGraph, 'outside'):
                    verify_graph(module.procs['f'], graph, module.target)
