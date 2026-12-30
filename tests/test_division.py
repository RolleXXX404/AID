"""Independent arithmetic, graph and proof checks for unsigned quotient and remainder."""

from dataclasses import replace
from itertools import combinations_with_replacement, product
from pathlib import Path
import unittest

from check import Value, compile_source, quotient_bounds
from flow import Graph, Ref
from flowcheck import InvalidGraph, division_bounds, verify_graph
from model import run
from syntax import AidError, lex

EXAMPLE = Path(__file__).resolve().parents[1] / 'examples/arithmetic/division.aid'


def cases(w):
    start = f'proc f(x:u{w},d:u{w})->u{w} uses [] '
    for op, function in (('/', 'div'), ('%', 'rem')):
        yield start + f'{{ return x{op}d; }}', 'E17'
        yield start + f'{{ return x{op}0; }}', 'E17'
        yield start + f'{{ guard d!=0 else return 1; return x {op} d; }}', 'OK'
        yield start + f'{{ if d>0 {{ return x {op} d; }} return 0; }}', 'OK'
        yield start + f'{{ let n={function}_checked(x,d) else return 1; return x {op} d; }}', 'OK'
        yield start + f'{{ let n={function}_checked(x,0) else return 1; return n; }}', 'OK'
        yield start + f'{{let mut b=d; guard b!=0 else return 1; b=x; return d {op} b;}}', 'E17'
        yield start + f'{{let mut a=x; a {op}= 7; return a;}}', 'OK'
        yield f'const C:u{w}=9{op}0;' + start + '{return C;}', 'E17'
        body = f'{{let n={function}_checked(x,d) else return 1; return n;}}'
        for clause, wanted in (
            (f'd!=0 => result==x{op}d', 'OK'),
            (f'd==0 || result==x{op}d', 'OK'),
            ('d==0 => result==1 && d==0', 'OK'),
            (f'result==x{op}d', 'E72'),
            (f'd==0 => result==x{op}d', 'E72'),
            (f'd==2 && x==5 => result!=x{op}d', 'E72'),
        ):
            yield start + 'ensures [' + clause + '] ' + body, wanted
        for other, code in [('d[0]', 'OK'), ('d[1]', 'E17')]:
            yield (
                (
                    f'proc f(x:u{w},d:loan view<u{w},2>)->u{w} uses[read(d)]{{'
                    f'let n={function}_checked(x,d[0]) else return 1; return x{op}{other};}}'
                ),
                code,
            )
        yield (
            (
                f'proc f(x:u{w},d:edit view<u{w},1>)->u{w} uses[read(d),write(d)]{{'
                f'let n={function}_checked(x,d[0]) else return 1; d[0]=0; return x{op}d[0];}}'
            ),
            'E17',
        )
        for rhs, code in [('a', 'OK'), ('acquire(s)', 'E17')]:
            yield (
                (
                    f'proc f(x:u{w},s:signal<u{w}>)->u{w} uses[acquire(s)]{{let a=acquire(s);'
                    f'let n={function}_checked(x,a) else return 1; return x{op}{rhs};}}'
                ),
                code,
            )
    yield start + '{return (x / 8) * 8;}', 'OK'
    yield start + '{return (x / 8) * 9;}', 'E16'
    for extent in (1, 2, 3, 7, 16, 63, 64):
        for limit in (extent, extent + 1):
            yield (
                (f'proc f(x:u{w},a:view<u32,{extent}>)->u32 uses [read(a)]{{return a[x % {limit}];}}'),
                'OK' if limit == extent else 'E24',
            )


class DivisionTests(unittest.TestCase):
    def test_intervals_cover_every_small_pair(self):
        intervals = list(combinations_with_replacement(range(12), 2))
        for (a, b), (c, d) in product(intervals, intervals):
            if not d:
                continue
            x, y = Value(Ref('x', 32), a, b), Value(Ref('y', 32), c, d)
            values = [divmod(i, j) for i in range(a, b + 1) for j in range(max(1, c), d + 1)]
            for index, op in enumerate(('/', '%')):
                lo, hi = quotient_bounds(op, x, y)
                self.assertEqual((lo, hi), division_bounds(not index, (a, b), (c, d), 32))
                self.assertTrue(all(lo <= pair[index] <= hi for pair in values))

    def test_positive_and_negative_controls(self):
        for width in (32, 64):
            for source, wanted in cases(width):
                with self.subTest(source=source):
                    try:
                        compile_source(source)
                    except AidError as ex:
                        self.assertEqual(ex.code, wanted)
                    else:
                        self.assertEqual(wanted, 'OK')

    def test_contract_undefined_is_not_false(self):
        source = 'proc f(x:u32)->u32 uses[] ensures [result==1%x] {return 1;}'
        with self.assertRaises(AidError) as err:
            compile_source(source.replace('result==', 'x == 0 => result=='))
        self.assertEqual(err.exception.counterexample['cause'], 'undefined')
        with self.assertRaises(AidError) as err:
            compile_source(source.replace('result==', 'x == 1 => result=='))
        self.assertEqual(err.exception.counterexample['cause'], 'false')

    def test_graph_cannot_divide_on_the_wrong_edge(self):
        module = compile_source('proc f(x:u32,d:u32)->u32 uses[] {guard d!=0 else return 0; return x/d;}')
        original = module.graphs['f']
        start, *rest = original.blocks
        cond = start.instructions[-1]
        bad = replace(start, instructions=(*start.instructions[:-1], replace(cond, op='==')))
        with self.assertRaisesRegex(InvalidGraph, 'divisor'):
            verify_graph(module.procs['f'], Graph((bad, *rest)), module.target)

    def test_checked_ir_and_actual_results(self):
        source = EXAMPLE.read_text('ascii')
        mod = compile_source(source)
        for width in (32, 64):
            name = 'split' + str(width)
            end = (1 << width) - 1
            for x, d in product((0, 1, 2, 7, end - 1, end), repeat=2):
                result = run(mod, name, [x, d, [93, 94]])
                self.assertEqual(result['result'], int(not d))
                self.assertEqual(result['objects']['parts'], list(divmod(x, d)) if d else [93, 94])
        self.assertNotIn('with.overflow', mod.ir)
        self.assertEqual(mod.ir.count('icmp eq'), 2)
        for body in mod.ir.split('define ')[1:3]:
            self.assertLess(body.index('br i1'), min(body.index('udiv '), body.index('urem ')))

    def test_associativity_comments_and_no_implicit_checks(self):
        self.assertEqual([x.s for x in lex('x/%//test\n+%*%')], ['x', '/', '%', '+%', '*%', '<eof>'])
        mod = compile_source('const D:u32=99%8*4/3; proc f(x:u32)->u32 uses[]{return x/3%D;}')
        self.assertEqual(run(mod, 'f', [17])['result'], 1)
        self.assertNotIn('br ', mod.ir)
        self.assertNotIn('icmp', mod.ir)

    def test_linearity_and_repeat(self):
        text = """proc f(x:u32,s:slot<u32,1>,d:u32)->u32 uses[publish(s) on 0]{
            let n=div_checked(x,d) else {cancel s->1;}
            stage s[0]=n; publish s->0;
        }"""
        compile_source(text)
        with self.assertRaises(AidError) as err:
            compile_source(text.replace('cancel s->1;', 'return 1;'))
        self.assertEqual(err.exception.code, 'E30')
        loop = """proc g(a:edit view<u32,4>,d:u32)->u32 uses[read(a),write(a)]{
            guard d!=0 else return 1;
            for i in 0..4 { a[i] %= d; }
            return 0;
        }"""
        for mode in ('expand', 'keep', 'auto'):
            m = compile_source(loop, loops=mode)
            self.assertEqual(run(m, 'g', [[8, 9, 10, 11], 3])['objects']['a'], [2, 0, 1, 2])

    def test_existing_functions_with_the_same_spelling(self):
        source = """fn div_checked(x:u32)->u32 = x;
        proc f(rem_checked:u32)->u32 uses[] {
            let q=div_checked(rem_checked);
            return q;
        }"""
        self.assertEqual(run(compile_source(source), 'f', [73])['result'], 73)
