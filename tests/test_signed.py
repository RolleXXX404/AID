"""Signed semantics on every path, including malformed proofs and changed CFG edges."""

from dataclasses import replace
from itertools import combinations_with_replacement, product
from pathlib import Path
import unittest

from abi import interface, describe
from abi_peer import compare
from check import compile_source, compile_with_proofs
from flow import Graph
from flowcheck import InvalidGraph, signed_division, verify_graph
from model import run
from mutation_model import arguments, confirm_violation
from proof_reports import independent, outcomes
import signedmath as sm
from syntax import AidError, signed_type

EXAMPLE = Path(__file__).resolve().parents[1] / 'examples/arithmetic/signed.aid'


def cases(w):
    typ = f'i{w}'
    alias = 'int' if w == 32 else 'long'
    start = f'proc f(x:{typ},y:{alias})->{typ} uses[] '
    low, high = sm.bounds(w)
    for code, bodies in [
        (
            'OK',
            [
                'return x;',
                f'return {low};',
                f'return {high};',
                'return x +% y;',
                'return x -% y;',
                'return x *% y;',
                'return x >> 2;',
                'return x << 1;',
                'return x & 7;',
                'return x | -7;',
                'return x ^ -1;',
                'return x / -2;',
                'return x % 3;',
                'return -7 % 3;',
                f'guard x != {low} else return 0; return -x;',
                f'guard {high} > x else return 0; return x + 1;',
                f'guard x > {low} else return 0; return x - 1;',
                'guard x >= -400 else return 0; guard x <= 400 else return 1; return x * -3;',
                'guard y < -1 else return 0; return x/y;',
                'guard y != 0 else return 0; guard y != -1 else return 0; return x/y;',
                f'guard x != {low} else return 0; guard 0 != y else return 0; return x%y;',
                'let q=div_checked(x,y) else return -5; return x%y;',
                'let r=rem_checked(x,y) else return -5; return x/y;',
                'let q=div_checked(x,y) else return 1; let z=sub_checked(q,x) else return -1; return z;',
                'let mut n=x; n /= 3; n %= -4; n += 4; return n;',
                'let mut n=x; if y<0 {n= -33;} else {n= -9;} return -n;',
                'guard y>=0 else return 1; guard y<32 else return -1; return x>>y;',
                'if x<0 {guard y!=0 else return 0;} else {guard y!=0 else return 0;} guard y!=-1 else return 0; return x/y;',
                'if x<0 {let a=div_checked(x,y) else return 0;} else {let b=rem_checked(x,y) else return 0;} return x%y;',
                'let n = -17; return x;',
                'let n = -17 + 3; return x;',
                'return when(x){in -8..-2 -> -1; -2 -> 0; -1 -> 1; 1 -> 2; else -> x;};',
                'return when(x){-1 -> 4; 1 -> 6; else -> 2;};',
            ],
        ),
        ('E10', [f'return {high + 1};', f'return {low - 1};', f'return x +% {high + 1};']),
        ('E15', ['return x<<-1;', f'return x>>{w};', 'guard y<8 else return 0; return x>>y;']),
        (
            'E16',
            [
                'return x+y;',
                'return x-y;',
                'return x*y;',
                'return -x;',
                'return x / -1;',
                'return x % -1;',
                'return x + 1;',
                'return x - 1;',
                f'return -({low});',
                f'guard x >= {low} else return 1; return x/-1;',
                'guard y!=0 else return 0; return x % y;',
                'let r=rem_checked(x,y) else return 1; return y / y;',
                'let v=div_checked(x,y) else return 0; return (x +% 1)%y;',
                'let mut n=x; let q=div_checked(n,y) else return 0; n= -1; n=x; return n%y;',
            ],
        ),
        (
            'E17',
            [
                'return x/y;',
                'return x%0;',
                'return x/0;',
                'let a=div_checked(x,y) else return 1; return y/x;',
                'if x>0 {let q=div_checked(x,y) else return 0;} return x%y;',
                'let mut n=y; guard n>0 else return 1; n=x; return x / n;',
                'if x>0 {guard y>0 else return 1;} return x/y;',
            ],
        ),
        (
            'E55',
            [
                'return code(x);',
                'return bits(x,0,1);',
                f'let a:u{w}=x; return x;',
                f'let a:u{w}=1; return x+a;',
                'if x==y {return 1;} return bits(x,0,1);',
            ],
        ),
    ]:
        for body in bodies:
            yield start + '{' + body + '}', code
    for operation in ('add', 'sub', 'mul', 'div', 'rem'):
        yield start + f'{{ let n:{alias}={operation}_checked(x,y) else return -1; return n; }}', 'OK'
    for expr, code in [
        (f'{low}/-1', 'E16'),
        (f'{low}%-1', 'E16'),
        ('-1 / 0', 'E17'),
        ('-7 / 3', 'OK'),
        ('-7%3', 'OK'),
        ('7% -3', 'OK'),
        ('7>>-2', 'E15'),
        ('3<<1', 'OK'),
        (f'{high}+1', 'E16'),
        (f'{high}+%1', 'OK'),
        (f'{low}-%1', 'OK'),
    ]:
        yield f'const K:{typ}={expr}; ' + start + '{return K;}', code
    yield f'proc f(x:u{w})->u{w} uses[] {{return -1;}}', 'E10'
    yield f'proc f(x:u{w})->i{w} uses[] {{return x;}}', 'E55'
    yield f'proc f(x:i{w}, a:view<u32,8>)->u32 uses[read(a)]{{return a[x];}}', 'E55'
    yield (
        f'proc f(x:i{w}, a:edit view<i{w},1>)->i{w} uses[read(a),write(a)]'
        + '{guard a[0]!=0 else return 0; guard a[0]!=-1 else return 0; return x/a[0];}',
        'OK',
    )
    yield (
        f'proc f(x:i{w}, a:edit view<i{w},1>)->i{w} uses[read(a),write(a)]'
        + '{guard a[0]>0 else return 0; a[0]=x; return x/a[0];}',
        'E17',
    )
    for text, code in [
        ('result<0', 'E72'),
        ('result==x', 'OK'),
        ('result>=-5 || x< -5', 'OK'),
        ('result==x+1', 'E72'),
        ('result==x % -1', 'E72'),
        ('result== -x', 'E72'),
        (f'x!={low} => -result == -x', 'OK'),
        ('result==code(x)', 'E71'),
        (f'result > {high + 1}', 'E71'),
        ('x== -1 => result != -1', 'E72'),
    ]:
        yield start + 'ensures [' + text + '] {return x;}', code


class SignedTests(unittest.TestCase):
    def test_examples(self):
        for width in (32, 64):
            for source, code in cases(width):
                with self.subTest(source=source):
                    try:
                        compile_source(source)
                    except AidError as ex:
                        self.assertEqual(ex.code, code, str(ex))
                    else:
                        self.assertEqual(code, 'OK')

    def test_division_interval_hulls(self):
        ty = signed_type(3)
        ends = list(combinations_with_replacement(range(-4, 4), 2))
        for x, y, holes, op in product(ends, ends, range(4), ('/', '%')):
            a, b = sm.division_range(op, x, y, 3, holes)
            self.assertEqual((a, b), signed_division(op == '/', x, y, ty, holes, True))
            for n in range(x[0], x[1] + 1):
                for d in range(y[0], y[1] + 1):
                    if holes & sm.excluded(d) or d == 0 or (n, d) == (-4, -1):
                        continue
                    q = int(n / d)
                    v = q if op == '/' else n - q * d
                    self.assertLessEqual(a, v)
                    self.assertGreaterEqual(b, v)

    def test_checked_minimum_and_sign(self):
        mod = compile_source(EXAMPLE.read_text())
        for width in (32, 64):
            low, high = sm.bounds(width)
            for x, y in product((low, low + 1, -19, -5, -1, 0, 1, 5, 19, high), repeat=2):
                valid = y and (x, y) != (low, -1)
                q = (abs(x) // abs(y)) * (-1 if x * y < 0 else 1) if valid else 0
                r = x - q * y if valid else 0
                self.assertEqual(run(mod, f'quotient{width}', [x, y])['result'], q)
                self.assertEqual(run(mod, f'residue{width}', [x, y])['result'], r)
                if width == 32:
                    got = run(mod, 'divide_pair', [x, y, [91, 92]])
                    self.assertEqual(got['objects']['out'], [q, r] if valid else [91, 92])
                else:
                    for fn, k in (('product64', x * y), ('sum64', x + y)):
                        self.assertEqual(run(mod, fn, [x, y])['result'], k if low <= k <= high else 0)
        self.assertIn('sdiv i32', mod.ir)
        self.assertIn('srem i64', mod.ir)
        self.assertIn('ashr i32', mod.ir)
        for value in (True, 1 << 63, -(1 << 63) - 1):
            with self.assertRaises(ValueError):
                run(mod, 'positive', [value])

    def test_checked_pair_witness_cannot_change_numerator(self):
        source = 'proc f(x:int,d:int)->int uses[]{let q=div_checked(x,d) else return 2; return x%d;}'
        module = compile_source(source)
        first, fail, ok = module.graphs['f'].blocks
        self.assertEqual(module.ir.count('br i1'), 1)
        damaged = replace(ok.instructions[0], args=(first.end.right, first.end.right))
        with self.assertRaisesRegex(InvalidGraph, 'signed minimum'):
            verify_graph(
                module.procs['f'], Graph((first, fail, replace(ok, instructions=(damaged,)))), module.target
            )

    def test_signed_call_and_status(self):
        source = """fn twice(x:int)->int requires [x>=-20 && x<=20] ensures [result>=-40 && result<=40] = x*2;
            proc f(x:int)->int uses[] {
            guard x>=-20 else return -1; guard x<=20 else return -1;return twice(x)+1;}"""
        module = compile_source(source)
        self.assertEqual(run(module, 'f', [-19])['result'], -37)
        with self.assertRaises(AidError) as caught:
            compile_source(source.replace('x>=-20 else', 'x>=-21 else'))
        self.assertEqual(caught.exception.code, 'E76')
        self.assertEqual(caught.exception.counterexample['arguments']['x'], '-21')
        status = """proc post(x:int,q:slot<u32,1>)->int uses[publish(q) on 0]{
        guard x>=0 else {cancel q->-1;} stage q[0]=3; publish q->0;}"""
        self.assertIn('ret i32 -1', compile_source(status).ir)
        for value in ('-1', 'NEG'):
            program = 'const NEG:i32=-1;' + status.replace('on 0', 'on ' + value).replace(
                'cancel q->-1;', 'cancel q->0;'
            ).replace('publish q->0;', 'publish q->-1;')
            self.assertIn('store atomic i32', compile_source(program).ir)

    def test_signed_replay_and_relations(self):
        src = 'proc f(x:i32)->i32 uses [] {if x<0 {return -1;} return 1;}'
        module = compile_source(src)
        wrong = src.replace('uses []', 'uses [] ensures [result==1]')
        with self.assertRaises(AidError) as caught:
            compile_source(wrong)
        err = caught.exception
        args = arguments(module.procs['f'], err.counterexample['inputs'], {})
        self.assertLess(args[0], 0)
        self.assertEqual(err.counterexample['result'], '-1')
        confirm_violation(wrong, module, 'f', err, args)
        self.assertEqual(outcomes(src)['status'], 'complete')
        self.assertEqual(independent(src, secret=['x'])['status'], 'different')
        self.assertEqual(independent(src, secret=['x'], assume=['x < -2'])['status'], 'independent')

    def test_views_constants_and_abi(self):
        text = """const MIN:i64=-9223372036854775808;
        proc f(v:edit view<long,2>)->i64 uses[read(v),write(v)]
        ensures [result == old(v[0]), v[1]==result] {v[1]=v[0];return v[1];}"""
        a = compile_source(text)
        self.assertEqual(run(a, 'f', [[-2, 7]])['objects']['v'], [-2, -2])
        self.assertIn('INT64_MIN', interface(a, 'c'))
        self.assertIn('int64_t *p0', interface(a, 'c'))
        self.assertIn('*mut i64', interface(a, 'rust'))
        self.assertEqual(describe(a)['procedures'][0]['result']['type'], 'i64')
        compare(compile_source(text, 'wasm32'), interface(a))

    def test_undefined_signed_contract(self):
        for op in ('/', '%'):
            source = (
                f'proc f(x:int)->int uses[] ensures [x == -2147483648 => result==x{op}-1] {{return 0;}}'
            )
            with self.assertRaises(AidError) as caught:
                compile_with_proofs(source)
            self.assertEqual(caught.exception.counterexample['cause'], 'undefined')
            self.assertEqual(caught.exception.counterexample['inputs']['x'], '-2147483648')
