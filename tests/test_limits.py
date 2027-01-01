"""Bounds on parsing, typed trees and proof terms must agree in both front ends."""

from unittest import TestCase
from unittest.mock import patch

from check import ModuleErrors, compile_source
from syntax import AidError


def depth_cases():
    # Keep these concrete boundaries independent of the compiler constants.
    def procedure(expression):
        return f'proc f(x:u32)->u32 uses[]{{return {expression};}}'

    def contract(expression):
        return f'proc f(x:u32)->u32 uses[] ensures [{expression}] {{return x;}}'

    for n in (124, 125, 126, 127, 128, 129, 130, 160):
        status = 'OK' if n < 128 else 'E90'
        yield procedure('(' * n + 'x' + ')' * n), status
        yield procedure('x | ' * n + 'x'), status
        yield procedure('bits(' * n + 'x' + ',0,32)' * n), status
        yield 'fn g(x:u32)->u32=x;' + procedure('g(' * n + 'x' + ')' * n), status
        yield 'wire W:u32{a:0..32;}' + procedure('W.pack(a=' * n + 'x' + ')' * n), status
        yield (
            'proc f(x:u32)->u32 uses[]{' + 'guard x!=0 else {' * n + 'return 0;' + '}return 0;' * n + '}',
            status,
        )
        yield 'proc f(x:u32)->u32 uses[]{' + 'if x==0 {return 1;}else ' * n + '{return 0;}}', status
        yield 'const A:u32=' + '1 | ' * n + '1;' + procedure('x'), status

        # A comparison consumes another level below the conjunctions.
        status = 'OK' if n < 127 else 'E90'
        yield 'fn g(x:u32)->u32 requires [' + 'x==0 && ' * n + 'x==0] = x;' + procedure('x'), status
        yield contract('result==x && ' * n + 'result==x'), status
        # Both the parentheses and the comparison affect expression parsing.
        yield contract('!' * n + '(result==x)'), 'E90' if n >= 126 else 'E72' if n % 2 else 'OK'
        patterns = ', '.join(map(str, range(n)))
        yield procedure('when (x) {' + patterns + ' -> 1; else -> 2;}'), 'OK' if n < 126 else 'E90'


class LimitsTests(TestCase):
    def test_long_pattern_points_to_the_subject(self):
        labels = ', '.join(map(str, range(126)))
        source = 'proc f(x:u32)->u32 uses[]{return when (x) {' + labels + ' -> 1; else -> 2;};}'
        with self.assertRaises(AidError) as failed:
            compile_source(source)
        err = failed.exception
        self.assertEqual((err.code, err.token.line, err.token.col), ('E90', 1, source.index('(x)') + 2))
        from diagnostics import location
        self.assertEqual(location(err.token)['end_column'], err.token.col + 1)

    def test_depths_and_diagnostics(self):
        for source, expected in depth_cases():
            with self.subTest(source=source[:54], length=len(source)):
                if expected == 'OK':
                    self.assertIn('define i32 @f', compile_source(source).ir)
                else:
                    with self.assertRaises(AidError) as failed:
                        compile_source(source)
                    self.assertEqual(failed.exception.code, expected)
                    if expected == 'E90':
                        self.assertNotIn('Python stack', failed.exception.message)

    def test_reject_long_conjunction_before_solver_and_recover_next_procedure(self):
        conditions = 'x==0 && ' * 2048 + 'x==0'
        first = 'fn g(x:u32)->u32 requires [' + conditions + '] = x;'
        second = 'proc h(x:u32)->u32 uses[]{return x + 1;}'
        with patch('solver_bridge.solve') as solve:
            with self.assertRaises(ModuleErrors) as failed:
                compile_source(first + '\n' + second, keep_going=True)
            solve.assert_not_called()
        self.assertEqual(
            [(e.code, e.token.line) for e in failed.exception.errors], [('E90', 1), ('E16', 2)]
        )

    def test_no_global_nesting_counter(self):
        expression = '(' * 127 + 'x' + ')' * 127
        body = 'let a=EXPR; let b=EXPR; return a | b;'.replace('EXPR', expression)
        source = 'proc f(x:u32)->u32 uses[]{' + body + '}'
        self.assertEqual(compile_source(source).ir, compile_source(source.replace(expression, 'x')).ir)
