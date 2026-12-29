"""Definedness and proof strategy for nonliteral products in contracts."""

from unittest import TestCase
from unittest.mock import patch

from check import compile_source, compile_with_proofs
from model import run
from syntax import AidError
import solver_bridge


def differential_gain(*, split=False, wrong=False, contract=True):
    """Fixed-point sensor difference with saturating output and a tunable offset."""
    a = '((offset & 511) + (((signal_a & 1023) * (gain & 4095)) >> 10))'
    b = '(((signal_b & 1023) * (gain & 4095)) >> 10)'
    cases = (
        'result <= 255',
        f'({a} <= {b} => result == 0)',
        f'({a} > {b} && {a} - {b} < 255 => result == {a} - {b})',
        f'({a} > {b} && {a} - {b} >= 255 => result == 255)',
    )
    requirements = 'ensures [' + (', ' if split else ' && ').join(cases) + ']' if contract else ''
    return f"""
        fn saturate(a:u32,b:u32)->u32
            ensures [result<=255, a<=b => result==0,
                     a>b && a-b<255 => result==a-b,
                     a>b && a-b>=255 => result==255] {{
            guard a>b else return 0;
            let delta = a -% b;
            if delta < 255 {{return delta;}}
            return 255;
        }}
        proc meter(signal_a:u32,signal_b:u32,gain:u32,offset:u32)->u32 uses[] {requirements} {{
            let factor = gain & 4095;
            let first = ((signal_a & 1023) * factor) >> 10;
            let second = ((signal_b & 1023) * factor) >> 10;
            return saturate(first + (offset & {510 if wrong else 511}),second);
        }}"""


def product_cases():
    for split in (False, True):
        for wrong in (False, True):
            yield differential_gain(split=split, wrong=wrong), 'E72' if wrong else 'OK'
    for width in (32, 64):
        for clause, status in (
            ('result == x * y', 'E72'),
            ('result == x *% y', 'OK'),
            ('x == 0 => result == x * y', 'OK'),
            ('x != 0 || result == x * y', 'OK'),
            ('x == 0 && result == x * y => result == 0', 'OK'),
            ('x * y == 0 => result == 0', 'E72'),
            ('result == (x & 255) * (y & 255)', 'E72'),
        ):
            yield (
                f'proc f(x:u{width},y:u{width})->u{width} uses[] ensures [{clause}]{{return x *% y;}}',
                status,
            )
        helper = f'fn small(x:u{width},y:u{width})->u{width} requires [x*y<100]=x*%y;'
        yield helper + f'proc f()->u{width} uses[]{{return small(1,2);}}', 'OK'
        yield helper + f'proc f()->u{width} uses[]{{return small(5,20);}}', 'E76'
        yield helper.replace('x*y<100', 'x*y<0'), 'E75'
        yield helper + f'proc f()->u{width} uses[]{{return small({2**width - 1},2);}}', 'E76'


class ProductTests(TestCase):
    def test_fixed_point_has_the_same_executable_and_a_real_negative_control(self):
        for split in (False, True):
            m, (helper, proof) = compile_with_proofs(differential_gain(split=split))
            self.assertEqual(m.ir, compile_source(differential_gain(contract=False)).ir)
            self.assertNotIn('symbolic product', helper.query)
            self.assertEqual(proof.query.count('; aid: symbolic product\n'), 1)
            self.assertEqual(proof.query.count(solver_bridge.PRODUCT_CHECK), 4 if split else 1)
            self.assertIn('(set-option :timeout 5000)', proof.query)
            self.assertIn('(_ zero_extend 32)', proof.query)
            with self.assertRaises(AidError) as failed:
                compile_source(differential_gain(split=split, wrong=True))
            self.assertEqual(failed.exception.code, 'E72')
            witness = failed.exception.counterexample
            self.assertEqual(witness['cause'], 'false')
            args = [int(witness['inputs'][key]) for key in ('signal_a', 'signal_b', 'gain', 'offset')]
            wrong = compile_source(differential_gain(wrong=True, contract=False))
            self.assertNotEqual(run(m, 'meter', args)['result'], run(wrong, 'meter', args)['result'])

    def test_overflow_is_undefined_at_full_width(self):
        for width in (32, 64):
            text = f'proc f(x:u{width},y:u{width})->u{width} uses[] ensures [result == x * y]{{return x *% y;}}'
            with self.assertRaises(AidError) as failed:
                compile_source(text)
            self.assertEqual(failed.exception.code, 'E72')
            example = failed.exception.counterexample
            self.assertEqual(example['cause'], 'undefined')
            self.assertGreaterEqual(int(example['inputs']['x']) * int(example['inputs']['y']), 2**width)

    def test_no_tactic_change_for_literal_or_wrapping_multiply(self):
        for term in ('x * 3', '3 * x', 'x * C', 'C * x', 'x *% x'):
            source = f'const C:u32=3;proc f(x:u32)->u32 uses[] ensures [x==0 => {term}==0]{{return x;}}'
            _, (proof,) = compile_with_proofs(source)
            self.assertNotIn('symbolic product', proof.query)
            self.assertEqual(proof.query.count('(check-sat)'), 1)

    def test_entry_sat_and_infeasible_are_distinct(self):
        helper = 'fn small(x:u32,y:u32)->u32 requires [x*y<100]=x*%y;'
        _, (proof,) = compile_with_proofs(helper)
        self.assertEqual(proof.query.count(solver_bridge.PRODUCT_CHECK), 2)
        self.assertTrue(proof.summary()['entry_sat'])
        with self.assertRaises(AidError) as failed:
            compile_source(helper.replace('x*y<100', 'x*y<0'))
        self.assertEqual(failed.exception.code, 'E75')
        with self.assertRaises(AidError) as failed:
            compile_source(helper + 'proc g()->u32 uses[]{return small(0xffffffff,2);}')
        self.assertEqual(failed.exception.code, 'E76')
        self.assertEqual(failed.exception.counterexample['cause'], 'undefined')

    def test_unknown_still_blocks_emission_without_a_second_attempt(self):
        source = 'proc f(x:u32,y:u32)->u32 uses[] ensures [x==0 => x*y==0]{return x;}'
        with patch('solver_bridge.solve', side_effect=solver_bridge.SolverError('unknown')) as solve:
            with self.assertRaises(AidError) as failed:
                compile_source(source)
        self.assertEqual(failed.exception.code, 'E74')
        self.assertEqual(solve.call_count, 1)
        self.assertEqual(solver_bridge.check_command(solve.call_args.args[0]), solver_bridge.PRODUCT_CHECK)
