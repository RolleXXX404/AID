"""Exact wide scale, explicit failures and a graph bound to the recurrence."""

import unittest

from check import compile_source
from model import run
from syntax import AidError
from verification.ratio.checks import LIB, LIMIT, SENTINEL, expected, program
from verification.ratio.shape import verify


class RatioTests(unittest.TestCase):
    def test_domain_and_exact_wide_products(self):
        module = compile_source(program(), loops='keep')
        verify(module)
        for a, b, d in [
            (0, 0, 0),
            (1, 0, 1),
            (LIMIT, LIMIT, LIMIT),
            (LIMIT, LIMIT, LIMIT - 1),
            (1 << 63, 2, 1),
            (1 << 63, 2, 2),
            (LIMIT, 10**9, 10**9),
            (1 << 63, 1 << 63, (1 << 62) + 1),
            (LIMIT, 1, 1 << 63),
            (5, 5, 3),
            (10**18, 10**9, 24_000_000),
        ]:
            row = run(module, 'ratio::muldiv', [[SENTINEL], a, b, d])
            self.assertEqual((row['result'], row['objects']['out'][0]), expected(a, b, d))
            self.assertEqual(row['events'], [] if row['result'] else [['store', 'out', 0]])
            self.assertNotIn('i128', module.ir)

    def test_changed_arithmetic_requires_a_new_certificate(self):
        for old, new in [
            ('((al * bl) >> 32)', '((al * bl) >> 33)'),
            ('let mut take = rem >> 63', 'let mut take = rem >> 62 & 1'),
            ('partial >= divisor', 'partial > divisor'),
            ('0..64', '0..63'),
            ('digits << 1', 'digits << 2'),
            ('1_000_000_000', '999_999_999'),
        ]:
            with self.subTest(change=new):
                text = program().replace(old, new)
                self.assertNotEqual(text, program())
                module = compile_source(text)
                with self.assertRaises(ValueError):
                    verify(module)

    def test_preconditions_are_checked_even_without_the_extra_certificate(self):
        src = LIB.read_text()
        verify(compile_source(src), ticks=False)
        with self.assertRaisesRegex(AidError, 'E76'):
            compile_source(src.replace('guard upper < divisor', 'guard upper <= divisor'))
        with self.assertRaisesRegex(AidError, 'E72'):
            compile_source(src.replace('guard divisor != 0', 'out[0] = 9; guard divisor != 0'))
