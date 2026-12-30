"""The small-angle library needs both its AID contracts and the analytical check."""

from fractions import Fraction
import math
import unittest

from check import compile_source
from model import run
from syntax import AidError
from verification.arithmetic.angle_proof import LIMITS, certify, source
from verification.arithmetic.angles import bits, enclosure, number


def cases():
    for w in (32, 64):
        src = source(w)
        yield src, 'OK'
        yield src + 'proc unchecked(x:Real)->Real uses[fp]{return sin_small(x);}', 'E76'
        yield src.replace('guard x <= 0.125', 'guard x <= 0.25'), 'E76'
        yield src.replace('guard x >= -0.125', 'guard x > -0.125'), 'E72'
        yield src.replace('else return 1;', 'else { out.cosine=0.0; return 1; }', 1), 'E72'


class AngleTests(unittest.TestCase):
    def test_exact_polynomial_and_rounding_enclosure(self):
        for w in (32, 64):
            report = certify(compile_source(source(w)), w)
            for name, (ops, error, tail) in report.items():
                self.assertIn(ops, (14, 16))
                self.assertLess(error + tail, LIMITS[w][name])

    def test_unrelated_value_contracts_cannot_certify_a_changed_function(self):
        for w in (32, 64):
            for old, new in (
                ('362880.0', '362881.0'),
                ('720.0', '7200.0'),
                ('out.sine = sin_small', 'out.sine = cos_small'),
                ('out.cosine = cos_small(x)', 'out.cosine = cos_small(0.0)'),
            ):
                text = source(w).replace(old, new)
                self.assertNotEqual(text, source(w))
                m = compile_source(text)
                with self.assertRaises(ValueError):
                    certify(m, w)

    def test_contract_rejections(self):
        for text, expected in cases():
            try:
                compile_source(text)
            except AidError as ex:
                self.assertEqual(ex.code, expected, str(ex))
            else:
                self.assertEqual(expected, 'OK')

    def test_both_rails_signed_zero_and_subnormals(self):
        for w in (32, 64):
            m = compile_source(source(w))
            for raw in (
                0,
                1,
                bits(0.125, w) - 1,
                bits(0.125, w),
                bits(0.125, w) + 1,
                bits(math.inf, w),
                bits(math.inf, w) + 1,
            ):
                for sign in (0, 1 << (w - 1)):
                    x = number(raw | sign, w)
                    out = {'sine': -11.0, 'cosine': 7.0}
                    result = run(m, 'sincos_small', [f'0x{raw | sign:0{w // 4}x}', out])
                    values = result['objects']['out']
                    if not math.isfinite(x) or abs(x) > 0.125:
                        self.assertEqual((result['result'], result['events'], values), (1, [], out))
                        continue
                    self.assertEqual(result['result'], 0)
                    for key, label in (('sine', 'sin_small'), ('cosine', 'cos_small')):
                        ref, r = enclosure(Fraction.from_float(x), key == 'sine')
                        self.assertLess(abs(Fraction.from_float(values[key]) - ref) + r, LIMITS[w][label])
                    if x == 0.0:
                        self.assertEqual(bits(values['sine'], w), raw | sign)
