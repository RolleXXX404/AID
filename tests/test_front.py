"""Coordinate sign and numerical branch regressions from Front."""

import json
from itertools import product
from pathlib import Path
import unittest

from check import compile_source
from diagnostics import diagnostic
from model import run
from syntax import AidError

EXAMPLE = Path(__file__).resolve().parents[1] / 'examples/arithmetic/coordinate.aid'
METHOD = """proc choose(mode:u32,x:f32,a:f32,b:f32)->u32 uses[fp]
    ensures [
        (mode==2 || x<=a || x>=b) => result==2,
        !(mode==2 || x<=a || x>=b) => result==mode
    ] {
    return when {
        mode==2 -> 2;
        x<=a -> 2;
        x>=b -> 2;
        else -> mode;
    };
}"""


def cases():
    yield METHOD, 'OK'
    yield METHOD.replace('x<=a -> 2;', 'x<a -> 2;'), 'E72'
    program = EXAMPLE.read_text('ascii')
    yield program, 'OK'
    yield program.replace('guard x >= 0.0 else return 1;', ''), 'E72'
    yield program.replace('guard i < 4', 'guard i <= 4'), 'E24'
    for op in ('&&', '||'):
        src = f'proc f(a:u32,b:u32)->u32 uses[]{{if a==0 {op} b==0 {{return 1;}}return 0;}}'
        yield src, 'OK'
        yield src.replace(' b==0 ', ' '), 'E02'
        yield src.replace(' b==0 ', ' b '), 'E12'


class FrontTests(unittest.TestCase):
    def test_decisions_and_specific_hints(self):
        for text, expected in cases():
            try:
                compile_source(text)
            except AidError as ex:
                self.assertEqual(ex.code, expected, str(ex))
                if expected == 'E02':
                    data = json.loads(diagnostic('branch.aid', text, ex, 'json'))
                    self.assertIn('boolean expression', data['help'])
                    self.assertEqual(text[data['column'] - 1 : data['end_column'] - 1], ex.token.s)
            else:
                self.assertEqual(expected, 'OK')

    def test_signed_coordinate_is_checked_before_truncation(self):
        module = compile_source(EXAMPLE.read_text('ascii'))
        for x, rc, v in (
            (-0.25, 1, 77),
            (-1.0, 1, 77),
            (-0.0, 0, 10),
            (0.5, 0, 10),
            (3.75, 0, 40),
            (4.0, 2, 77),
            ('inf', 1, 77),
            ('nan', 1, 77),
        ):
            res = run(module, 'read_at', [x, [10, 20, 30, 40], [77]])
            self.assertEqual((res['result'], res['objects']['out']), (rc, [v]))
            if rc:
                self.assertEqual(res['events'], [])

    def test_when_preserves_nan_comparisons_and_ties(self):
        m = compile_source(METHOD)
        logical = compile_source(
            METHOD.replace(
                'mode==2 -> 2;\n        x<=a -> 2;\n        x>=b -> 2;',
                'mode==2 || x<=a || x>=b -> 2;',
            )
        )
        values = (-2.0, -0.0, 2.0, float('nan'))
        for mode, (x, a, b) in product((0, 1, 2), product(values, repeat=3)):
            inputs = ['nan' if v != v else v for v in (x, a, b)]
            actual = run(m, 'choose', [mode, *inputs])['result']
            self.assertEqual(actual, 2 if mode == 2 or x <= a or x >= b else mode)
            self.assertEqual(run(logical, 'choose', [mode, *inputs])['result'], actual)
