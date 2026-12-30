"""Checked frequency permutation, both record fields and every page boundary."""

from pathlib import Path
import struct
import unittest

from check import compile_source
from model import run
from syntax import AidError

SOURCE = (Path(__file__).resolve().parents[1] / 'examples/arithmetic/filter512.aid').read_text('ascii')


class SpectrumTests(unittest.TestCase):
    def test_scatter_reference_matches_page_gather(self):
        # The filter gathers in output order. Construct the expected vector
        # by scattering in input order, using only exact binary fractions.
        data = [dict(re=k + 1, im=-512 + k) for k in range(512)]
        roots = [dict(sine='nan', cosine=(128 - k) / 128) for k in range(257)]
        expected = [None] * 512
        for k, item in enumerate(data):
            radius = min(k, 512 - k)
            slot = int(f'{k:09b}'[::-1], 2)
            self.assertIsNone(expected[slot])
            scale = (radius / 262144) * (1 - 0.25 * (radius / 128)) * 2.0 * 0.5
            expected[slot] = {field: value * scale for field, value in item.items()}
        for p, code in [('f32', 'f'), ('f64', 'd')]:
            m = compile_source(SOURCE.replace('f32', p), 'wasm32')
            dst = [dict(re='nan', im='nan') for _ in range(512)]
            trace = run(m, 'filter_spectrum', [data, roots, 0.5, 2, 0.5, dst])
            self.assertEqual(trace['result'], 0)
            for i, (before, after) in enumerate(zip(expected, trace['objects']['dst'], strict=True)):
                for name in ('re', 'im'):
                    self.assertEqual(
                        struct.pack(code, before[name]), struct.pack(code, after[name]), (p, i, name)
                    )
            self.assertEqual(set(trace['objects']), {'dst'})
            self.assertEqual(
                [ev[:4] for ev in trace['events'] if ev[0] == 'store'],
                [['store', 'dst', i, f] for i in range(512) for f in ('re', 'im')],
            )

    def test_incorrect_permutation_and_missing_effect(self):
        for old, new, code in [
            ('(bits(pos,1,1) << 7)', '(bits(pos,2,1) << 7)', 'E72'),
            ('read(roots), write(dst)', 'write(dst)', 'E21'),
        ]:
            changed = SOURCE.replace(old, new)
            self.assertNotEqual(changed, SOURCE)
            with self.assertRaises(AidError) as failure:
                compile_source(changed)
            self.assertEqual(failure.exception.code, code)
