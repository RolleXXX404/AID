"""Pitched-address validation. Exercise malformed IR only in the checker."""

import json
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from aidwindow.lowering import Window, crosscheck
from solver_bridge import Unknown
from verification.proof import z3_api
from verification.lumen import stats
from .agreement import Rejected
from .compiler import compile_matrix
from .physical import source
from .pitched import Pitched
from .positions import Positions, coordinates, geometry
from .variable import build, swapped


class PitchTests(TestCase):
    def test_published_objects_controls_and_all_measured_pairs(self):
        root = Path(__file__).resolve().parents[2] / 'logs'

        def read(name):
            return json.loads((root / f'2026-12-30-matrix-pitch{name}.json').read_text('ascii'))

        data = read('')
        self.assertEqual(len(data['builds']), 20)
        shapes = {}
        count = negative = 0
        for setting in data['builds']:
            for record in setting['tests']:
                evidence = record['proofs']
                proofs = [evidence['coordinates'], evidence['geometry']]
                for stage in ('initial', 'optimized'):
                    self.assertEqual(evidence[stage]['projected_words'], 64)
                    proofs.extend([evidence[stage]['addresses'], evidence[stage]['laws']])
                self.assertEqual([p['claims'] for p in proofs], [1, 5, 9, 65, 9, 65])
                self.assertTrue(all(p['timeout_ms'] == 5000 and p['status'] == 'unsat' for p in proofs))
                count += sum(p['claims'] for p in proofs)
                self.assertEqual(record['controls'], len(record['rejected']))
                negative += record['controls']
                for item in record['rejected'].values():
                    if item['code'] == 'M12':
                        self.assertNotEqual(item['expected'], item['actual'])
                if setting['target'] == data['host'] and setting['opt'] == 3:
                    shapes[setting['profile'], record['bits']] = record['object_sha256']
        self.assertEqual((count, negative), (6160, 60))
        a, b = read('-ab'), read('-ba')
        self.assertEqual((a['reverse'], b['reverse']), (False, True))
        self.assertEqual((a['rounds'], b['rounds']), (20, 20))
        for first, last in zip(a['builds'], reversed(b['builds']), strict=True):
            self.assertEqual(first['reference_sha256'], last['reference_sha256'])
            for reverse, record in enumerate((first, last)):
                self.assertEqual(record['object_sha256'], shapes[record['profile'], record['word_bits']])
                self.assertEqual([item['pitch'] for item in record['results']], [8, 13, 31, 64])
                for item in record['results']:
                    pairs = item['pairs']
                    self.assertEqual([p['first'] for p in pairs], [(i + reverse) % 2 for i in range(20)])
                    flat = [p['flat_ns'] / p['calls'] for p in pairs]
                    pitched = [p['pitched_ns'] / p['calls'] for p in pairs]
                    ratios = [x / y for x, y in zip(flat, pitched, strict=True)]
                    self.assertEqual(item['flat'], stats(flat))
                    self.assertEqual(item['pitched'], stats(pitched))
                    self.assertEqual(item['median_ratio'], median(ratios))
                    self.assertEqual(item['wins'], sum(r > 1 for r in ratios))

    def test_surface_coordinates_are_related_to_the_top_left_pointer(self):
        lib = z3_api()
        for pointer in (32, 64):
            proof = coordinates(Window(8, 8, 32), pointer, lib)
            self.assertIn(f'(_ BitVec {2 * pointer})', proof.script)
            self.assertEqual(len(proof.clauses), 1)
            self.assertIn('(bvmul (bvadd y row) p)', proof.script)
            with (
                patch('verification.vector.equivalence.run', side_effect=ValueError('unknown')),
                self.assertRaises(Rejected) as error,
            ):
                coordinates(Window(8, 8, 32), pointer, lib)
            self.assertEqual(error.exception.code, 'M13')

    @classmethod
    def setUpClass(cls):
        cls.item = compile_matrix(source(32), target='wasm32', opt=2, strict=True)
        a = cls.item.selected
        _, _, cls.raw = crosscheck(a.source, a.module, ['from_surface32.src=8x8'], a.profile)

    def verify(self, ir):
        return Pitched(self.item.spec, 'wasm32').verify(ir)

    def test_exact_input_and_profile(self):
        values, addresses = self.verify(self.raw)
        self.assertEqual(len(values.clauses), 65)
        self.assertEqual(len(addresses.clauses), 9)
        self.assertIn('(declare-const pitch (_ BitVec 32))', addresses.script)
        self.assertIn('(_ zero_extend 32)', addresses.script)
        self.assertEqual(addresses.script.count('(check-sat'), 10)

    def test_axes_are_checked_after_lowering(self):
        with self.assertRaises(Rejected) as failed:
            self.verify(swapped(self.raw, 32))
        self.assertEqual(failed.exception.code, 'M12')
        self.assertTrue(failed.exception.detail['witness'])

    def test_unsafe_uses_are_rejected_before_solver_success(self):
        for old, new in (
            ('i32 %pitch0)', 'i64 %pitch0)'),
            ('ptr %p0,', 'ptr readnone %p0,'),
            ('trunc i64 0', 'trunc i64 4294967296'),
            ('and i32 %win1.index, 7', 'and i32 %win1.index, 15'),
            ('lshr i32 %win1.index, 3', 'lshr i32 %win1.index, 32'),
            ('mul i32 %win1.row, %pitch0', 'mul i32 %pitch0, %pitch0'),
            ('mul i32 %win1.row, %pitch0', 'mul i32 %pitch0, 256'),
            ('i32 %win1.word', 'i32 %pitch0'),
            ('load i32, ptr %v1, align 4', 'load i32, ptr %v1, align 8'),
            ('ptr %p1, i32 0', 'ptr %p1, i32 %pitch0'),
        ):
            modified = self.raw.replace(old, new, 1)
            self.assertNotEqual(modified, self.raw)
            if old.startswith('and '):
                # Apply the mask to the row that actually uses index 8.
                modified = self.raw.replace('.index, 7\n', '.index, 15\n')
            with self.subTest(old=old), self.assertRaises(Rejected) as failed:
                self.verify(modified)
            self.assertEqual(failed.exception.code, 'M11')
        for index in (0, 8, 64):
            extra = f'  %ptr = getelementptr i32, ptr %p0, i32 {index}\n  %extra = load i32, ptr %ptr, align 4\n'
            with self.assertRaises(Rejected) as failed:
                self.verify(self.raw.replace('entry:\n', 'entry:\n' + extra))
            self.assertEqual(failed.exception.code, 'M11')

    def test_qf_bv_detects_a_mismatched_term(self):
        p = Positions(Window(8, 8, 32), 32)
        for i in range(64):
            row, col = divmod(i, 8)
            start = p.arithmetic('mul', p.pitch, p.literal(4 * row))
            p.load(p.arithmetic('add', start, p.literal(4 * col)))
        p.used[63] = p.used[62]
        with self.assertRaises(Rejected) as error:
            p.prove()
        self.assertEqual(error.exception.code, 'M11')
        self.assertIn('pitch', error.exception.detail['witness'])

    def test_disjoint_or_signed_extent_and_truncation(self):
        for bits in (32, 64):
            for size in (32, 64):
                shape = Window(8, 8, size)
                p = Positions(shape, bits)
                self.assertLessEqual((7 * p.limit + 8) * p.size, p.signed)
                self.assertGreater((7 * (p.limit + 1) + 8) * p.size, p.signed)
                with self.assertRaises(Rejected):
                    p.arithmetic('or disjoint', p.pitch, p.literal(1))
                with self.assertRaises(Rejected):
                    p.arithmetic('shl', p.pitch, p.literal(bits))
                with self.assertRaises(Rejected):
                    p.address(p.literal(0), p.pitch, 8 * p.size)
                with self.assertRaises(Rejected):
                    p.load(p.literal(8 * p.size))
                with self.assertRaises(Rejected):
                    p.prove()
                with self.assertRaises(Rejected) as invalid:
                    with patch.object(Window, 'maximum_pitch', return_value=p.limit - 1):
                        geometry(shape, bits)
                self.assertEqual(invalid.exception.code, 'M11')

    def test_unknown_stops_before_emission(self):
        with (
            patch('solver_bridge.solve', side_effect=Unknown(0, 'time limit')),
            self.assertRaises(Rejected) as failed,
        ):
            geometry(Window(8, 8, 32), 64)
        self.assertEqual(failed.exception.code, 'M13')
        with TemporaryDirectory() as work, patch(__package__ + '.variable.emit_bundle') as emit:
            with patch.object(Positions, 'prove', side_effect=Rejected('M13', 'unknown physical address')):
                with self.assertRaises(Rejected) as failed:
                    build(Path(work), z3_api(), 'wasm32', None, 2, 32)
            self.assertEqual(failed.exception.code, 'M13')
            emit.assert_not_called()
            self.assertEqual(list(Path(work).iterdir()), [])
