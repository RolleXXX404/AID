"""Normal flat views keep their signatures. Only explicit, checked loans can be strided."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from subprocess import CompletedProcess

from aidwindow.bindings import describe
from aidwindow.compiler import publish
from aidwindow.lowering import Window, crosscheck, layout, transform
from aidwindow.proof import obligations, prove
from check import compile_source
from solver_bridge import solve, SolverError, Unknown
from syntax import AidError

EXAMPLE = 'proc t(x:loan view<u32,8>,y:loan view<u32,8>)->u32 uses[read(x),read(y)]{return x[7]^y[3];}'
ARGS = ['t.y=4x2', 't.x=2x4']


class WindowTests(unittest.TestCase):
    def test_explicit_and_unambiguous_loans(self):
        module = compile_source(EXAMPLE)
        for specs in ([], ['t.z=2x4'], ['t.x=3x3'], ['t.x=8x2'], ['t.x=1x7'], ['t.x=1x08'], [ARGS[1]] * 2):
            with self.subTest(specs=specs), self.assertRaises(ValueError):
                layout(module, specs)
        for source in (
            EXAMPLE.replace('loan ', '', 1),
            EXAMPLE.replace('loan', 'edit', 1),
            EXAMPLE + EXAMPLE.replace('proc t', 'proc aid_window_t'),
        ):
            with self.assertRaises(ValueError):
                layout(compile_source(source), ARGS)
        for shape in ((0, 1, 32), (1, 3, 32), (9, 8, 64), (8, 8, 8), (True, 1, 32)):
            with self.assertRaises(ValueError):
                Window(*shape)

    def test_ir_coordinates_and_order(self):
        for target in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
            module = compile_source(EXAMPLE, target)
            plain = module.ir
            plan = layout(module, ARGS)
            report = describe(module, plan)['t']
            self.assertEqual(report['pitch_order'], ['x', 'y'])
            self.assertEqual(report['symbol'], 'aid_window_t')
            n = 32 if target == 'wasm32' else 64
            transformed = transform(plain, plan, n)
            self.assertIn(f'i{n} %pitch0, i{n} %pitch1)', transformed)
            self.assertIn(f'.row = lshr i{n}', transformed)
            self.assertIn(f'.col = and i{n}', transformed)
            self.assertEqual(transformed.count(' = getelementptr '), 2)
            self.assertNotIn('br ', transformed)
            self.assertEqual(plain, module.ir)
            self.assertNotIn('pitch', module.ir)
            self.assertEqual(transformed, transform(plain, layout(module, ARGS[::-1]), n))

    def test_maximum_pitch_and_address_refutations(self):
        for bits in (32, 64):
            for width in (32, 64):
                for cols in (1, 2, 4, 8, 16, 32, 64):
                    shape = Window(64 // cols, cols, width)
                    pitch = shape.maximum_pitch(bits)
                    limit = (1 << (bits - 1)) - 1
                    span = (shape.rows - 1) * pitch + cols
                    self.assertLessEqual(span * (width // 8), limit)
                    if shape.rows > 1:
                        self.assertGreater((span + shape.rows - 1) * (width // 8), limit)
        w = Window(2, 4, 32)
        script, data = prove(w, 32)
        self.assertEqual(data['claims'], 2)
        self.assertEqual(script.count('(check-sat-using '), 2)
        self.assertEqual([x['status'] for x in data['checks']], ['sat', 'unsat', 'unsat'])
        for mask in (1, 7):
            model = solve(obligations(w, 32, mask=mask), 2, ['pitch'])
            self.assertIsNotNone(model)
            self.assertGreaterEqual(model[1]['pitch'], 4)

    def test_escaped_pointer_and_incomplete_second_frontend(self):
        module = compile_source(EXAMPLE)
        for corrupt in (
            module.ir.replace('getelementptr i32', 'getelementptr i64'),
            module.ir.replace('entry:', 'entry:\n  call void @escape(ptr %p0)'),
            module.ir.replace('ptr %p0, ptr', 'ptr %p01, ptr'),
            module.ir.replace('@t(', '@other('),
        ):
            with self.assertRaises(ValueError):
                transform(corrupt, layout(module, ARGS), 64)
        with patch(
            'aidwindow.lowering.subprocess.run',
            return_value=CompletedProcess([], 0, module.ir.encode(), b''),
        ):
            with self.assertRaisesRegex(ValueError, 'mismatch'):
                crosscheck(EXAMPLE, module, ARGS, None)

    def test_no_publication_on_refusal_or_unknown(self):
        with TemporaryDirectory() as name:
            out = Path(name) / 'out'
            with self.assertRaisesRegex(AidError, 'E24'):
                publish(out, EXAMPLE.replace('x[7]', 'x[8]').encode(), ARGS)
            module = compile_source(EXAMPLE)
            candidate = transform(module.ir, layout(module, ARGS), 64).encode()
            fake = CompletedProcess([], 0, candidate, b'')
            with (
                patch('aidwindow.lowering.subprocess.run', return_value=fake),
                patch('aidwindow.compiler.emit_bundle') as emit,
            ):
                with (
                    patch('solver_bridge.solve', side_effect=Unknown(0, 'deadline')),
                    self.assertRaises(Unknown),
                ):
                    publish(out, EXAMPLE.encode(), ARGS)
                with (
                    patch('solver_bridge.solve', return_value=None),
                    self.assertRaisesRegex(SolverError, 'incomplete'),
                ):
                    publish(out, EXAMPLE.encode(), ARGS)
                emit.assert_not_called()
            self.assertFalse(out.exists())
            out.mkdir()
            with self.assertRaisesRegex(ValueError, 'new output'):
                publish(out, EXAMPLE.encode(), ARGS)
