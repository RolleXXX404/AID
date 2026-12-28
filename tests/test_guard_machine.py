"""The machine check must not silently model unsupported code or drop effects."""
from pathlib import Path
import unittest

from aidllvm import emit
from bundle import generate
from check import compile_source
from incremental import ObjectSession
from specialize import specialize
from verification.fusion import formula, functions
from verification.access import ACCESS, validate
from verification.guards_a64 import compare, machine
from verification.proof import z3_api
from verification.publication import instructions

SOURCE = (Path(__file__).resolve().parents[1] / 'examples/queue.aid').read_text(encoding='utf-8')
OPT = compile_source(SOURCE)
OLD = compile_source(SOURCE, fuse_guards=False)


class MachineTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.code = instructions(emit(OPT.ir, 'aarch64', 'obj', 2), 'sq_space')
        cls.old = functions(OLD.ir)['sq_space']

    def test_signature_and_load_predicate(self):
        self.assertEqual(compare(z3_api(), 'sq_space', self.old, self.code), [None, None])
        ir = functions(OPT.ir)['sq_space']
        self.assertIn('(_ bv1 32)', formula('sq_space', ir, True))
        self.assertIn('(_ bv0 32)', formula('sq_space', ir, True))

    def test_malformed_machine_access(self):
        load = self.code.index('ldar w8, [x0]')
        for bad in ['ldr w8, [x0]', 'ldar w8, [x1]', 'mov w0, wzr', 'ldar w19, [x0]',
                    'ret x8', 'str w0, [x0]', 'bl #8', 'b.eq #-4']:
            with self.subTest(inst=bad), self.assertRaises(ValueError):
                machine(self.code[:load] + [bad] + self.code[load+1:], 'sq_space')
        for insert in ('mov w0, wzr', 'ldar w8, [x0]'):
            with self.assertRaises(ValueError):
                machine(self.code[:load] + [insert] + self.code[load:], 'sq_space')

    def test_semantic_mask_and_carry_mutations(self):
        for old, new in (('#0xffffff00', '#0xfffffe00'), (', lo', ', eq')):
            code = [line.replace(old, new) for line in self.code]
            actual, observed = compare(z3_api(), 'sq_space', self.old, code)
            self.assertIsNotNone(actual)
            self.assertEqual(observed is None, old == ', lo')

    def test_session_and_report_use_selected_guard_mode(self):
        session = ObjectSession()
        normal = session.compile(SOURCE)
        reference = session.compile(SOURCE, fuse_guards=False)
        self.assertFalse(reference.reused)
        self.assertTrue(session.compile(SOURCE).reused)
        self.assertNotEqual(normal.data, reference.data)
        for module, data, count in [(OPT, normal.data, 4), (OLD, reference.data, 0)]:
            files, report = generate(module, SOURCE.encode(), 2, True)
            self.assertEqual(files['module.o'], data)
            self.assertEqual(len(report['guard_fusions']), count)
            for record in report['guard_fusions']:
                self.assertEqual((record['parameter'], record['width'], record['maximum']), ('n', 32, 256))

    def test_fixed_offset_and_single_acquire_are_both_checked(self):
        bound = compile_source(specialize(ACCESS.read_text(encoding='utf-8'), 'n', 8))
        name = 'sq_write_offset__n_8'
        ir = functions(bound.ir)[name]
        code = instructions(emit(bound.ir, 'aarch64', 'obj', 2), name)
        self.assertIsNone(validate(z3_api(), ir, name, 8))
        self.assertIsNotNone(validate(z3_api(), ir, name, 16))
        changed = [s.replace('#6, #3', '#6, #4') for s in code]
        result, event = compare(z3_api(), name, ir, changed)
        self.assertIsNotNone(result)
        self.assertIsNone(event)
        with self.assertRaisesRegex(ValueError, 'bit insert'):
            machine([s.replace('#6, #3', '#6, #32') for s in code], name)
