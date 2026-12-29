"""Negative controls for vector equivalence, executable relocations and timing."""

from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
from struct import pack
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock

from aidllvm import emit
from check import compile_source
from verification.vector.checks import program
from verification.vector import bounds, replay
from verification.vector.dispatch import summarize
from verification.vector.equivalence import Interpreter, run, z3_api
from verification.vector.linked import _verify


class IndependentEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        module = compile_source(program('aarch64', None))
        raw = module.llvm_ir(simd=True)
        cls.ir = emit(raw, 'aarch64', 'ir', 2, simd='neon').decode()
        cls.solver = z3_api()

    def test_incorrect_flags_and_lane_changes_are_satisfiable(self):
        for name, old, new in (
            ('peak31', 'i32 123)', 'i32 124)'),
            ('peak31', ', 195\n', ', 194\n'),
            ('floor13', 'i64 -201)', 'i64 -202)'),
            ('scaled24', '<i32 0, i32 2,', '<i32 1, i32 2,'),
            ('scaled24', 'zext <16 x i16>', 'zext nneg <16 x i16>'),
            ('mix8', 'add <4 x i32>', 'add nuw <4 x i32>'),
            ('mix8', 'xor <4 x i32>', 'or <4 x i32>'),
            ('bias7', 'i64 48\n', 'i64 40\n'),
            ('prefix16', 'add i32', 'sub i32'),
        ):
            with self.subTest(name=name, replacement=new):
                start = self.ir.index('{', self.ir.index('@' + name + '('))
                head, tail = self.ir[:start], self.ir[start:]
                self.assertIn(old, tail)
                bad = head + tail.replace(old, new, 1)
                query = Interpreter(name).interpret(bad)
                run(self.solver, query, expected='sat')

    def test_reject_out_of_bounds_reads_poison_and_unchecked_forms(self):
        for name, old, new in (
            ('bias7', 'i64 48\n', 'i64 56\n'),
            ('scaled24', '<i32 0, i32 2,', '<i32 32, i32 2,'),
            ('scaled24', 'ptr %p0, i64 68', 'ptr %p0, i64 72'),
            ('mix8', 'align 4', 'align 16'),
            ('mix8', '<4 x i32> zeroinitializer', '<4 x i32> <i32 0, i32 1, i32 2, i32 3>'),
            ('floor13', '@llvm.umin.i64', '@llvm.umax.i64'),
            ('peak31', 'load <16 x i32>', 'load volatile <16 x i32>'),
        ):
            with self.subTest(name=name, old=old):
                start = self.ir.index('{', self.ir.index('@' + name + '('))
                head, tail = self.ir[:start], self.ir[start:]
                self.assertIn(old, tail)
                with self.assertRaises(ValueError):
                    Interpreter(name).interpret(head + tail.replace(old, new, 1))

    def test_unknown_is_not_a_pass(self):
        solver = Mock()
        solver.Z3_eval_smtlib2_string.return_value = b'unknown'
        with self.assertRaisesRegex(ValueError, 'unknown'):
            run(solver, '(check-sat)')
        solver.Z3_del_context.assert_called_once()

    def test_bounds_reject_dropped_carry_and_incorrect_product_limits(self):
        def faulty(op, a, b, shift=None):
            bits = bounds.significant_bits(op, a, b, shift)
            return bits - 1 if a == 15 and b == 14 else bits

        for opcode in (bounds.ADD, bounds.MUL, bounds.AND, bounds.OR, bounds.XOR, bounds.SUB):
            with self.subTest(opcode=opcode):
                query, _ = bounds.cases(opcode, 15, faulty)
                run(self.solver, query, expected='sat')
        # A bad shift extreme cannot be discharged by the per-lane proof.
        with self.assertRaisesRegex(ValueError, 'aggregation'):
            bounds.cases(bounds.SHL, 15, lambda op, a, b, shift: 32 - shift)

    def test_signed_max_requires_independent_proof_of_every_sign_bit(self):
        src = program('x86_64', None)
        raw = compile_source(src, 'x86_64').llvm_ir(simd=True)
        ir = emit(raw, 'x86_64', 'ir', simd='sse2').decode()
        self.assertIn('llvm.vector.reduce.smax', ir)
        run(self.solver, Interpreter('scaled24').interpret(ir))
        run(self.solver, Interpreter('priority16').interpret(ir))
        changed = ir.replace('llvm.vector.reduce.umax.', 'llvm.vector.reduce.smax.')
        run(self.solver, Interpreter('priority16').interpret(changed), expected='sat')
        # A negative input must be reported even if other model checks
        # were omitted. Isolate the sign-bit obligation from the oracle.
        model = Interpreter('scaled24')
        model.registers['%words'] = ('x0_0', 'x0_1')
        model.instruction('tail call i32 @llvm.vector.reduce.smax.v2i32(<2 x i32> %words)')
        run(self.solver, model.query(), expected='sat')

    def test_linked_arm_page_and_vector_offset(self):
        raw = pack('<II', 0x90000008, 0x3DC00100)
        linked = pack('<II', 0xB0000008, 0x3DC00500)
        pool = bytes(range(16))
        refs = [(0, 275, pool), (4, 299, pool)]

        def read(address, size):
            return pool if (address, size) == (0x401010, 16) else bytes(16)

        _verify(linked, 0x400000, raw, refs, 'aarch64', read)
        for pos in range(len(linked)):
            bad = bytearray(linked)
            bad[pos] ^= 1
            with self.subTest(pos=pos), self.assertRaises(ValueError):
                _verify(bad, 0x400000, raw, refs, 'aarch64', read)
        with self.assertRaises(ValueError):
            _verify(linked, 0x400000, raw, refs[:1], 'aarch64', read)

    def test_linked_x86_negative_displacement_and_constant(self):
        image = b'\x0f\x28\x05'
        rel = image + pack('<i', -23)
        pool = bytes(range(16))

        def read(address, size):
            self.assertEqual((address, size), (0xFF0, 16))
            return pool

        _verify(rel, 0x1000, image + bytes(4), [(3, 2, pool)], 'x86_64', read)
        with self.assertRaisesRegex(ValueError, 'constant'):
            _verify(rel, 0x1000, image + bytes(4), [(3, 2, bytes(16))], 'x86_64', read)

    def test_require_both_layouts_and_balanced_pairs(self):
        rows = [
            dict(
                layout=str(layout),
                operation=op,
                workload=load,
                pair=i,
                first='aid' if i % 2 else 'rust',
                calls=4096 * (128 if op == 'deliver' else 16),
                aid_ns=1000000,
                rust_ns=1100000 if not layout else 1049999,
                sum='1',
                fingerprint='3',
            )
            for layout in range(2)
            for op in ('pick', 'deliver', 'pipeline')
            for load in ('dense', 'mixed')
            for i in range(4)
        ]
        self.assertEqual(summarize(rows, 4, 1)['mixed_pipeline']['winner'], 'unclear')
        for row in rows:
            row['rust_ns'] = 1050000
        self.assertEqual(summarize(rows, 4, 1)['mixed_pipeline']['winner'], 'aid')
        for key, bad in (('sum', '2'), ('pair', 1), ('first', 'aid'), ('calls', 1)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                summarize([{**rows[0], key: bad}, *rows[1:]], 4, 1)

    def test_archived_measurements_and_negative_controls(self):
        root = Path(__file__).resolve().parents[1] / 'verification/logs/2026-12-29-simd'
        benchmarks, objects, arrays = [
            json.loads((root / (name + '.json')).read_bytes()) for name in ('summary', 'objects', 'kernels')
        ]
        with redirect_stdout(StringIO()):
            for level in ('O2', 'O3'):
                self.assertEqual(replay.dispatch(root, benchmarks, level), 768)
                self.assertEqual(replay.kernels(arrays, level), 1024)
        replay.compilation(objects)
        with TemporaryDirectory() as work:
            (Path(work) / 'O2-rust-0.csv').write_bytes(b'damaged')
            with self.assertRaisesRegex(ValueError, 'checksum'):
                replay.dispatch(Path(work), benchmarks, 'O2')
        objects['O2_emission']['backend']['base_ms']['median'] = 0
        with self.assertRaisesRegex(ValueError, 'compile time'):
            replay.compilation(objects)
        arrays['O3']['summary']['bias7']['winner'] = 'simd'
        with self.assertRaisesRegex(ValueError, 'timing mismatch'):
            replay.kernels(arrays, 'O3')
