"""Fixed-stride loads must pass all lane checks, including the final lane."""

from unittest import TestCase
from unittest.mock import patch

from solver_bridge import Unknown
from .agreement import agree, Rejected
from .compiler import build
from .ir import Interpreter
from .physical import source, Surface


def transposed_ir(width, lanes):
    """Emit the elementary column reads independently of LLVM's cost model."""
    ty = f'<{lanes} x i{width}>'
    fn = f'@llvm.experimental.vp.strided.load.v{lanes}i{width}.p0.i64'
    mask = f'<{lanes} x i1> <' + ', '.join('i1 true' for _ in range(lanes)) + '>'
    size = width // 8
    lines = [f'define signext i32 @from_surface{width}(ptr %p0, ptr %p1) {{', 'entry:']
    for n in range(0, 64, lanes):
        column, first = divmod(n, 8)
        lines.extend(
            [
                f'  %a{n} = getelementptr i{width}, ptr %p0, i64 {first * 8 + column}',
                f'  %b{n} = getelementptr i{width}, ptr %p1, i64 {n}',
                f'  %r{n} = tail call {ty} {fn}(ptr align {size} %a{n}, i64 {8 * size}, {mask}, i32 {lanes})',
                f'  store {ty} %r{n}, ptr %b{n}, align {size}',
            ]
        )
    lines.extend(
        [
            '  ret i32 0',
            '}',
            f'declare {ty} {fn}(ptr nocapture, i64, <{lanes} x i1>, i32) #1',
            'attributes #1 = { nocallback nofree nosync nounwind willreturn memory(argmem: read) }',
        ]
    )
    return '\n'.join(lines) + '\n'


class StridedLoads(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.specs = {w: agree(source(w)) for w in (32, 64)}

    def test_exact_column_vectors_and_no_arithmetic_credit(self):
        for width, lanes in ((32, 4), (32, 8), (64, 4)):
            with self.subTest(width=width, lanes=lanes):
                parser = Interpreter(self.specs[width], 'riscv64')
                proof = parser.check(transposed_ir(width, lanes))
                self.assertEqual(len(proof.clauses), 65)
                self.assertEqual(parser.vector_ops, 0)

    def test_rvv_real_objects_and_wrong_promises(self):
        for width in (32, 64):
            chosen, files = build(source(width), target='riscv64', profile='rvv', opt=3, strict=True)
            self.assertIsNone(chosen.rejected)
            self.assertIn(b'@llvm.experimental.vp.strided.load.', files['target.ll'])
            self.assertEqual(chosen.selected.vector_ops, 0)
            with self.assertRaisesRegex(Rejected, 'no confirmed vector arithmetic'):
                build(source(width), target='riscv64', profile='rvv', opt=3, strict=True, require_simd=True)

    def test_bad_mask_type_length_and_nonconstant_or_excessive_stride(self):
        valid = transposed_ir(32, 8)
        for old, new in [
            ('i1 true', 'i1 false'),
            ('i1 true', 'i1 poison'),
            ('i1 true, ', ''),
            ('>, i32 8)', '>, i32 7)'),
            ('ptr align 4', 'ptr align 8'),
            ('i64 32, <', 'i64 %a0, <'),
            ('i64 32, <', 'i64 -4, <'),
            ('i64 32, <', 'i64 0, <'),
            ('i64 32, <', 'i64 3, <'),
            ('i64 32, <', 'i64 40, <'),
            ('i64 32, <', f'i64 {1 << 62}, <'),
            ('i64 32, <', f'i64 {1 << 63}, <'),
            ('ptr align 4 %a0', 'ptr align 4 %b0'),
            ('v8i32.p0', 'v8i32.p1'),
            ('load.v8i32', 'load.v4i32'),
            ('ptr nocapture', 'ptr noalias'),
        ]:
            changed = valid.replace(old, new, 1)
            self.assertNotEqual(changed, valid)
            with self.subTest(change=new), self.assertRaisesRegex(Rejected, 'M11'):
                Interpreter(self.specs[32], 'riscv64').check(changed)
        for invalid in (valid[: valid.index('declare ')], valid + '\n' + valid.split('}\n', 1)[1]):
            with self.assertRaisesRegex(Rejected, 'M11'):
                Interpreter(self.specs[32], 'riscv64').check(invalid)
        with self.assertRaisesRegex(Rejected, 'M11'):
            Interpreter(self.specs[64], 'riscv64').check(transposed_ir(64, 8))
        with self.assertRaisesRegex(Rejected, 'M11'):
            Interpreter(self.specs[32], 'aarch64').check(valid.replace('signext ', ''))

    def test_in_bounds_but_wrong_stride_is_an_arithmetic_counterexample(self):
        for w in (32, 64):
            valid = transposed_ir(w, 4)
            changed = valid.replace(f'i64 {w}, <', f'i64 {w // 8}, <', 1)
            with self.assertRaises(Rejected) as caught:
                Interpreter(self.specs[w], 'riscv64').check(changed)
            self.assertEqual(caught.exception.code, 'M12')
            self.assertTrue(caught.exception.detail['witness'])
            with self.assertRaisesRegex(Rejected, 'M11'):
                Surface(self.specs[w], 'riscv64').check(valid)

    def test_unknown_does_not_authorize_a_verified_vector_shape(self):
        with (
            patch('solver_bridge.solve', side_effect=Unknown(0, 'deadline')),
            self.assertRaisesRegex(Rejected, 'M13'),
        ):
            Interpreter(self.specs[32], 'riscv64').check(transposed_ir(32, 8))
