"""Positive and adversarial cases for the whole-function integer fold matcher."""

import unittest
from unittest.mock import patch

import aidllvm
from check import compile_source
from model import run
from syntax import AidError


def reduction(n=16, width=32, *, seed=19, start=0, pred='>', opposite=False, depth=2):
    stop = start + n
    condition = f'best {pred} v' if opposite else f'v {pred} best'
    lane = f'let v=(x +% i) ^ 13; if {condition} {{best=v;}}'
    if depth >= 1:
        lane = 'if (x & 1) != 0 { ' + lane + ' }'
    if depth >= 2:
        lane = 'if x > 3 { ' + lane + ' }'
    return f"""proc fold(a:loan view<u{width},{stop}>)->u{width} uses [read(a)]{{
        let mut best:u{width}={seed};
        for i in {start}..{stop} {{
            let x=a[i];
            {lane}
        }}
        return best;
    }}"""


def optimize(raw, level=2):
    return aidllvm.emit(raw, 'aarch64', 'ir', level, simd='neon').decode()


class IntegerReductions(unittest.TestCase):
    def test_paired_halfwords_need_a_suitable_word_product_and_an_eligible_target(self):
        source = reduction(16, depth=0).replace('(x +% i) ^ 13', '((x & 65535) *% ((x >> 16) & 63)) << 6')
        ir = compile_source(source).llvm_ir(simd=True)
        vector = optimize(ir)
        self.assertIn('load <32 x i16>', vector)
        self.assertIn('shufflevector', vector)
        self.assertIn('shl <16 x i16>', vector)
        for variant in (
            source.replace('>> 16', '>> 12'),
            source.replace('65535', '131071'),
            source.replace('*%', '+%'),
            source.replace('0..16', '0..4'),
        ):
            with self.subTest(variant=variant):
                result = optimize(compile_source(variant).llvm_ir(simd=True))
                self.assertNotIn('load <32 x i16>', result)
                self.assertIn('aid.reduce:', result)
        # A wide factor prevents the shift being moved into a halfword.
        wide = optimize(compile_source(source.replace('& 63', '& 65535')).ir)
        self.assertNotIn('shl <16 x i16>', wide)
        for target in ('riscv64', 'wasm32'):
            other = compile_source(source, target)
            self.assertNotIn(b'load <32 x i16>', aidllvm.emit(other.ir, target, 'ir', simd='auto'))
        x86 = compile_source(source, 'x86_64')
        self.assertNotIn(b'load <32 x i16>', aidllvm.emit(x86.ir, 'x86_64', 'ir', simd='avx2'))
        self.assertIn(b'load <32 x i16>', aidllvm.emit(x86.ir, 'x86_64', 'ir', simd='sse2'))

    def test_keep_scalar_blocks_neon_fold_rewriting(self):
        raw = compile_source(reduction(16)).llvm_ir(simd=True)
        disabled = aidllvm.emit_bundle(raw, 'aarch64', simd='neon', keep_scalar=('fold',))
        self.assertNotIn(b'aid.reduce:', disabled['ir'])
        self.assertNotIn(b' x i32>', disabled['ir'])

    def test_sse2_never_assumes_positive_values_or_seed(self):
        src = reduction(16, depth=0, seed=0x80000015)

        def optimized(expr, *, minimum=False):
            text = src.replace('(x +% i) ^ 13', expr)
            if minimum:
                text = text.replace('if v > best', 'if v < best')
            raw = compile_source(text, 'x86_64').llvm_ir(simd=True)
            return aidllvm.emit(raw, 'x86_64', 'ir', simd='sse2').decode()

        product = '((x & 65535) *% ((x >> 16) & 32767))'
        positive = optimized(product)
        # A seed above every positive value can eliminate the whole body.
        self.assertTrue('ret i32 -2147483627' in positive or '@llvm.umax.' in positive)
        src = reduction(16, depth=0)
        self.assertIn('@llvm.vector.reduce.smax', optimized(product))
        self.assertIn('@llvm.vector.reduce.umin', optimized(product, minimum=True))
        for expr in (
            product.replace('32767', '65535'),
            product + ' << 1',
            product + ' -% 2',
            product + ' ^ 0x80000000',
            product + ' | 0x80000000',
            product + ' +% 0x7fffffff',
            product + ' ^ (i << 28)',
        ):
            with self.subTest(expr=expr):
                result = optimized(expr)
                self.assertNotIn('@llvm.vector.reduce.smax', result)
                self.assertIn('@llvm.vector.reduce.umax', result)

    def test_both_predicate_orders_and_tie_policies(self):
        for width in (32, 64):
            for op in ('>', '>=', '<', '<='):
                for reversed_order in (False, True):
                    maximum = (op[0] == '>') != reversed_order
                    src = reduction(
                        11,
                        width,
                        start=1,
                        pred=op,
                        opposite=reversed_order,
                        depth=0,
                        seed=17 if maximum else (1 << width) - 23,
                    )
                    with self.subTest(width=width, pred=op, reverse=reversed_order):
                        ir = optimize(compile_source(src).llvm_ir(simd=True))
                        self.assertIn('aid.reduce:', ir)
                        self.assertIn('@llvm.vector.reduce.' + ('umax' if maximum else 'umin'), ir)
                        self.assertNotIn('br i1', ir)
                        self.assertNotIn('alloca', ir)

    def test_load_alignment_and_odd_remainders(self):
        for n in (1, 2, 3, 4, 5, 7, 8, 15, 16, 17, 31, 32, 63, 64):
            for width in (32, 64):
                with self.subTest(n=n, width=width):
                    module = compile_source(reduction(n, width, depth=n % 3))
                    ir = optimize(module.llvm_ir(simd=True))
                    self.assertEqual('aid.reduce:' in ir, width * n >= 128)
                    for line in ir.splitlines():
                        if ' = load ' in line:
                            self.assertIn(f'align {width // 8}', line)
                    if n >= 4:
                        self.assertNotIn('br i1', ir)
                    src = [(1 << width) - 1] * n
                    values = [((x + i) % (1 << width)) ^ 13 for i, x in enumerate(src)]
                    self.assertEqual(run(module, 'fold', [src])['result'], max(19, *values))

    def test_masks_and_guarded_shift_have_total_operands(self):
        src = reduction(17).replace('(x +% i) ^ 13', '(((x >> 3) *% 5) << 6) | i')
        ir = optimize(compile_source(src).llvm_ir(simd=True))
        self.assertIn('aid.reduce:', ir)
        self.assertIn('select <16 x i1>', ir)
        self.assertIn('i32 19', ir)
        self.assertIn('llvm.vector.reduce.umax.v16i32', ir)
        self.assertIn('i64 64', ir)  # final scalar word at byte offset 64

    def test_rewrite_requires_the_full_function_and_all_lanes(self):
        original = reduction(8)
        for src in (
            original.replace('x > 3', 'x > best'),
            original.replace('x +% i', 'x +% best'),
            original.replace('best=v;', 'best=v +% 1;'),
            original.replace('best=v;}', 'best=v;} else {best=99;}'),
            original.replace('return best;', 'return best ^ 2;'),
            original.replace('let x=a[i];', 'let x=a[i];if x==0{return best;}'),
            original.replace('let x=a[i];', 'let x=a[i];let y=a[0];'),
            original.replace('let x=a[i];', 'let x=a[0];'),
            original.replace('if x > 3', 'if a[0] > 3'),
            original.replace('a:loan', 'a:edit')
            .replace('read(a)', 'read(a),write(a)')
            .replace('let x=a[i];', 'let x=a[i];store a[i]=x;'),
        ):
            with self.subTest(src=src):
                self.assertNotIn('aid.reduce:', optimize(compile_source(src).llvm_ir(simd=True)))

    def test_raw_ir_counterexamples_do_not_create_a_plan(self):
        raw = compile_source(reduction(8)).ir
        for old, new in (
            ('@fold(ptr %p0) {', '@fold(ptr %p0) noimplicitfloat {'),
            ('i64 7\n', 'i64 6\n'),
            ('ptr %p0, i64 7', 'ptr %p0, i64 64'),
            ('getelementptr i32', 'getelementptr inbounds i32'),
            ('align 4', 'align 1'),
            ('add i32', 'add nuw i32'),
            ('add i32', 'add nsw i32'),
            ('add i32 %v2, 0', 'shl i32 %v2, 32'),
            ('add i32 %v2, 0', 'lshr exact i32 %v2, 1'),
            ('add i32 %v2, 0', 'lshr i32 %v2, %v2'),
            ('icmp ugt i32 %v7', 'icmp sgt i32 %v7'),
            ('icmp ugt i32 %v7', 'icmp ult i32 %v7'),
            ('i32 %v7, 19', 'i32 %v7, 23'),
            ('[ 19, %b4 ]', '[ 20, %b4 ]'),
            ('[ %v9, %b7 ]', '[ %v7, %b7 ]'),
            ('xor i32 %v6', 'or i32 %v6'),
        ):
            with self.subTest(old=old, new=new):
                self.assertIn(old, raw)
                mutated = raw.replace(old, new, 1)
                self.assertNotIn('aid.reduce:', optimize(mutated))

    def test_malformed_input_and_invalid_contract_stop_before_the_pass(self):
        src = reduction(8)
        with patch('reductions.vectorize') as vectorize:
            with self.assertRaisesRegex(RuntimeError, 'verification failed'):
                optimize(compile_source(src).ir.replace('i32 %v2, 3', 'i32 %v7, 3'))
            with self.assertRaises(AidError) as err:
                compile_source(src.replace('uses [read(a)]', 'uses [read(a)] ensures [result==0]'))
            self.assertEqual(err.exception.code, 'E72')
            vectorize.assert_not_called()

    def test_only_opt_in_at_o2_o3_and_llvm_verifies_the_replacement(self):
        raw = compile_source(reduction(8)).ir
        for opt in range(4):
            self.assertNotIn(b'aid.reduce:', aidllvm.emit(raw, 'aarch64', 'ir', opt))
            lib = aidllvm._library()
            with patch.object(lib, 'LLVMVerifyModule', wraps=lib.LLVMVerifyModule) as verify:
                ir = optimize(raw, opt)
            self.assertEqual('aid.reduce:' in ir, opt >= 2)
            self.assertEqual(verify.call_count, 1 + int(opt > 0) + int(opt >= 2))
