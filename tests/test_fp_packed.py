"""SIMD evidence must match the floating operation, precision and lane count."""

from copy import deepcopy
import unittest
from unittest.mock import patch

from abi import describe, interface
from abi_peer import compare, projected
from aidllvm import SIMD_FEATURES
from bundle import generate
from check import compile_source
from simd import _ir_evidence, machine_evidence, matching_lanes
from verification.arithmetic.step_points import NAME, erase, source


def decoded(target, text):
    return machine_evidence(target, [(0, b'', text)])


class FloatingEvidence(unittest.TestCase):
    def test_require_named_float_lanes_in_ir_and_bytes(self):
        for target, asm, signature in [
            ('aarch64', 'fmul v0.4s, v2.4s, v1.s[0]', 'fmul <4 x float>'),
            ('aarch64', 'fsub v3.2d, v1.2d, v0.2d', 'fsub <2 x double>'),
            ('x86_64', 'addps %xmm0, %xmm1', 'fadd <4 x float>'),
            ('x86_64', 'vmulpd (%rax), %ymm0, %ymm2', 'fmul <4 x double>'),
            ('wasm32', 'f32x4.mul', 'fmul <4 x float>'),
            ('wasm32', 'f64x2.sub', 'fsub <2 x double>'),
        ]:
            with self.subTest(target=target, asm=asm):
                row = decoded(target, asm)
                self.assertEqual(row['packed_fp'], {signature: 1})

                def matches(operation):
                    fp = {}
                    ir = f'define void @f() {{\n  %v = {operation} %a, %b\n}}\n'
                    kinds = _ir_evidence(ir, fp)
                    return matching_lanes(
                        target, dict(**row, ir_fp=fp.get('f', {}), ir_packed_types=kinds['f'])
                    )

                op, ty = signature.split(' ', 1)
                self.assertTrue(matches(signature))
                self.assertFalse(matches(('fsub' if op == 'fmul' else 'fmul') + ' ' + ty))
                self.assertFalse(
                    matches(
                        signature.replace('double', 'float')
                        if 'double' in ty
                        else signature.replace('float', 'double')
                    )
                )
                self.assertFalse(matches(op + ' <8 x double>'))
                self.assertFalse(matches('add <4 x i32>'))
                self.assertFalse(matches('shufflevector ' + ty))

    def test_permutation_and_register_use_cannot_confirm_fp(self):
        for target, asm in [
            ('aarch64', 'fadd s1, s1, s2'),
            ('aarch64', 'fmul d3, d1, d0'),
            ('aarch64', 'fmul s0, s2, v3.s[0]'),
            ('aarch64', 'fmla v0.4s, v1.4s, v2.4s'),
            ('x86_64', 'vmulss %xmm0, %xmm1, %xmm2'),
            ('x86_64', 'addsd %xmm1, %xmm0'),
            ('x86_64', 'shufps $0, %xmm0, %xmm0'),
            ('x86_64', 'vbroadcastss %xmm0, %ymm0'),
            ('riscv64', 'vfadd.vv v0, v2, v3'),
            ('wasm32', 'f32.mul'),
            ('wasm32', 'f32x4.splat'),
        ]:
            row = decoded(target, asm)
            self.assertNotIn('packed_fp', row)
            self.assertFalse(
                matching_lanes(
                    target, dict(**row, ir_fp={'fmul <4 x float>': 1}, ir_packed_types={'<4 x float>': 1})
                )
            )

    def test_target_features_and_wrong_metadata(self):
        m = compile_source(erase(source(32)), loops='keep')
        default = describe(m)
        neon = describe(m, simd='neon')
        self.assertIn('-neon', default['target']['fp_features'])
        self.assertEqual(neon['target']['fp_features'], neon['target']['features'])
        self.assertIn('+neon', neon['target']['fp_features'])
        compare(m, interface(m, simd='neon'))
        for data, other in [(neon, default), (default, neon)]:
            bad = deepcopy(data)
            bad['target']['fp_features'] = other['target']['fp_features']
            with self.assertRaisesRegex(ValueError, 'FP profile'):
                projected(bad)
        self.assertEqual(describe(m), default)

    def test_target_profile_and_explicit_scalar_control(self):
        for profile, (target, _) in SIMD_FEATURES.items():
            text = erase(source(32))
            m = compile_source(text, target, loops='keep')

            def build(**kwargs):
                return generate(
                    m, text.encode(), 3, target != 'wasm32', simd=profile, no_builtins=True, **kwargs
                )

            with self.subTest(profile=profile):
                if profile == 'rvv':
                    with self.assertRaisesRegex(ValueError, 'no confirmed'):
                        build(require_simd=(NAME,))
                else:
                    files, report = build(require_simd=(NAME,))
                    row = report['simd']['functions'][NAME]
                    n = 8 if profile == 'avx2' else 4
                    self.assertEqual(set(row['packed_fp']), {f'fmul <{n} x float>', f'fadd <{n} x float>'})
                    self.assertEqual(row['status'], 'packed')
                    self.assertNotIn(b'contract ', files['target.ll'])
                _, report = build(keep_scalar=(NAME,))
                row = report['simd']['functions'][NAME]
                self.assertEqual(row['status'], 'scalar')
                self.assertFalse(row['vector_instructions'] or row['ir_packed_types'])

    def test_scalar_fp_exemption_does_not_apply_to_protocol_procedures(self):
        text = 'proc sample(s:signal<u32>)->u32 uses[acquire(s)]{return acquire(s);}'
        mod = compile_source(text)
        mock = decoded('aarch64', 'fmul s0, s1, s2')
        with patch('simd.machine_evidence', return_value=mock):
            with self.assertRaisesRegex(ValueError, 'protected procedure'):
                generate(mod, text.encode(), 3, True, simd='neon')
