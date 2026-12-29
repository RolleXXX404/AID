"""Short bitwise reductions can defer unrolling until after loop vectorization."""

import unittest

from bundle import generate
from check import compile_source, compile_with_proofs
from loopir import Selection
from syntax import AidError
from verification.loops.packed_masks import query

MASK = """proc delta(a:loan view<u32,16>,c:u32)->u32 uses[read(a)]
    ensures [result==0 => a[0]==c && a[15]==c] {
    let mut x:u32=0;
    for i in 0..16 { x |= a[i] ^ c; }
    return x;
}"""
FOLLOW = 'llvm.loop.vectorize.followup_vectorized'


class MaskTests(unittest.TestCase):
    def test_instruction_replay_rejects_bad_addresses_lanes_and_unsupported_effects(self):
        load = b'\x20\x00\xfd\x00\x02\x00'
        extract = b'\xfd\x1b\x00\x0b'
        cases = [
            (load[:-1] + b'\x34' + extract, 'outside view'),
            (load.replace(b'\x20\x00', b'\x20\x01') + extract, 'stack operand'),
            (load + load + b'\xfd\x0d' + bytes(reversed(range(16))) + extract, 'non-word shuffle'),
            (load + b'\xfd\x1b\x04\x0b', 'bad i32 lane'),
            (load + b'\xfd\x0b' + extract, 'unsupported SIMD subopcode'),
            (load + extract + b'\x0b', 'trailing bytes'),
        ]
        for code, reason in cases:
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                query(code, 1, False)

    def test_auto_defers_unrolling_only_for_the_vector_body(self):
        mod, (proof,) = compile_with_proofs(MASK, 'wasm32', loops='auto')
        ref, (base,) = compile_with_proofs(MASK, 'wasm32')
        self.assertEqual(proof.query, base.query)
        self.assertEqual(mod.llvm_ir(loops='expand', simd=True), ref.llvm_ir(simd=True))
        self.assertNotIn(FOLLOW, mod.ir)
        ir = mod.llvm_ir(simd=True)
        self.assertEqual(ir.count('load i32'), 1)
        self.assertIn(FOLLOW, ir)
        self.assertIn('llvm.loop.isvectorized', ir)
        self.assertIn('llvm.loop.unroll.full', ir)
        self.assertIn('llvm.loop.unroll.disable', ir)
        self.assertNotIn('!AID', ir)
        for level in (2, 3):
            files, rep = generate(mod, MASK.encode(), level, False, simd='simd128', require_simd=['delta'])
            self.assertEqual(rep['loops']['decisions'][0]['reason'], 'vector-reduction')
            self.assertEqual(rep['loops']['backedges']['raw']['delta'], 1)
            self.assertNotIn(b'ptrtoint', files['target.ll'])
            if not rep['loops']['backedges']['target']['delta']:
                with self.assertRaisesRegex(ValueError, 'raw 1, target 0'):
                    generate(mod, MASK.encode(), level, False, simd='simd128', require_loop=['delta'])
            _, kept = generate(
                mod,
                MASK.encode(),
                level,
                False,
                simd='simd128',
                loops='keep',
                require_simd=['delta'],
                require_loop=['delta'],
            )
            self.assertEqual(kept['loops']['backedges']['target']['delta'], 1)

    def test_explicit_decisions_and_non_wasm_targets(self):
        m = compile_source(MASK, 'wasm32', loops='auto')
        for mode in ('expand', 'keep', '2', '4', '8', '16'):
            override = Selection.parse('auto', [f'4:5={mode}'])
            plain = m.llvm_ir(loops=mode, simd=True)
            self.assertNotIn(FOLLOW, plain)
            self.assertEqual(m.llvm_ir(loops=override, simd=True), plain)
        for target in ('aarch64', 'x86_64', 'riscv64'):
            native = compile_source(MASK, target, loops='auto')
            self.assertEqual(native.llvm_ir(simd=True), native.llvm_ir(simd=True, loops='expand'))
        _, scalar = generate(m, MASK.encode(), 3, False, simd='simd128', keep_scalar=['delta'])
        self.assertEqual(scalar['simd']['functions']['delta']['status'], 'scalar')

    def test_budget_and_shapes(self):
        def raw(n, body, word=32):
            text = f"""proc bitscore(a:loan view<u{word},16>,b:loan view<u{word},16>,c:u{word})
            ->u{word} uses[read(a),read(b)]{{
                let mut x:u{word}=0;let mut y:u{word}=c;
                for i in 0..{n} {{{body}}}
                return x ^ y;
            }}"""
            return compile_source(text, 'wasm32', loops='auto').llvm_ir(simd=True)

        for n in (1, 4, 7, 8, 9, 11, 12, 13, 15, 16):
            self.assertEqual(FOLLOW in raw(n, 'x |= a[i] ^ c;'), n in (12, 16))
        self.assertIn(FOLLOW, raw(8, 'x |= a[i] ^ c; y ^= a[i+8] ^ c;'))
        self.assertIn(FOLLOW, raw(16, 'x=x|a[i]; y&=a[i];'))
        self.assertNotIn(FOLLOW, raw(16, 'x |= a[i] ^ c;', 64))
        self.assertNotIn(FOLLOW, raw(8, 'x |= a[i]; y ^= a[i+7];'))
        for body in (
            'x |= a[i] ^ b[i];',
            'x |= a[i]; y ^= b[i];',
            'x |= a[0] ^ c;',
            'x ^= a[i] ^ y;',
            'x +%= a[i];',
            'x |= a[i];x |= a[i];',
            'if a[i]==0 {return 1;} x|=a[i];',
        ):
            self.assertNotIn(FOLLOW, raw(16, body))

    def test_mixed_loop_metadata_and_false_or_unsafe_programs(self):
        text = MASK.replace('    return x;', '    for j in 0..16 {x ^= a[j];}\n    return x;')
        text = text.replace('ensures [result==0 => a[0]==c && a[15]==c]', '')
        selection = Selection.parse('auto', ['5:5=keep'])
        m = compile_source(text, 'wasm32', loops=selection)
        raw = m.llvm_ir(simd=True)
        self.assertEqual(raw.count('distinct !'), 2)
        self.assertEqual(raw.count(FOLLOW), 1)
        self.assertEqual(raw.count(', !0, !3}'), 1)
        _, info = generate(m, text.encode(), 3, False, simd='simd128', require_loop=['delta'])
        self.assertEqual(info['loops']['backedges']['raw']['delta'], 2)
        for old, new, code in [('0..16', '0..17', 'E24'), ('|=', '^=', 'E72')]:
            with self.assertRaises(AidError) as err:
                compile_source(MASK.replace(old, new), 'wasm32', loops='auto')
            self.assertEqual(err.exception.code, code)
