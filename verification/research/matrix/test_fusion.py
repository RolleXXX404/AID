"""Prove the two original stages, including refusal behavior on either side."""

from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import solver_bridge
from syntax import AidError

from . import compiler, fusion
from .agreement import Rejected, agree
from .comparison import rust_comparison
from .compiler import build, compile_matrix, publish
from .execute import execute
from .fusion import fuse
from .ir import Interpreter
from .test_matrix import read

PIPE = Path(__file__).parent / 'pipelines'


def source(name):
    return (PIPE / (name + '.aid')).read_text()


FLOOR = source('floor')
CAP = source('ceiling')
CLIP = source('clip')
BIAS = source('bias')
RESTORE = source('restore')


class FusionTests(unittest.TestCase):
    def test_constant_shift_then_bounded_add(self):
        scale = 'matrix scale<L=3>(a:loan view<u32,L>,b:edit view<u32,L>)->u32 uses[read(a),write(b)]{guard max(a)<=255 else return 7; Math{b[j:L]=a[j]*2;} return 0;}'
        add = 'matrix offset<L=3>(b:loan view<u32,L>,c:loan view<u32,L>,d:edit view<u32,L>)->u32 uses[read(b),read(c),write(d)]{guard max(c)<=255 && max(b)<=510 else return 8; Math{d[j:L]=min(255,c[j]+b[j]);}return 0;}'
        for target in ('aarch64', 'x86_64'):
            item = compile_matrix(scale, then=add, target=target, opt=3, strict=True)
            self.assertIn('shl ', item.selected.target_ir)
            self.assertTrue(any(label.startswith('transfer shl ') for label in item.selected.after.clauses))
            self.assertEqual(
                execute(item, dict(a=[7, 99, 255], c=[4, 5, 71], d=[11] * 3))['outputs']['d'],
                [18, 203, 255],
            )

    def test_shift_range_retains_counter_and_flag_requirements(self):
        item = compile_matrix(read('transpose'), opt=0, strict=True)
        ir = item.selected.target_ir
        for n in (32, 64):
            for operation in (
                f'shl nuw i{n} {1 << (n - 1)}, 1',
                f'shl nsw i{n} {1 << (n - 2)}, 1',
                f'shl i{n} 1, {n}',
                f'lshr i{n} 1, {n}',
            ):
                mutated = ir.replace('entry:\n', f'entry:\n  %extra = {operation}\n', 1)
                self.assertNotEqual(mutated, ir)
                with (
                    self.subTest(operation=operation),
                    self.assertRaisesRegex(Rejected, 'M11: path does not establish'),
                ):
                    Interpreter(item.spec, 'aarch64').check(mutated)

    def test_variable_shift_stays_conservative_and_wrapping_does_not_narrow(self):
        from .ranges import Ranges, Fact
        from .proof import Obligations, bv

        q = Obligations(agree(read('transform')))
        r = Ranges(q)
        r.facts['x'] = Fact(0, 255, frozenset({'p0_0'}))
        r.facts['s'] = Fact(1, 1)
        r.transfer('true', 'shl', (), 32, 'x', 's', 'variable')
        self.assertNotIn('variable', r.facts)
        r.transfer('true', 'shl', (), 32, 'x', bv(26, 32), 'wrap')
        self.assertNotIn('wrap', r.facts)
        r.transfer('true', 'shl', (), 32, 'x', bv(1, 32), 'shifted')
        self.assertEqual(r.facts['shifted'], Fact(0, 510, frozenset({'p0_0'})))
        r.transfer('true', 'lshr', (), 32, 'shifted', bv(2, 32), 'shrunk')
        self.assertEqual(r.facts['shrunk'], Fact(0, 127, frozenset({'p0_0'})))
        r.transfer('true', 'add', ('nuw',), 32, 'shrunk', bv(1, 32), 'final')
        self.assertTrue(q.safety and 'p0_0' in q.safety[-1])

    def test_roundtrip_removes_the_intermediate(self):
        value = read('transpose')
        base = source('identity')
        checked, files = build(value, then=RESTORE, against=base, opt=3, strict=True)
        meta = json.loads(files['matrix.json'])
        self.assertEqual(list(checked.spec.law.views), ['src', 'restored'])
        self.assertEqual(meta['pipeline']['private_view'], 'dst')
        self.assertEqual(meta['pipeline']['bytes'], 48)
        self.assertIn('producer.matrix', files)
        self.assertIn('consumer.matrix', files)
        self.assertNotIn('alloca', checked.selected.raw)
        self.assertNotIn('dst', checked.selected.source)
        data = [[1, 4, 9], [16, 25, 36]]
        out = execute(checked, dict(src=data, restored=[[0] * 3 for _ in range(2)]))
        self.assertEqual(out['outputs']['restored'], data)
        for link in ('fusion', 'comparison'):
            for encoder, n in (('python', 7), ('rust', 1)):
                q = files[f'{link}-{encoder}.smt2']
                self.assertEqual(
                    subprocess.check_output(['z3', '-in', '-smt2'], input=q, timeout=60).split(),
                    [b'unsat'] * n,
                )

    def test_guard_order_overflow_and_name_capture(self):
        item = compile_matrix(read('transform'), then=BIAS, opt=2, strict=True)
        self.assertIn(solver_bridge.MATRIX_EXTREMA, item.selected.after.script)
        self.assertNotIn('max(y)', item.source)
        data = json.loads((PIPE / 'bias.json').read_text())
        self.assertEqual(execute(item, data)['outputs']['out'], [21, 32, 13])
        for bad in ('x', 'bias', 'both'):
            test = deepcopy(data)
            if bad != 'bias':
                test['x'][0] = 256
            if bad != 'x':
                test['bias'][0] = 256
            self.assertEqual(
                execute(item, test),
                dict(result=2 if bad == 'bias' else 1, stores=0, outputs={'out': data['out']}),
            )
        with self.assertRaisesRegex(Rejected, 'M16'):
            fuse(read('transform'), BIAS.replace('195075', '195074'))
        with self.assertRaisesRegex(Rejected, 'M07'):
            fuse(read('transform'), BIAS.replace('195075', '4294967295'))
        with self.assertRaisesRegex(AidError, 'M07'):
            fuse(read('transform').replace('255', '65535'), BIAS)
        self.assertIn('sum(ix2:Src', item.source)

    def test_pipeline_metadata_and_clamp(self):
        check, files = build(FLOOR, then=CAP, against=CLIP, profile='neon', opt=3, require_simd=True)
        self.assertEqual(check.pipeline.summary()['bytes'], 128)
        self.assertTrue(check.selected.vector_ops)
        self.assertEqual(check.decision, 'full-axis')
        self.assertIn('min(max(x[', check.source)
        _, again = build(check.source, profile='neon', opt=3, require_simd=True)
        for key in ('module.o', 'module.s', 'target.ll', 'raw.ll', 'binding.rs'):
            self.assertEqual(files[key], again[key])
        x = [0, 15, 16, 17, 234, 235, 236, 2**32 - 1] * 4
        self.assertEqual(
            execute(check, dict(x=x, dst=[77] * 32))['outputs']['dst'], [max(16, min(235, v)) for v in x]
        )

    def test_scalar_clamp_scheduler_respects_targets_and_modes(self):
        for target, mode, level, decision in [
            ('aarch64', 'auto', 3, 'group-clamps'),
            ('aarch64', 'auto', 2, 'full-axis'),
            ('aarch64', 'tile', 3, 'explicit'),
            ('x86_64', 'auto', 3, 'full-axis'),
        ]:
            with self.subTest(target=target, mode=mode, level=level):
                result = compile_matrix(
                    FLOOR, target=target, then=CAP, schedule=mode, opt=level, strict=True
                )
                self.assertEqual(result.decision, decision)
                order = result.selected.source
                self.assertEqual(order.index('x[3]') < order.index(' = 235;'), decision == 'group-clamps')

    def test_bad_chain_cannot_authorize_codegen(self):
        for consumer in (
            CAP.replace('Lane', 'Other'),
            CAP.replace('32>', '64>').replace('u32', 'u64'),
            CAP.replace('Lane=32', 'Lane=16'),
            CAP.replace('-> u32', '-> u64'),
            CAP.replace('mid', 'unrelated'),
            CAP.replace('mid[i]', '0'),
            CAP.replace('dst', 'x'),
        ):
            with self.assertRaisesRegex(Rejected, 'M16'):
                fuse(FLOOR, consumer)
        with self.assertRaisesRegex(Rejected, 'M16'):
            fuse(read('extrema'), CAP)
        with tempfile.TemporaryDirectory() as work, patch.object(compiler, 'attempt') as emit:
            dst = Path(work) / 'build'
            with (
                patch.object(fusion, 'prove', side_effect=Rejected('M13', 'deadline')),
                self.assertRaisesRegex(Rejected, 'M13'),
            ):
                publish(FLOOR, dst, then=CAP)
            with (
                patch.object(fusion, 'rust_comparison', side_effect=Rejected('M13', 'deadline')),
                self.assertRaisesRegex(Rejected, 'M13'),
            ):
                publish(FLOOR, dst, then=CAP)
            emit.assert_not_called()
            self.assertFalse(dst.exists())

    def test_injected_bad_substitution_fails_both_queries(self):
        a, b = agree(FLOOR), agree(CAP)
        text = fusion.propose(a, b, *fusion.interface(a.law, b.law))
        wrong = text.replace('16)', '17)')
        self.assertNotEqual(wrong, text)
        proof, bad = rust_comparison(wrong, FLOOR, CAP)
        self.assertIsNone(proof)
        self.assertIn('p0_0', bad)
        with patch.object(fusion, 'propose', return_value=wrong), self.assertRaisesRegex(Rejected, 'M12'):
            fuse(FLOOR, CAP)
        # A guard can fail for a mathematically representable value.
        # Neither encoder is allowed to silently assume this guard away.
        unsafe = CAP.replace('    Math', '    guard min(mid) >= 17 else return 3;\n    Math')
        proof, bad = rust_comparison(text, FLOOR, unsafe)
        self.assertIsNone(proof)
        self.assertTrue(bad)
        with patch.object(fusion, 'propose', return_value=text), self.assertRaisesRegex(Rejected, 'M12'):
            fuse(FLOOR, unsafe)

    def test_changing_only_the_constant_or_operator_is_detected(self):
        checked = compile_matrix(read('transform'), then=BIAS, opt=2, strict=True)
        text = checked.selected.target_ir
        mutated = text.replace('i32 255)', 'i32 254)')
        self.assertNotEqual(text, mutated)
        for ir in (mutated, text.replace('llvm.umin.', 'llvm.umax.')):
            with self.assertRaisesRegex(Rejected, 'M12'):
                Interpreter(checked.spec, 'aarch64').check(ir)

    def test_shared_input_and_fresh_binders(self):
        a = 'matrix a<L=2>(ix1:loan view<u32,L>,tmp:edit view<u32,L>)->u32 uses[read(ix1),write(tmp)]{Math{tmp[i:L]=ix1[i];}return 0;}'
        b = 'matrix b<L=2>(ix1:loan view<u32,L>,tmp:loan view<u32,L>,out:edit view<u32,L>)->u32 uses[read(ix1),read(tmp),write(out)]{Math{out[i:L]=max(tmp[i],ix1[i]);}return 0;}'
        pipe = fuse(a, b)
        self.assertEqual(list(pipe.spec.law.views), ['ix1', 'out'])
        self.assertNotIn('out[ix1:L]', pipe.source)

    def test_extremum_orientation_is_lossless_for_all_words(self):
        for width in (32, 64):
            for op in ('bvult', 'bvugt'):
                term = f"""(set-logic QF_BV)
(declare-const a (_ BitVec {width}))
(declare-const b (_ BitVec {width}))
(assert (distinct (ite ({op} a b) a b) (ite ({op} b a) b a)))
(check-sat)
"""
                self.assertEqual(
                    subprocess.check_output(
                        ['z3', '-in', '-smt2'], input=term.encode(), timeout=20
                    ).split(),
                    [b'unsat'],
                )
