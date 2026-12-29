"""Independent acceptance, refusal, replay and corruption checks for the experiment."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from check import compile_source
from model import run
from syntax import AidError
import solver_bridge

from . import compiler
from .agreement import Rejected, agree, rust_spec
from .compiler import build, compile_matrix, publish
from .execute import arguments, execute
from .ir import Interpreter
from .law import specialize
from .schedule import lower

HERE = Path(__file__).parent
CASES = HERE / 'cases'


def read(name):
    return (CASES / (name + '.aid')).read_text()


ORIGINAL = read('transform')
DATA = json.loads((CASES / 'transform.json').read_text())
GUARD = 'guard max(x) <= 255 && max(w) <= 255\n        else return 1;'


def negative():
    for old, new, code in [
        ('w[s,d]', 'w[d,s]', 'M04'),
        ('x[s]', 'x[d]', 'M04'),
        ('d:Dst', 'd:Src', 'M04'),
        ('s:Src', 's:Dst', 'M04'),
        ('w[s,d]', 'w[n,d]', 'M02'),
        ('s:Src', 'd:Src', 'M02'),
        ('s:Src', 'w:Src', 'M02'),
        ('Src=3', 'Src=0', 'M03'),
        ('Dst=3', 'Dst=65', 'M03'),
        ('Dst=3', 'Dst=22', 'M03'),
        ('Dst=3', 'Src=3', 'M02'),
        ('Dst=3', 'Col=3', 'M02'),
        ('w[s,d]', 'w[s]', 'M01'),
        ('w[s,d]', 'w[s,d,s]', 'M01'),
        ('w[s,d]', 'w[s,0]', 'M01'),
        ('w[s,d]', 'y[d]', 'M05'),
        ('w[s,d]', 'other[d]', 'M05'),
        ('write(y)', 'read(y)', 'M05'),
        ('read(x), ', '', 'M05'),
        ('read(x)', 'read(x), read(x)', 'M05'),
        ('y: edit', 'y: loan', 'M05'),
        ('x: loan', 'x: own', 'M05'),
        ('max(w)', 'max(y)', 'M05'),
        ('y[d:Dst] =', 'x[s:Src] =', 'M05'),
        ('y[d:Dst] =', 'y[d:Dst] = 0; y[d:Dst] =', 'M08'),
        ('y[d:Dst] = sum(s:Src, x[s] * w[s,d]);', '', 'M08'),
        ('return 1', 'return 0', 'M08'),
        ('return 0', 'return 2', 'M08'),
        ('x: loan view<u32', 'x: loan view<u64', 'M06'),
        ('w: loan view<u32', 'w: loan view<f32', 'M06'),
        ('return 1', 'return 4294967296', 'M06'),
        ('x[s] * w[s,d]', '4294967296', 'M06'),
        ('* w[s,d]', '*% w[s,d]', 'M01'),
        ('x[s] * w[s,d]', '(x[s] - 1) * 0', 'M07'),
        ('255', '65535', 'M07'),
        (GUARD, '', 'M07'),
        ('255 &&', '255 && min(x) >= 256 &&', 'M07'),
        ('max(x) <=', 'max(x) >=', 'M01'),
        ('x[s]', 'acquire(x)', 'M01'),
        ('x[s]', 'transform(s)', 'M05'),
        ('x[s]', '(' * 40 + 'x[s]' + ')' * 40, 'M09'),
        ('x[s]', '1+' * 40 + 'x[s]', 'M09'),
        ('transform', 'K' * 65, 'M09'),
        ('return 0;', 'return 0; stop', 'M01'),
        ('0;', '0; @', 'E01'),
    ]:
        assert old in ORIGINAL
        yield ORIGINAL.replace(old, new), code
    yield read('extrema').replace('0x3fff_ffff_ffff_ffff', '0x4000_0000_0000_0000'), 'M07'
    yield ORIGINAL.replace('u32', 'u64').replace('255', '18446744073709551615'), 'M07'
    yield ORIGINAL.replace('x[s] * w[s,d]', 'sum(k:Dst,' * 10 + '0' + ')' * 10), 'M02'
    yield (
        ORIGINAL.replace('x[s] * w[s,d]', ''.join(f'sum(k{i}:Dst,' for i in range(10)) + '0' + ')' * 10),
        'M09',
    )
    yield ORIGINAL.replace('max(x) <= 255', ' && '.join(['max(x) <= 255'] * 90)), 'M09'


class SpecificationTests(unittest.TestCase):
    def test_auto_stages_only_the_first_long_guard(self):
        text = (
            'matrix scan<A=6,B=8>(src:loan view<u32,A,B>,dst:edit view<u32,A,B>)'
            '->u32 uses[read(src),write(dst)] { guard max(src)<=255 else return 1;'
            'Math { dst[i:A,j:B]=src[i,j]; } return 0; }'
        )
        checked = compile_matrix(text, profile='neon', opt=3, strict=True)
        self.assertEqual(checked.selected.first_group, 16)
        self.assertEqual(checked.selected.source.split('guard', 1)[0].count('let '), 16)
        data = dict(src=[[0] * 8 for _ in range(6)], dst=[[42] * 8 for _ in range(6)])
        for i in [0, 15, 16, 47]:
            data['src'][i // 8][i % 8] = 256
            result = execute(checked, data)
            self.assertEqual(
                (result['result'], result['stores'], result['outputs']['dst']), (1, 0, data['dst'])
            )
            data['src'][i // 8][i % 8] = 0
        self.assertEqual(execute(checked, data)['stores'], 48)
        with self.assertRaises(ValueError):
            lower(checked.spec.law, 'tile', first_group=49)

    def test_auto_counts_axis_width_instead_of_flattened_size(self):
        for size in (2, 3, 4, 5):
            source = ORIGINAL.replace('=3', f'={size}')
            checked = compile_matrix(source, profile='neon', opt=3, strict=True)
            mode = 'serial' if size < 4 else 'tile'
            self.assertEqual(checked.selected.schedule, mode)
            self.assertEqual(checked.selected.source, lower(checked.spec.law, mode))
        forced = compile_matrix(ORIGINAL, profile='neon', schedule='tile', strict=True)
        self.assertEqual(forced.selected.schedule, 'tile')
        self.assertEqual(forced.summary()['decision'], 'explicit')

    def test_refusals_match_before_any_solver_call(self):
        with patch.object(solver_bridge, 'solve', side_effect=AssertionError('unexpected proof')):
            for text, code in negative():
                with self.subTest(case=text[:100], want=code):
                    with self.assertRaises(AidError) as failed:
                        agree(text)
                    self.assertEqual(failed.exception.code, code)
        with self.assertRaises(AidError) as failed:
            specialize(' ' * 65537)
        self.assertEqual(failed.exception.code, 'M09')
        self.assertEqual(rust_spec(' ' * 65537)[1], ('M09', 1, 1))

    def test_independent_serialization_and_row_major_addressing(self):
        spec = agree(ORIGINAL.replace('\n', '\r\n'))
        self.assertEqual(len(spec.cells), 3)
        self.assertEqual(spec.work, 30)
        self.assertEqual([c.value.high for c in spec.cells], [195075] * 3)
        self.assertIn('x@0 w@2 * x@1 w@5 * x@2 w@8 * sum:3', spec.canonical())
        for file in sorted(CASES.glob('*.aid')):
            agree(file.read_text())
        with (
            patch(__package__ + '.agreement.rust_spec', return_value=('other', None)),
            self.assertRaises(Rejected),
        ):
            agree(ORIGINAL)

    def test_shape_and_exclusive_output(self):
        spec = agree(ORIGINAL)
        with self.assertRaisesRegex(Rejected, 'M05'):
            arguments(spec.law, {**DATA, 'y': DATA['x']})
        with self.assertRaisesRegex(Rejected, 'M05'):
            arguments(spec.law, {**DATA, 'y': DATA['w'][1]})
        for bad in ([1, 2], [[1, 2, 3]], [1, -1, 3], [1, True, 3], [1, 2, 1 << 32], [1, 2, 3.0]):
            with self.assertRaises(Rejected):
                arguments(spec.law, {**DATA, 'x': bad})
        with self.assertRaisesRegex(Rejected, 'M03'):
            arguments(spec.law, {**DATA, 'w': list(range(9))})
        with self.assertRaisesRegex(Rejected, 'M05'):
            arguments(spec.law, {**DATA, 'extra': []})
        # A loan may be shared. One object may never be edited twice.
        inputs = dict(a=[42] * 16, dst=[0] * 16)
        inputs['b'] = inputs['a']
        arguments(agree(read('minimum')).law, inputs)
        same = [0] * 3
        with self.assertRaisesRegex(Rejected, 'M05'):
            arguments(
                agree(read('extrema')).law,
                dict(data=[[0] * 4] * 3, smallest=same, largest=same, total=[0] * 3),
            )

    def test_exact_status_and_before_first_write(self):
        for mode in ('serial', 'tile'):
            check = compile_matrix(ORIGINAL, schedule=mode, strict=True, profile='neon')
            self.assertEqual(execute(check, DATA), dict(result=0, stores=3, outputs={'y': [20, 30, 10]}))
            self.assertNotIn('read(y)', check.selected.source)
            hi = {'x': [255] * 3, 'w': [[255] * 3] * 3, 'y': [1, 2, 3]}
            self.assertEqual(execute(check, hi)['outputs']['y'], [195075] * 3)
            for i in range(12):
                bad = [[1] * 3 for _ in range(4)]
                bad[i // 3][i % 3] = 256
                got = execute(check, dict(x=bad[0], w=bad[1:], y=hi['y']))
                self.assertEqual(got, dict(stores=0, result=1, outputs={'y': hi['y']}))

    def test_extrema_transpose_and_failure_priority(self):
        check = compile_matrix(read('transpose'), strict=True)
        a = [[1, 2, 3], [4, 5, (1 << 64) - 1]]
        self.assertEqual(
            execute(check, dict(src=a, dst=[[0, 0] for _ in range(3)]))['outputs']['dst'],
            [[1, 4], [2, 5], [3, (1 << 64) - 1]],
        )
        high = (1 << 62) - 1
        check = compile_matrix(read('extrema'), strict=True)
        args = dict(
            data=[[high] * 4, [0, 1, 1, 2], [9] * 4], largest=[1, 2, 3], smallest=[4, 5, 6], total=[7, 8, 9]
        )
        self.assertEqual(
            execute(check, args)['outputs'],
            dict(smallest=[high, 0, 9], largest=[high, 2, 9], total=[4 * high, 4, 36]),
        )
        args['data'][2][3] = high + 1
        self.assertEqual(
            execute(check, args),
            dict(result=2, stores=0, outputs={k: args[k] for k in ('largest', 'smallest', 'total')}),
        )
        check = compile_matrix(read('elementwise'), profile='neon', strict=True)
        args = dict(a=[256] * 8, b=[0] * 8, dst=[11] * 8)
        self.assertEqual(execute(check, args)['result'], 1)
        args['a'] = [255] * 8
        self.assertEqual(execute(check, args)['result'], 2)
        args['b'] = [255] * 8
        self.assertEqual(execute(check, args)['outputs']['dst'], [256 * 254] * 8)


class ValidationTests(unittest.TestCase):
    def test_minimum_of_products_keeps_exact_status_and_word_claims(self):
        example = read('matmul').replace('sum(k:', 'min(k:')
        check = compile_matrix(example, profile='neon', opt=3, strict=True)
        self.assertIn(solver_bridge.PRODUCT_JOINS, check.baseline.before.script)
        args = dict(
            a=[[i + 1 for i in range(4)] for _ in range(4)],
            b=[[15, 14, 13, 12], [4, 5, 6, 7], [1, 1, 1, 1], [9, 9, 9, 9]],
            product=[[42] * 4 for _ in range(4)],
        )
        self.assertEqual(execute(check, args)['outputs']['product'], [[3] * 4] * 4)
        args['a'][0][3] = 256
        refused = execute(check, args)
        self.assertEqual((refused['result'], refused['stores']), (1, 0))

    def test_inconclusive_aid_frontends_block_base_before_any_emission(self):
        from syntax import Token
        from verification.frontend import InconclusiveRustProof

        for name, method, failure in [
            ('python', 'compile_with_proofs', AidError(Token('guard', 1, 1), 'E74', 'inconclusive')),
            ('rust', 'checked_ir', InconclusiveRustProof('Rust E74: unknown')),
        ]:
            with (
                patch.object(compiler, method, side_effect=failure),
                patch.object(compiler, 'generate') as emit,
                self.assertRaisesRegex(Rejected, 'M13') as error,
            ):
                build(ORIGINAL, profile='neon', opt=3)
            self.assertEqual(error.exception.detail, dict(frontend=name, diagnostic='E74'))
            emit.assert_not_called()

    def test_rust_unknown_requires_a_structured_refusal_without_code(self):
        from verification.frontend import InconclusiveRustProof, checked_ir

        text = lower(specialize(ORIGINAL).law, 'serial')
        module = compile_source(text)
        refused = b'{"code":"E74","message":"unknown"}'
        for out, err, kind in [
            (b'', refused, InconclusiveRustProof),
            (b'partial IR', refused, RuntimeError),
            (b'', b'ordinary E74 text', RuntimeError),
            (b'', b'{"code":"E72"}', RuntimeError),
        ]:
            response = subprocess.CompletedProcess([], 1, out, err)
            with (
                patch('verification.frontend.subprocess.run', return_value=response) as invoke,
                self.assertRaises(RuntimeError) as failed,
            ):
                checked_ir(text, module, True)
            self.assertIs(type(failed.exception), kind)
            invoke.assert_called_once()

    def test_unused_poison_lane_stays_poison_across_integer_arithmetic(self):
        source = (
            'matrix copy<A=1>(x:loan view<u32,A>, y:edit view<u32,A>) ->u32 '
            'uses[read(x),write(y)]{ Math { y[i:A]=x[i]; } return 0; }'
        )
        ir = """define i32 @copy(ptr %p0, ptr %p1) {
entry:
  %x = load i32, ptr %p0, align 4
  %v = insertelement <2 x i32> poison, i32 %x, i64 0
  %a = mul <2 x i32> %v, <i32 1, i32 0>
  %z = extractelement <2 x i32> %a, i64 0
  store i32 %z, ptr %p1, align 4
  ret i32 0
}
"""
        spec = agree(source)
        Interpreter(spec, 'aarch64').check(ir)
        for bad in (
            ir.replace('%a, i64 0', '%a, i64 1'),
            ir.replace('i32 %x, i64 0', 'i32 %x, i64 1'),
            ir.replace('  %z =', '  %f = freeze <2 x i32> %a\n  %z ='),
        ):
            with self.assertRaisesRegex(Rejected, 'poison'):
                Interpreter(spec, 'aarch64').check(bad)

    def test_full_length_reductions_and_one_changed_lane(self):
        for op in ('min', 'max', 'sum'):
            guard = 'guard max(x)<=255 else return 1;' if op == 'sum' else ''
            text = (
                'matrix reduce<In=64,Out=1>(x:loan view<u64,In>,y:edit view<u64,Out>)'
                '->u32 uses[read(x),write(y)] {'
                + guard
                + 'Math { y[i:Out]='
                + op
                + '(k:In,x[k]); } return 0; }'
            )
            checked = compile_matrix(text, profile='neon', opt=3, strict=True)
            data = list(range(64))
            if op != 'sum':
                data[-1] = 0xFFFFFFFFFFFFFFFF
                data[1] = 0x8000000000000000
            want = {'min': min, 'max': max, 'sum': sum}[op](data)
            self.assertEqual(execute(checked, dict(x=data, y=[42]))['outputs']['y'], [want])
            ir = checked.selected.target_ir
            if '@llvm.vector.reduce.umax.' in ir:
                changed = ir.replace('reduce.umax.', 'reduce.umin.')
                with self.assertRaisesRegex(Rejected, 'M12'):
                    Interpreter(checked.spec, 'aarch64').check(changed)

    def test_ordinary_checked_extents_still_allow_transposition(self):
        spec = agree(ORIGINAL)
        text = lower(spec.law, 'serial')
        # Swap actual cell contents in the generated ordinary row, keeping
        # the tests over the same nine words. This permutes the weight matrix.
        import re

        transposed = re.sub(r'w\[([0-8])\]', lambda m: f'w[{(int(m[1]) % 3) * 3 + int(m[1]) // 3}]', text)
        inputs = list(arguments(spec.law, DATA).values())
        ref = compile_source(text)
        impl = compile_source(transposed)
        self.assertEqual(run(ref, 'transform', inputs)['objects']['y'], [20, 30, 10])
        self.assertEqual(run(impl, 'transform', inputs)['objects']['y'], [30, 10, 20])
        with self.assertRaisesRegex(Rejected, 'M12') as failure:
            Interpreter(spec, 'aarch64').check(impl.ir)
        model = failure.exception.detail['witness']
        args = [[int(model[f'{v.name}[{i}]']) for i in range(v.size)] for v in spec.law.views.values()]
        self.assertNotEqual(
            run(ref, 'transform', args)['objects']['y'], run(impl, 'transform', args)['objects']['y']
        )

    def test_stores_and_errors_are_path_sensitive(self):
        spec = agree(ORIGINAL)
        ir = compile_source(lower(spec.law, 'tile')).ir
        store = next(line for line in ir.splitlines() if 'store i32 ' in line)
        for old, new in [
            (store, ''),
            (store, store + '\n' + store),
            ('  ret i32 1', '  store i32 0, ptr %p2, align 4\n  ret i32 1'),
            ('ret i32 1', 'ret i32 10'),
            ('ret i32 0', 'ret i32 1'),
            ('ule i32 %v2, 255', 'ule i32 %v2, 256'),
            ('mul i32', 'add i32'),
        ]:
            self.assertIn(old, ir)
            with self.subTest(edit=new), self.assertRaisesRegex(Rejected, 'M12'):
                Interpreter(spec, 'aarch64').check(ir.replace(old, new, 1))

    def test_unknown_ir_and_invalid_uses_are_refused(self):
        spec = agree(ORIGINAL)
        ir = compile_source(lower(spec.law, 'serial')).ir
        for old, new in [
            ('load i32,', 'load volatile i32,'),
            ('ptr %p0, i64 0', 'ptr %p2, i64 0'),
            ('ptr %p0, i64 0', 'ptr %p0, i64 3'),
            ('ptr %p2, i32 0', 'ptr %p0, i32 0'),
            ('align 4', 'align 16'),
            ('ptr %p0, ptr', 'ptr noalias %p0, ptr'),
            ('ret i32 0', 'br label %entry'),
            ('ret i32 0', '%dead = freeze <2 x i32> poison\n  ret i32 0'),
            ('ret i32 1', 'ret i32 %v53'),
            ('ret i32 0', 'call void @effect()\n  ret i32 0'),
        ]:
            self.assertIn(old, ir)
            with self.subTest(edit=new), self.assertRaisesRegex(Rejected, 'M11'):
                Interpreter(spec, 'aarch64').check(ir.replace(old, new, 1))

    def test_flags_cannot_hide_behind_bitvector_equality(self):
        original = """matrix shift<A=1>(x:loan view<u32,A>, y:edit view<u32,A>)
            ->u32 uses[read(x),write(y)] {
            guard max(x) <= 2147483647 else return 1;
            Math { y[i:A]=x[i]+1; } return 0; }"""
        spec = agree(original)
        ir = compile_source(lower(spec.law, 'serial')).ir
        self.assertIn('add i32', ir)
        Interpreter(spec, 'aarch64').check(ir.replace('add i32', 'add nuw i32'))
        with self.assertRaisesRegex(Rejected, 'unproved local arithmetic'):
            Interpreter(spec, 'aarch64').check(ir.replace('add i32', 'add nsw i32'))
        # A true bound on the success edge cannot license the same flagged
        # operation before the guard. Use its result only after the test.
        bad = ir.replace('add i32', 'add nuw i32')
        addition = next(line for line in bad.splitlines() if 'add nuw i32' in line)
        lines = bad.splitlines()
        lines.remove(addition)
        lines.insert(next(i for i, s in enumerate(lines) if 'icmp ' in s), addition)
        with self.assertRaisesRegex(Rejected, 'path does not establish'):
            Interpreter(spec, 'aarch64').check('\n'.join(lines))

    def test_real_unhandled_intrinsic_uses_only_the_scalar_fallback(self):
        source = read('clear')
        check, files = build(source, profile='neon', opt=3)
        self.assertEqual(check.rejected['code'], 'M11')
        self.assertIn('llvm.memset', check.rejected['reason'])
        self.assertEqual(check.decision, 'verified-baseline')
        self.assertEqual(check.selected.opt, 0)
        self.assertEqual(files['target.ll'], files['baseline-target.ll'])
        self.assertNotIn(b'memset', files['module.s'])
        self.assertEqual(
            execute(check, dict(dst=[123] * 64)), dict(result=0, stores=64, outputs=dict(dst=[0] * 64))
        )
        with tempfile.TemporaryDirectory() as work:
            target = Path(work) / 'strict'
            with self.assertRaisesRegex(Rejected, 'M11'):
                publish(source, target, profile='neon', opt=3, strict=True)
            self.assertFalse(target.exists())

    def test_no_object_on_base_unknown_or_strict_candidate_rejection(self):
        with tempfile.TemporaryDirectory() as work:
            dst = Path(work) / 'build'
            with (
                patch.object(Interpreter, 'check', side_effect=Rejected('M13', 'unknown')),
                patch.object(compiler, 'generate') as emit,
                self.assertRaisesRegex(Rejected, 'M13'),
            ):
                publish(ORIGINAL, dst)
            emit.assert_not_called()
            self.assertFalse(dst.exists())
            call = compiler.attempt
            for code, status in [('M11', 'unsupported'), ('M12', 'different'), ('M13', 'unknown')]:

                def reject(spec, target, schedule, opt, profile, **_):
                    if opt:
                        raise Rejected(code, 'test control')
                    return call(spec, target, schedule, opt, profile)

                with patch.object(compiler, 'attempt', side_effect=reject):
                    with self.assertRaisesRegex(Rejected, code):
                        publish(ORIGINAL, dst, strict=True)
                    self.assertFalse(dst.exists())
                    chosen, files = build(ORIGINAL, profile='neon')
                    self.assertIs(chosen.selected, chosen.baseline)
                    self.assertEqual(chosen.rejected['status'], status)
                    self.assertEqual(files['target.ll'], files['baseline-target.ll'])
                    self.assertNotIn('simd', json.loads(files['report.json']))
                    with self.assertRaisesRegex(Rejected, code):
                        publish(ORIGINAL, dst, profile='neon', require_simd=True)
                    self.assertFalse(dst.exists())

    def test_real_solver_adapter_unknown_is_a_refusal(self):
        spec = agree(ORIGINAL)
        ir = compile_source(lower(spec.law, 'serial')).ir
        with (
            patch.object(solver_bridge, 'solve', side_effect=solver_bridge.Unknown(0, 'timeout')),
            self.assertRaisesRegex(Rejected, 'M13') as error,
        ):
            Interpreter(spec, 'aarch64').check(ir)
        self.assertNotIn('witness', error.exception.detail)

    def test_packaging_reproducibility_and_artifact_gate(self):
        args = dict(profile='neon', opt=3, strict=True, require_simd=True)
        a, files = build(read('matmul'), **args)
        _, again = build(read('matmul'), **args)
        self.assertEqual(files, again)
        self.assertGreater(a.selected.vector_ops, 0)
        vectorization = json.loads(files['matrix.json'])['vectorization']
        self.assertEqual(vectorization['math_ir_operations'], a.selected.vector_ops)
        self.assertEqual(vectorization['object_status'], 'packed')
        self.assertTrue(vectorization['math_and_object'])
        self.assertIn('target_feature = "neon"', files['binding.rs'].decode())
        self.assertIn('target_os = "linux"', files['binding.rs'].decode())
        self.assertIn('target_endian = "little"', files['binding.rs'].decode())
        self.assertIn('target_pointer_width = "64"', files['binding.rs'].decode())
        for which in ('baseline', 'selected'):
            for stage in ('raw', 'target'):
                query = files[f'{which}-{stage}.smt2']
                self.assertIn(b'(set-logic QF_BV)', query)
                self.assertIn(b'(set-option :timeout 5000)', query)
                self.assertNotIn(b'forall', query)
                reply = subprocess.check_output(['z3', '-in', '-smt2'], input=query, timeout=60)
                self.assertEqual(reply.split(), [b'unsat'] * query.count(b'(check-sat'))
        with tempfile.TemporaryDirectory() as work:
            dst = Path(work) / 'build'
            emit = compiler.generate

            def swap(*args, **kwargs):
                data, meta = emit(*args, **kwargs)
                data['target.ll'] += b' '
                return data, meta

            with (
                patch.object(compiler, 'generate', side_effect=swap),
                self.assertRaisesRegex(Rejected, 'M10'),
            ):
                publish(ORIGINAL, dst)
            self.assertFalse(dst.exists())
        with self.assertRaisesRegex(Rejected, 'M11'):
            build(ORIGINAL, **args)

    def test_cli_and_syntax_isolation(self):
        with self.assertRaises(AidError):
            compile_source(ORIGINAL)
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / 'source.aid'
            path.write_text(ORIGINAL.replace('w[s,d]', 'w[d,s]'))
            cli = [sys.executable, '-B', '-m', __package__]
            res = subprocess.run(
                [*cli, 'check', path, '--diagnostic-format=json'], capture_output=True, timeout=30
            )
            self.assertEqual(res.returncode, 1)
            error = json.loads(res.stderr)
            self.assertEqual((error['code'], error['line'], error['column']), ('M04', 10, 40))
            res = subprocess.check_output(
                [*cli, 'run', CASES / 'transform.aid', '--input', CASES / 'transform.json'], timeout=60
            )
            self.assertEqual(json.loads(res)['outputs']['y'], [20, 30, 10])
