"""Modular floating-point counterexamples, selected input patterns and their complement."""

from types import SimpleNamespace
import unittest
from unittest.mock import patch

from check import compile_source, compile_with_proofs
import floatmath as fm
import floatproof as fp
from model import run
from postcheck import group_claims
import solver_bridge as solver
from syntax import AidError
from test_fp_addresses import KERNEL
from test_unknown_profile import snapshot
import unknown_profile

GUARDED = KERNEL.replace(
    'ensures [result==0,',
    """ensures [
        !is_finite(weight) => result==1 && unwritten(y),
        is_nan(weight) => result==1, is_finite(weight) => result==0,
        result==0 => """,
).replace(
    'for i in',
    """if is_nan(weight) {return 1;}
        guard is_finite(weight) else return 1;
        for i in""",
)

PROGRAM = """workspace W {
    a:loan buffer<Real,4>;
    b:loan buffer<Real,4>;
    dst:buffer<Real,4>;
}

fn gain(a:loan buffer<Real,4>)->Real uses[fp,read(a)]
    ensures[result==a[0] || (is_nan(result) && is_nan(a[0]))] = a[0];

internal proc scale(a:loan buffer<Real,4>, b:loan buffer<Real,4>,
                    d:edit buffer<Real,4>, k:Real)->u32
    uses[fp,read(a),read(b),read(d),write(d)]
    ensures[result==0, all j in 0..4 limit 4 {
        d[j]==a[j]+k*b[j] || (is_nan(d[j]) && is_nan(a[j]+k*b[j]))
    }] {
    for i in 0..4 invariant[all j in 0..i {
        d[j]==a[j]+k*b[j] || (is_nan(d[j]) && is_nan(a[j]+k*b[j]))
    }] {
        d[i]=a[i]+k*b[i];
    }
    return 0;
}

proc apply(w:edit W)->u32 uses[fp,read(w),write(w)]
    ensures[
        result!=0 => unwritten(w),
        result==0 => all j in 0..4 limit 4 {
            w.dst[j]==w.a[j]+w.a[0]*w.b[j]
            || (is_nan(w.dst[j]) && is_nan(w.a[j]+w.a[0]*w.b[j]))
        }
    ] {
    let k=gain(&w.a);
    guard k>0.0 else return 1;
    return scale(&w.a,&w.b,&mut w.dst,k);
}"""


def edits(text):
    yield text.replace('w.dst,k);', 'w.dst,-k);'), 2
    yield text.replace('scale(&w.a,&w.b', 'scale(&w.b,&w.b'), 2
    yield text.replace('guard k>0.0', 'w.dst[0]=0.0;guard k>0.0'), 1


def cases():
    for w in (32, 64):
        text = f'use f{w} as Real;\n' + PROGRAM
        yield text, 'OK'
        for change, _ in edits(text):
            yield change, 'E72'
        guarded = f'use f{w} as Real;\n' + GUARDED
        yield guarded, 'OK'
        yield guarded.replace('if is_nan(weight) {return 1;}', 'if is_nan(weight) {return 0;}'), 'E72'
    yield 'fn hide()->u32=1; proc test()->u32 uses[] ensures[result==1]{return hide();}', 'E72'


class SummaryTests(unittest.TestCase):
    def test_group_only_exposes_existing_premises(self):
        prefix = (
            '(set-logic QF_BV)\n(set-option :timeout 5000)\n; aid: scoped premises\n'
            '(define-fun premises () Bool false)\n(declare-const x (_ BitVec 32))\n'
            '(define-fun claim0 () Bool (=> premises false))\n'
        )
        partial = prefix + '(define-fun claim1 () Bool false)\n'
        guarded = prefix + '(define-fun claim1 () Bool (=> premises false))\n'
        indented = prefix + '  (define-fun claim1 () Bool false)\n'
        self.assertFalse(solver.shared_premises(partial, 2))
        self.assertFalse(solver.shared_premises(indented, 2))
        self.assertEqual(solver.solve_grouped(indented, 2, ['x'], 8, 0), (0, None))
        self.assertTrue(solver.shared_premises(guarded, 2))
        self.assertEqual(solver.solve_grouped(partial, 2, ['x'], 8, 0), (0, None))
        self.assertIsNone(solver.solve_grouped(guarded, 2, ['x'], 8, 0))
        self.assertEqual(solver.selector(2, 3, shared=True), 'claim2')
        # Equivalence for arbitrary H, x and y, including inactive guards.
        query = prefix.split('(define-fun premises')[0] + (
            '(declare-const premises Bool)\n(declare-const x (_ BitVec 32))\n'
            '(declare-const a Bool)\n(declare-const b Bool)\n'
            '(define-fun claim0 () Bool (=> premises a))\n'
            '(define-fun claim1 () Bool (=> premises b))\n'
            f'(define-fun claim2 () Bool (= {solver.selector(0, 2)} {solver.selector(0, 2, shared=True)}))\n'
        )
        self.assertIsNone(solver.solve_span(query, 2, 3, ['x']))

    def test_archived_group_and_current_group_keep_their_own_selector(self):
        text = 'use f32 as Real;\n' + GUARDED
        data = snapshot(text, index=4, group=8)
        current = solver.selector(4, 8, shared=True)
        previous = solver.selector(4, 8)
        self.assertIn(current.encode(), data)
        archived = data.replace(current.encode(), previous.encode()).replace(
            solver.FP_POINT_CHECK.encode(), solver.LEGACY_POINT_CHECK.encode()
        )
        for raw, sel in [(data, current), (archived, previous)]:
            with patch('unknown_profile.measure', return_value={}) as measured:
                report = unknown_profile.profile(raw)
            self.assertFalse(report['authorizes_build'])
            self.assertIn('(assert (not ' + sel + '))', measured.call_args_list[0].args[0])

    def test_classifier_same_word_before_loop_and_in_contract(self):
        for w in (32, 64):
            with group_claims(8):
                _, (proof,) = compile_with_proofs(f'use f{w} as Real;\n' + GUARDED)
                self.assertGreaterEqual(proof.query.count(fp.finite_word('p3', w)), 3)
                self.assertGreaterEqual(proof.query.count(fp.nan_word('p3', w)), 2)
                self.assertNotIn('(fp.isInfinite ', proof.query)
                self.assertEqual(proof.query.count('(check-sat'), 6)

    def test_examples(self):
        for text, code in cases():
            with self.subTest(text=text):
                try:
                    compile_source(text)
                except AidError as ex:
                    self.assertEqual(ex.code, code, str(ex))
                else:
                    self.assertEqual(code, 'OK')

    def test_no_conclusion_from_an_unconstrained_return(self):
        text = list(cases())[-1][0]
        with self.assertRaises(AidError) as err:
            compile_source(text)
        self.assertIn('modular call model', err.exception.message)
        self.assertTrue(err.exception.counterexample['modular'])
        self.assertNotEqual(err.exception.counterexample['result'], '1')
        # The helper really returns one; no incorrect execution is claimed.
        m = compile_source(text.replace('ensures[result==1]', ''))
        self.assertEqual(run(m, 'test', [])['result'], 1)

    def test_sign_plane_and_write_witnesses(self):
        for w in (32, 64):
            text = f'use f{w} as Real;\n' + PROGRAM
            for group in (1, 8):
                with group_claims(group):
                    with self.subTest(w=w, group=group):
                        module, proofs = compile_with_proofs(text)
                        self.assertEqual(len(proofs), 3)
                        inputs = {'a': [1] * 4, 'b': [2] * 4, 'dst': [3] * 4}
                        out = run(module, 'apply', [inputs])
                        self.assertEqual(out['objects']['w']['dst'], [3.0] * 4)
                        for change, number in edits(text):
                            with self.assertRaises(AidError) as err:
                                compile_source(change)
                            self.assertEqual(err.exception.code, 'E72')
                            self.assertIn('modular call model', err.exception.message)
                            model = err.exception.counterexample
                            self.assertTrue(model['modular'])
                            self.assertEqual(model['condition'], number)
                            self.assertEqual(model['cause'], 'false')

    def test_split_cannot_exclude_a_model_or_pin_intermediate_state(self):
        for w in (32, 64):
            ctx = SimpleNamespace(
                inputs={'m0_1', 'c1', 'buf2', 'cbuf3', 'ordinal', 'c2_out0_0'},
                float_names={k: w for k in ('m0_1', 'c1', 'buf2', 'cbuf3', 'c2_out0_0')},
                buffers=SimpleNamespace(offsets={'addr_buf2': ('plane', None, 0)}),
                params={'plane': (3, None)},
                lines=[],
            )
            p = fp.Pointwise()
            p.known['ignored'] = 'rounded0'
            parts = p.call_cases(ctx)
            self.assertEqual(len(parts), 2)
            fp.split_cases(ctx, parts)
            (split,) = ctx.lines
            self.assertNotIn('cbuf3', split)
            self.assertNotIn('c2_out', split)
            query = [
                '(set-logic QF_FPBV)',
                f'(set-option :timeout {solver.TIMEOUT_MS})',
                '(declare-const ordinal (_ BitVec 32))',
                *(f'(declare-const {key} (_ BitVec {w}))' for key in sorted(ctx.float_names)),
                f'(define-fun claim0 () Bool {split.removeprefix("(assert ").removesuffix(")")})',
            ]
            self.assertIsNone(solver.solve('\n'.join(query) + '\n', 1, ['ordinal']))
            x = fm.pack(-3.25, w)
            bad = f'(and (= ordinal (_ bv9 32)) (= c1 (_ bv{x} {w})))'
            query.extend([split, '; aid: fp pointwise', f'(define-fun claim1 () Bool (not {bad}))'])
            self.assertEqual(
                solver.solve('\n'.join(query) + '\n', 2, ['ordinal', 'c1']), (1, {'ordinal': 9, 'c1': x})
            )

    def test_budget_is_not_retried(self):
        text = 'use f64 as Real;\n' + PROGRAM
        original = solver.solve
        runs = []

        def stop(program, *args, **kwargs):
            if '(_ bv0 32)' in program and '(declare-const c1 (_ BitVec 64))' in program:
                runs.append(program)
                raise solver.Unknown(0, 'budget')
            return original(program, *args, **kwargs)

        with patch('solver_bridge.solve', side_effect=stop), self.assertRaises(AidError) as err:
            compile_source(text)
        self.assertEqual(err.exception.code, 'E74')
        self.assertEqual(len(runs), 1)
