"""Pointwise induction with strict IEEE arithmetic and complete counterexample search."""

from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from check import compile_source, compile_with_proofs
import floatmath as fm
import floatproof as fp
from model import run
from mutation_model import arguments
from postcheck import group_claims
import solver_bridge as solver
from syntax import AidError
from test_unknown_profile import snapshot
import unknown_profile


BASE = (Path(__file__).resolve().parents[1] / 'examples/arithmetic/accumulate.aid').read_text('ascii')
BOTH_NAN = '|| (is_nan(y[j]) && is_nan(old(y[j]) + weight * x[j]))'
ROOT = """workspace W{x:buffer<double,1>;}
internal proc put(w:edit W,k:double)->u32 uses[fp,read(w),write(w)]
    requires[k==4.0] ensures[result==0,w.x[0]==8.0]{
    w.x[0]=sqrt(k)*k; return 0;
}"""
ORDER = """workspace W{x:buffer<double,1>;}
proc classify(w:loan W,n:double)->u32 uses[fp,read(w)]
    ensures[is_nan(n)||is_nan(w.x[0])=>result==3,
      w.x[0]<n=>result==1, w.x[0]>n=>result==2, w.x[0]==n=>result==0]{
    let a=w.x[0];
    if a<n {return 1;} if a>n {return 2;} if a==n {return 0;} return 3;
}"""


GUARDED = """proc finite_prefix(x:loan buffer<double,8>,y:edit buffer<double,8>,weight:double)->u32
uses [fp,read(x),read(y),write(y)] ensures [result <= 1] {
    for k in 0..4 invariant [k<=4] {
        let v = y[k] + weight*x[k];
        guard is_finite(v) else return 1;
        y[k] = v;
    }
    for k in 0..4 invariant [k<=4] {
        let j = 4+k;
        let v = y[j] + weight*x[j];
        guard is_finite(v) else return 1;
        y[j] = v;
    }
    return 0;
}"""


def cases():
    for width in (32, 64):
        src = BASE.replace('f32', f'f{width}')
        yield src, 'OK'
        yield src.replace('x[i];', 'x[0];'), 'E88'
        yield src.replace(BOTH_NAN, ''), 'E88'
        yield src.replace('weight * x[i]', 'weight - x[i]'), 'E88'
        root = ROOT.replace('double', f'f{width}')
        yield root, 'OK'
        yield root.replace('sqrt(k)*k', 'sqrt(k)+k'), 'E72'
        yield root.replace('k==4.0', 'k==4.0,k==0.0'), 'E75'
        order = ORDER.replace('double', f'f{width}')
        yield order, 'OK'
        yield order.replace('a<n', 'a<=n'), 'E72'
        yield order.replace('return 3', 'return 0'), 'E72'
        guarded = GUARDED.replace('double', f'f{width}')
        yield guarded, 'OK'
        yield guarded.replace('result <= 1', 'result == 0'), 'E72'
        yield guarded.replace('result <= 1', 'result == 1'), 'E72'


class PointwiseTests(unittest.TestCase):
    def test_scalar_quotient_search_covers_inputs_outside_every_hint(self):
        for w in (32, 64):
            ctx = SimpleNamespace(
                lines=[],
                inputs={'p0'},
                float_names={'p0': w},
                fp_equalities=[],
                quotients={'first': (w, 'p0', 'b'), 'second': (w, 'b', 'p0')},
            )
            one = f'(_ bv{fm.pack(1, w)} {w})'
            fp.literal_case(ctx, one, 'p0')
            fp.literal_case(ctx, 'p0', one)
            self.assertEqual(ctx.fp_equalities, [f'(= p0 {one})'])
            fp.scalar_quotients(ctx)
            marker, split = ctx.lines
            query = [
                '(set-logic QF_FPBV)',
                f'(set-option :timeout {solver.TIMEOUT_MS})',
                f'(declare-const p0 (_ BitVec {w}))',
                marker,
                f'(define-fun claim0 () Bool {split.removeprefix("(assert ").removesuffix(")")})',
            ]
            self.assertIsNone(solver.solve('\n'.join(query) + '\n', 1, ['p0']))
            other = fm.pack(-0.75, w)
            query.extend([split, f'(define-fun claim1 () Bool (not (= p0 (_ bv{other} {w}))))'])
            self.assertEqual(solver.solve('\n'.join(query) + '\n', 2, ['p0']), (1, {'p0': other}))

    def test_numeric_guards_with_counter_invariants(self):
        for w in (32, 64):
            source = GUARDED.replace('double', f'f{w}')
            m, (proof,) = compile_with_proofs(source)
            self.assertIn('; aid: guarded FP loop', proof.query)
            for result in (0, 1):
                with self.assertRaises(AidError) as err:
                    compile_source(source.replace('result <= 1', f'result == {result}'))
                self.assertEqual(err.exception.code, 'E72')
                witness = err.exception.counterexample
                args = arguments(m.procs['finite_prefix'], witness['inputs'], {})
                self.assertEqual(run(m, 'finite_prefix', args)['result'], 1 - result)

    def test_strict_order_for_arbitrary_ieee_words(self):
        for w in (32, 64):
            query = [
                '(set-logic QF_FPBV)',
                f'(set-option :timeout {solver.TIMEOUT_MS})',
                f'(declare-const x (_ BitVec {w}))',
                f'(declare-const y (_ BitVec {w}))',
            ]
            for i, op in enumerate(('<', '<=', '>', '>=')):
                calculated = fp.ordered_words(op, 'x', 'y', w)
                expected = fp.term(op, w, 'x', 'y')
                query.append(f'(define-fun claim{i} () Bool (= {calculated} {expected}))')
            self.assertIsNone(solver.solve('\n'.join(query) + '\n', 4, ['x', 'y']))

    def test_premises_preserve_every_counterexample_in_each_group(self):
        lines = [
            '(set-logic QF_BV)',
            f'(set-option :timeout {solver.TIMEOUT_MS})',
            '(declare-const p (_ BitVec 32))',
            '(assert (bvult p (_ bv32 32)))',
            '(check-sat)',
        ]
        original = lines.copy()
        lines += [f'(declare-const {key} Bool)' for key in ('x', 'y', 'a', 'b')]
        lines += [
            '(assert x)',
            '(define-fun claim0 () Bool a)',
            '(assert y)',
            '(define-fun claim1 () Bool b)',
        ]
        fp.scope_premises(lines, len(original), 2)
        self.assertEqual(lines[: len(original)], original)
        for i, (new, prior) in enumerate(
            [('claim0', 'a'), ('claim1', 'b'), ('(and claim0 claim1)', '(and a b)')], 2
        ):
            lines.append(f'(define-fun claim{i} () Bool (= (not {new}) (and x y (not {prior}))))')
        self.assertIsNone(solver.solve_span('\n'.join(lines) + '\n', 2, 5, ['p']))
        for invalid in [('(assert p',), ('(assert true)', '(define-fun claim8 () Bool true)')]:
            with self.assertRaises(ValueError):
                fp.scope_premises(list(invalid), 0, 1)

    def test_entry_checks_and_false_root_claim(self):
        text = ROOT
        for group in (1, 8):
            with group_claims(group):
                proof = compile_with_proofs(text)[1][0]
                self.assertLess(
                    proof.query.index('(check-sat)'), proof.query.index('; aid: scoped premises')
                )
                for replacement, code in [
                    (text.replace('k==4.0', 'k==4.0,k==0.0'), 'E75'),
                    (text.replace('sqrt(k)*k', 'sqrt(k)+k'), 'E72'),
                ]:
                    with self.assertRaises(AidError) as err:
                        compile_source(replacement)
                    self.assertEqual(err.exception.code, code)

    def test_scoped_unknown_keeps_entry_and_query_index(self):
        data = snapshot(ROOT, index=1, group=1)
        info, body, command, _ = unknown_profile.context(data)
        self.assertIn('; aid: scoped premises', body)
        self.assertEqual(info['query'], 3)
        self.assertEqual(info['claims'], [2])
        self.assertEqual(command, solver.FP_POINT_CHECK)

    def test_incomplete_premises_never_reach_the_solver(self):
        with (
            patch('floatproof.scope_premises', side_effect=ValueError('bad premise')),
            patch('solver_bridge.solve') as solve,
            self.assertRaises(AidError) as err,
        ):
            compile_source(ROOT)
        self.assertEqual(err.exception.code, 'E74')
        solve.assert_not_called()

    def test_signed_zeros_infinities_and_nan_in_ordered_conditions(self):
        for width in (32, 64):
            m = compile_source(ORDER.replace('double', f'f{width}'))
            for x, y, result in [
                (-0.0, +0.0, 0),
                (+0.0, -0.0, 0),
                ('inf', 'inf', 0),
                ('-inf', 'inf', 1),
                ('nan', 2, 3),
                (1, 'nan', 3),
                (-1, -2, 2),
            ]:
                self.assertEqual(run(m, 'classify', [{'x': [x]}, y])['result'], result)

    def test_strict_finiteness_of_all_bit_patterns(self):
        for w in (32, 64):
            query = [
                '(set-logic QF_FPBV)',
                f'(set-option :timeout {solver.TIMEOUT_MS})',
                f'(declare-const x (_ BitVec {w}))',
                f'(define-fun claim0 () Bool (= {fp.finite_word("x", w)} {fp.term("is_finite", w, "x")}))',
            ]
            self.assertIsNone(solver.solve('\n'.join(query) + '\n', 1, ['x']))

    def test_exact_ieee_predicates_and_exhaustive_split(self):
        for w in (32, 64):
            ctx = SimpleNamespace(lines=[], inputs={'p0', 'buf1'}, float_names={'p0': w, 'buf1': w})
            point = fp.Pointwise()
            point.seed = point.initial_words(ctx)
            point.partition(ctx)
            (split,) = ctx.lines
            query = [
                '(set-logic QF_FPBV)',
                f'(set-option :timeout {solver.TIMEOUT_MS})',
                *(f'(declare-const {key} (_ BitVec {w}))' for key in sorted(ctx.inputs)),
                f'(define-fun claim0 () Bool {split.removeprefix("(assert ").removesuffix(")")})',
                f'(define-fun claim1 () Bool (= {fp.nan_word("p0", w)} {fp.term("is_nan", w, "p0")}))',
                f'(define-fun claim2 () Bool (= {fp.equal_words("p0", "buf1", w)} {fp.term("==", w, "p0", "buf1")}))',
            ]
            self.assertIsNone(solver.solve('\n'.join(query) + '\n', 3, ['p0', 'buf1']))
            # The only violating pair lies outside all three preferred cases.
            guard = f'(and (= p0 (_ bv{fm.pack(0.25, w)} {w})) (= buf1 (_ bv{fm.pack(1, w)} {w})))'
            query += [split, '; aid: fp pointwise', f'(define-fun claim3 () Bool (not {guard}))']
            i, values = solver.solve('\n'.join(query) + '\n', 4, ['p0', 'buf1'])
            self.assertEqual((i, values), (3, {'p0': fm.pack(0.25, w), 'buf1': fm.pack(1, w)}))

    def test_exact_equations_and_limiting_congruences(self):
        ctx = SimpleNamespace(lines=[], inputs=set(), float_names={})
        terms = fp.Pointwise()
        k = terms.emit(ctx, '-', 32, 'a', 'b')
        self.assertEqual(terms.emit(ctx, '-', 32, 'a', 'b'), k)
        self.assertNotEqual(terms.emit(ctx, '-', 32, 'b', 'a'), k)
        self.assertNotEqual(terms.emit(ctx, '+', 32, 'a', 'b'), k)
        self.assertNotEqual(terms.emit(ctx, '-', 64, 'x', 'y'), k)
        self.assertEqual(
            [s for s in ctx.lines if s.startswith('(assert (=>')],
            ['(assert (=> (and (= b a) (= a b)) (= rounded1 rounded0)))'],
        )
        while len(terms.known) < terms.LIMIT:
            terms.emit(ctx, '*', 32, 'x', f'y{len(terms.known)}')
        self.assertEqual(terms.emit(ctx, '+', 64, 'x', 'y'), fp.term('+', 64, 'x', 'y'))
        self.assertEqual(sum(s.startswith('(assert (= rounded') for s in ctx.lines), terms.LIMIT)

    def test_direct_and_grouped(self):
        for width in (32, 64):
            text = BASE.replace('f32', f'f{width}')
            _, (proof,) = compile_with_proofs(text)
            self.assertEqual(proof.query.count(solver.FP_POINT_CHECK), 8)
            self.assertEqual(proof.query.count('(fp.mul RNE '), 2)
            self.assertEqual(proof.query.count('(fp.add RNE '), 2)
            self.assertNotIn('; aid: scoped premises', proof.query)
            self.assertEqual(proof.query.count('(assert (=> (and (= '), 2)
            with group_claims(8), self.assertRaises(AidError) as caught:
                compile_source(text.replace('weight * x[i]', 'weight + x[i]'))
            self.assertEqual(caught.exception.code, 'E88')
            ce = caught.exception.counterexample
            self.assertEqual((ce['phase'], ce['cause'], ce['condition']), ('invariant_step', 'false', 2))
            self.assertEqual(ce['family'], {'binder': 'j', 'index': int(ce['iteration'])})

    def test_unsampled_weight_has_concrete_witness(self):
        text = BASE.replace('count > 192 =>', 'weight != 0.25, count > 192 =>')
        original = compile_source(BASE)
        for size in (1, 8):
            with group_claims(size), self.assertRaises(AidError) as err:
                compile_source(text)
            self.assertEqual(err.exception.code, 'E72')
            ce = err.exception.counterexample
            self.assertEqual((ce['cause'], ce['condition']), ('false', 1))
            self.assertEqual(int(ce['inputs']['weight'], 16), fm.pack(0.25, 32))
            arg = arguments(original.procs['accumulate'], ce['inputs'], {})
            self.assertEqual(run(original, 'accumulate', arg)['result'], int(ce['result']))

    def test_no_retry_after_unknown(self):
        with patch('solver_bridge.solve', side_effect=solver.Unknown(3, 'budget')) as solve:
            with self.assertRaises(AidError) as err:
                compile_source(BASE)
        solve.assert_called_once()
        self.assertEqual(err.exception.code, 'E74')
        diagnostic = snapshot(BASE, index=3, group=1)
        self.assertEqual(unknown_profile.context(diagnostic)[2], solver.FP_POINT_CHECK)
        ordinary = compile_with_proofs(
            'proc f(x:f32)->f32 uses[fp] ensures[is_nan(x) || result == x] {return x;}'
        )[1][0]
        self.assertNotIn('fp pointwise', ordinary.query)
        self.assertIn(solver.FP_CHECK, ordinary.query)
