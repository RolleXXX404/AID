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


def cases():
    for width in (32, 64):
        src = BASE.replace('f32', f'f{width}')
        yield src, 'OK'
        yield src.replace('x[i];', 'x[0];'), 'E88'
        yield src.replace(BOTH_NAN, ''), 'E88'
        yield src.replace('weight * x[i]', 'weight - x[i]'), 'E88'


class PointwiseTests(unittest.TestCase):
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
            self.assertEqual(proof.query.count('(assert (=> (and (= '), 2)
            with group_claims(8), self.assertRaises(AidError) as caught:
                compile_source(text.replace('weight * x[i]', 'weight + x[i]'))
            self.assertEqual(caught.exception.code, 'E88')
            ce = caught.exception.counterexample
            self.assertEqual((ce['phase'], ce['cause'], ce['condition']), ('invariant_step', 'false', 2))
            self.assertEqual(ce['family'], {'binder': 'j', 'index': int(ce['iteration'])})

    def test_unsampled_weight_has_concrete_witness(self):
        text = BASE.replace('count > 192 =>', 'weight != 0.25, count > 192 =>')
        with self.assertRaises(AidError) as err:
            compile_source(text)
        self.assertEqual(err.exception.code, 'E72')
        ce = err.exception.counterexample
        self.assertEqual((ce['cause'], ce['condition']), ('false', 1))
        self.assertEqual(int(ce['inputs']['weight'], 16), fm.pack(0.25, 32))
        original = compile_source(BASE)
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
