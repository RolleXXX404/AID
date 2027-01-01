"""A symbolic family can have several counterexamples to the same claim."""

from unittest import TestCase
from unittest.mock import patch

from check import compile_source
from postcheck import group_claims
from proof_profile import Session
import solver_bridge as solver
from syntax import AidError

AMBIGUOUS = """proc f(x:u32)->u32 uses[]
    ensures [result==x, x==result, all j in 0..8 limit 8 {j<1}]{return x;}"""


class SymbolicWitness(TestCase):
    def test_isolated_witness_is_independent_of_prior_checks(self):
        examples = []
        for width in range(1, 9):
            with (
                group_claims(width),
                patch('solver_bridge.replay_claim', wraps=solver.replay_claim) as confirm,
                self.assertRaises(AidError) as err,
            ):
                compile_source(AMBIGUOUS)
            self.assertEqual(err.exception.code, 'E72')
            self.assertEqual(confirm.call_count, 1)
            program, index, names = confirm.call_args.args
            self.assertEqual(index, 2)
            witness = err.exception.counterexample
            self.assertEqual(witness['condition'], 3)
            self.assertEqual(witness['cause'], 'false')
            self.assertEqual(witness['family']['binder'], 'j')
            j = witness['family']['index']
            self.assertIn(j, range(1, 8))
            confirmed = solver.replay_claim(program + f'(assert (= ordinal (_ bv{j} 32)))\n', index, names)
            self.assertEqual(confirmed[1]['ordinal'], j)
            self.assertEqual(confirmed[1]['member2'], 1)
            self.assertIsNone(
                solver.replay_claim(program + '(assert (= ordinal #x00000000))\n', index, names)
            )
            examples.append(witness)
        self.assertTrue(all(entry == examples[0] for entry in examples))

    def test_success_and_already_isolated_rejections_have_no_extra_check(self):
        with patch('solver_bridge.replay_claim') as confirm:
            for width in (1, 8):
                with group_claims(width):
                    compile_source(AMBIGUOUS.replace('j<1', 'j<8'))
                    with self.assertRaisesRegex(AidError, 'E72'):
                        compile_source(AMBIGUOUS.replace('result==x, x==result, ', ''))
                    with self.assertRaisesRegex(AidError, 'E72'):
                        compile_source(AMBIGUOUS.replace(' limit 8', ''))
            confirm.assert_not_called()

    def test_unknown_during_confirmation_never_accepts_or_caches(self):
        with Session() as session, group_claims(8):
            with (
                patch('solver_bridge.replay_claim', side_effect=solver.Unknown(2, 'timeout')) as confirm,
                self.assertRaises(AidError) as err,
            ):
                compile_source(AMBIGUOUS)
            self.assertEqual(confirm.call_count, 1)
            self.assertFalse(session.records)
            exc = err.exception
            self.assertEqual(exc.code, 'E74')
            self.assertEqual(exc.proof['query'], 1)
            self.assertEqual(exc.proof['condition'], 3)
            self.assertTrue(exc.proof['refinement'])
            self.assertEqual(exc.unproved_queries.count('(check-sat'), 1)
            self.assertIn('(assert (not claim2))', exc.unproved_queries)
            self.assertFalse(getattr(exc, 'counterexample', None))
            with (
                patch('solver_bridge.solve_grouped', side_effect=solver.Unknown(0)),
                patch('solver_bridge.replay_claim') as confirm,
                self.assertRaisesRegex(AidError, 'E74'),
            ):
                compile_source(AMBIGUOUS)
            confirm.assert_not_called()

    def test_a_missing_different_or_malformed_model_is_not_a_proof(self):
        actual = solver.replay_claim
        for edit in ('unsat', 'position', 'ordinal', 'member', 'coverage', 'site', 'missing'):

            def invalid(program, index, names):
                if edit == 'unsat':
                    return None
                _, values = actual(program, index, names)
                if edit == 'position':
                    return 0, values
                if edit == 'missing':
                    del values['ordinal']
                else:
                    key, value = {
                        'ordinal': ('ordinal', 2**32),
                        'member': ('member2', 2),
                        'coverage': ('coverage', 0),
                        'site': ('site', 4000),
                    }[edit]
                    values[key] = value
                return index, values

            with (
                self.subTest(edit=edit),
                patch('solver_bridge.replay_claim', side_effect=invalid),
                self.assertRaises(AidError) as err,
            ):
                compile_source(AMBIGUOUS)
            self.assertEqual(err.exception.code, 'E74')
            self.assertFalse(getattr(err.exception, 'counterexample', None))
