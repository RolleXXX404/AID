"""Version 1 replay validates historical bytes and reissues the bounded query."""

from copy import deepcopy
from hashlib import sha256
import unittest
from unittest.mock import patch

from mutation_model import Inconclusive
from semantic_verify import analyze, replay
import solver_bridge


ORDER = """proc f(a:signal<u32>, b:signal<u32>)->u32 uses[acquire(a),acquire(b)]
 ensures [before(a,0,b,0)] {let x=acquire(a); let y=acquire(b); return x ^ y;}"""


class ArchiveTests(unittest.TestCase):
    def test_dense_scalar_join_rechecks_prior_strategy_before_accepting_stamp(self):
        from test_claim_strategy import spread

        source = spread().replace('ensures[', 'ensures[result==1=>x>0,')
        plan = dict(
            format='aid.mutation-plan', version=1, procedure='f',
            cases=[dict(id='first', operator='invert', change=['guard x!=0 else', 'guard x==0 else'])],
        )
        with patch.object(solver_bridge, 'check_command', return_value=solver_bridge.CONTEXT_CHECK):
            report = analyze(source, plan=plan)
        self.assertEqual(report['counts']['contract_rejected'], 1)
        self.assertEqual(report['counts']['UNKNOWN'], 0)
        original = deepcopy(report)
        with patch.object(solver_bridge, 'replay_claim', wraps=solver_bridge.replay_claim) as issued:
            result = replay(report, 'first')
        self.assertTrue(result['verified'])
        self.assertEqual(report, original)
        program = issued.call_args_list[-1].args[0]
        self.assertEqual(solver_bridge.check_command(program), solver_bridge.FLAT_CHECK)
        prior = report['mutations'][0]['counterexamples']['python']['recheck']
        self.assertNotEqual(prior['sha256'], result['current_rechecks']['python']['sha256'])
        prior['sha256'] = '0' * 64
        with self.assertRaises(Inconclusive):
            replay(report, 'first')

    def test_pre_indexing_lookup_is_reproduced_only_for_the_recorded_words(self):
        src = """proc f(a:signal<u32>, b:signal<u32>, s:signal<u32>)->u32
          uses[acquire(a),acquire(b),acquire(s)]
          ensures [before(a,0,b,0), observed(s,7)<=0xffffffff] {
           let x=acquire(a); let y=acquire(b);
           for i in 0..8 { let n=acquire(s); }
           return x^y;
        }"""
        previous = '(check-sat-using (then ctx-simplify solve-eqs qfbv))'
        with (
            patch('postcheck.MIN_PREFIX', 100),
            patch('solver_bridge.check_command', return_value=previous),
        ):
            report = analyze(src, operators=['acquire_swap'])
        self.assertEqual(report['counts']['contract_rejected'], 1)
        m = report['mutations'][0]
        result = replay(report, m['id'])
        self.assertTrue(result['verified'])
        old = m['counterexamples']['python']['recheck']
        self.assertLess(result['current_rechecks']['python']['bytes'], old['bytes'])
        with patch('mutation_model._ArchiveScan.program', return_value=''):
            with self.assertRaises(Inconclusive):
                replay(report, m['id'])
        old['sha256'] = '0' * 64
        with self.assertRaises(Inconclusive):
            replay(report, m['id'])

    def prior(self):
        # Make a historical fingerprint in a separate serialization. The
        # only difference on this short input is the strategy choice.
        with patch.object(solver_bridge, 'replay_claim', wraps=solver_bridge.replay_claim) as issued:
            report = analyze(ORDER, operators=['acquire_swap'])
        self.assertEqual(report['counts']['contract_rejected'], 1)
        program, index, _ = issued.call_args_list[-1].args
        self.assertIn('; aid: event order\n', program)
        old = '(check-sat-using (then ctx-simplify solve-eqs qfbv))'
        data = f'{program}(push 1)\n(assert (not claim{index}))\n{old}\n(pop 1)\n'.encode('ascii')
        item = report['mutations'][0]
        stamp = item['counterexamples']['python']['recheck']
        self.assertEqual(stamp['sha256'], sha256(data).hexdigest())
        return report

    def test_exact_previous_command_after_bounded_recheck(self):
        report = self.prior()
        original = deepcopy(report)
        with patch('solver_bridge.check_command', return_value=solver_bridge.BOUNDED_CONTEXT):
            result = replay(report, 'M0001')
        self.assertEqual(report, original)
        self.assertTrue(result['verified'])
        old = report['mutations'][0]['counterexamples']
        self.assertEqual(result['counterexamples'], old)
        self.assertEqual(
            result['current_rechecks']['python']['bytes'], old['python']['recheck']['bytes'] + 31
        )
        self.assertNotEqual(
            result['current_rechecks']['python']['sha256'], old['python']['recheck']['sha256']
        )
        self.assertNotIn('current_rechecks', replay(report, 'M0001'))

    def test_neither_a_changed_stamp_nor_inconclusive_replay_is_accepted(self):
        report = self.prior()
        with patch('solver_bridge.check_command', return_value=solver_bridge.BOUNDED_CONTEXT):
            for field, value in [('sha256', '3' * 64), ('bytes', 10), ('queries', True), ('condition', 3)]:
                bad = deepcopy(report)
                bad['mutations'][0]['counterexamples']['python']['recheck'][field] = value
                with self.subTest(field=field), self.assertRaises(Inconclusive):
                    replay(bad, 'M0001')
            with patch('solver_bridge.replay_claim', side_effect=solver_bridge.Unknown(0, 'budget')):
                with self.assertRaises((solver_bridge.SolverError, ValueError)):
                    replay(report, 'M0001')
        with patch('solver_bridge.check_command', return_value='(check-sat)'):
            with self.assertRaises(Inconclusive):
                replay(report, 'M0001')
