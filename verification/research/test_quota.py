"""Independent checks for bounded quota pressure and stale signal traces."""

from copy import deepcopy
from dataclasses import replace
from unittest import TestCase
from unittest.mock import patch

from .ipc_model import MAX_STATES, explore
from .protocol_abi import Client
from .protocol_steps import Step
from .quota import Limited, NO_RESOURCES, Stock, experiment, replay, verdict


class QuotaTests(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.client = Client(False)
        cls.report = experiment(cls.client, {}, 40, MAX_STATES, False)
        cls.runs = {r['scenario']: r for r in cls.report['runs']}

    def test_complete_recovery_traversal(self):
        self.assertEqual(verdict(self.report), 0)
        expected = [(864, 1451, 31, 53), (4765, 10431, 31, 415), (5376, 14058, 29, 504)]
        for cap, numbers in enumerate(expected, 1):
            row = self.runs[f'quota-{cap}']
            stats = row['stats']
            self.assertEqual(
                (stats['states'], stats['transitions'], stats['max_depth'], stats['peak']['search_queue']),
                numbers,
            )
            self.assertEqual(stats['peak']['charged'], cap)
            self.assertEqual(stats['states'], stats['dequeued'])
            for request, counter in row['recovery'].items():
                self.assertEqual(counter['blocked'], counter['recoverable'])
                if int(request) > cap:
                    self.assertGreater(counter['longest_shortest_retry'], 0)
                else:
                    self.assertEqual(counter['blocked'], 0)
        forged = deepcopy(self.report)
        forged['runs'][1]['recovery']['3']['recoverable'] -= 1
        self.assertEqual(verdict(forged), 1)

    def test_no_write_no_tag_advance_and_no_credit_before_finish(self):
        model = Limited(self.client, 1)
        (first,) = model.publish(Stock())
        before = first.after
        with patch.object(self.client, 'wait', side_effect=AssertionError('unexpected SQ write')):
            (denial,) = model.publish(before)
            self.assertEqual(denial.data, dict(req=2, status=NO_RESOURCES))
            self.assertEqual(denial.after, replace(before, blocked=2, denied=2))
            self.assertEqual(list(model.publish(denial.after)), [])
        witness = self.runs['quota-1']['witnesses']['retry_after_sender_pressure']
        ops = [x['op'] for x in witness]
        self.assertLess(ops.index('ACK'), ops.index('CREATE_refused'))
        self.assertEqual(ops[-4:], ['close_sender', 'release_object', 'refund', 'WAIT'])
        self.assertEqual([x['data']['charged'] for x in witness[-4:]], [1, 1, 0, 1])
        self.assertEqual(witness[0]['data']['object'], (0, 1))
        self.assertEqual(witness[-1]['data']['object'], (0, 2))
        unfinished = self.runs['quota-1']['witnesses']['awaiting_refund'][-1]
        self.assertEqual(
            (unfinished['op'], unfinished['data']['live'], unfinished['data']['charged']),
            ('CREATE_refused', (), 1),
        )

    def test_late_signal_keeps_the_old_identity_and_cannot_ack_three(self):
        row = self.runs['quota-2']
        events = row['witnesses']['confirmed_by_new_signal']
        refusal = next(e for e in events if e['op'] == 'CREATE_refused')
        self.assertEqual(refusal['data']['req'], 3)
        self.assertIn(1, refusal['data']['retained'])
        positions = [i for i, e in enumerate(events) if e['op'] == 'SIGNAL']
        self.assertEqual([events[i]['data']['for'] for i in positions], [2, 1, 3])
        old = events[positions[1]]
        snapshot = row['trace_states'][old['after']]
        self.assertIn(3, snapshot['pending'])
        self.assertEqual(snapshot['bit_sources'], (1,))
        self.assertNotEqual(old['data']['object'], events[positions[2]]['data']['object'])
        self.assertEqual(events[-1]['op'], 'ACK')
        self.assertEqual(events[-1]['data']['accepted_as'], 3)
        previous = row['trace_states'][events[-2]['after']]
        self.assertEqual(previous['cq']['rows'][0]['sources'], (3,))
        self.assertEqual(self.runs['unsafe-shared']['failure']['kind'], 'stale_signal')

    def test_sender_that_never_retires_stalls_the_one_object_policy(self):
        failure = self.runs['stuck-sender']['failure']
        self.assertEqual(failure['kind'], 'deadlock')
        last = failure['trace'][-1]['data']
        self.assertEqual((last['charged'], last['waiting'], last['retained']), (1, 2, (1,)))

    def test_accounting_faults_are_independent_of_the_queue(self):
        m = Limited(self.client, 2)
        (first,) = m.publish(Stock())
        (second,) = m.publish(first.after)
        both = second.after
        self.assertEqual(m.check_state(replace(both, allocated=(0, 0))), 'recycled_live_slot')
        self.assertEqual(m.check_state(replace(both, charged=1)), 'wrong_charge')
        self.assertEqual(m.check_state(replace(both, refunds=1)), 'invalid_refund')
        self.assertEqual(m.check_state(replace(both, released=1)), 'release_while_live')
        false = Step('client', 'CREATE_refused', dict(req=3, status=-7), replace(both, owned=0))
        self.assertEqual(m.transition(both, false).fault, 'changed_state_on_refusal')
        false = Step('kernel', 'refund', dict(req=1), replace(both, charged=1))
        self.assertEqual(m.transition(both, false).fault, 'unearned_credit')
        false = Step('kernel', 'refund', dict(req=1), replace(both, allocated=(1, 0)))
        self.assertEqual(m.transition(both, false).fault, 'changed_object_identity')

    def test_cutoffs_and_replay_are_fail_closed(self):
        for depth, limit in ((2, MAX_STATES), (40, 2)):
            report = experiment(self.client, {}, depth, limit, False)
            self.assertEqual(verdict(report), 2)
            self.assertEqual(report['runs'][0]['status'], 'UNKNOWN')
            self.assertNotIn('recovery', report['runs'][0])
        for bad in (0, -1, 4, True):
            with self.assertRaises(ValueError):
                Limited(self.client, bad)
        self.assertEqual(explore(Limited(self.client, 1), 0, 100)['status'], 'UNKNOWN')
        report = experiment(self.client, {}, 4, 50, False)
        report['runs'][0]['stats']['states'] += 1
        with self.assertRaisesRegex(ValueError, 'does not|changed'):
            replay(report, {})
