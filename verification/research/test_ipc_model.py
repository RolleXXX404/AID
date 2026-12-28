"""Protocol controls with explicit finite bounds. Run separately from the language build."""

from dataclasses import replace
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from verification.research.ipc_model import REQUIRED, experiment, explore, replay, verdict
from verification.research.protocol_abi import CANCELLED, MASK32, Client, words
from verification.research.protocol_steps import EXPECTED, Completion, Delivery, Protocol, State, violation


class ModelTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.client = Client(False)
        cls.report = experiment(cls.client, {}, 'suite', 32, 50_000, False)
        cls.runs = {r['scenario']: r for r in cls.report['runs']}

    def test_graph_coverage(self):
        self.assertEqual(verdict(self.report), 0)
        for scenario, required in REQUIRED.items():
            run = self.runs[scenario]
            self.assertEqual(run['status'], 'BOUNDED')
            self.assertTrue(required.issubset(run['witnesses']))
            stats = run['stats']
            self.assertGreater(stats['terminal'], 0)
            self.assertEqual(stats['peak']['sq'], 2)
            self.assertLessEqual(stats['peak']['reserved_and_used'], 4)
            self.assertEqual(stats['depth_frontier'] + stats['queued_at_stop'], 0)
            self.assertEqual(stats['states'], stats['dequeued'])
            self.assertEqual(stats['expanded'] + stats['terminal'], stats['states'])

    def test_cancel_races_and_recheck(self):
        traces = self.runs['fresh']['witnesses']
        for label, count in [
            ('completion_wins', 0),
            ('cancel_too_early', 0),
            ('cancel_wins', 1),
            ('cancel_in_flight', 1),
        ]:
            last = traces[label][-1]
            self.assertEqual((last['op'], last['data']['count']), ('CANCEL', count))
        ordered = [step['op'] for step in traces['recheck_removed']]
        self.assertLess(ordered.index('CANCEL'), ordered.index('recheck'))
        self.assertEqual(traces['bits_returned'][-2]['op'], 'gone')

    def test_no_ghost_in_accept(self):
        fresh = self.runs['fresh']['witnesses']['old_completion_retained'][-1]
        self.assertEqual([(t['candidate'], t['result']) for t in fresh['data']['probes']], [(3, 1), (1, 0)])
        bad = self.runs['slot-tag']['failure']['trace'][-1]['data']
        self.assertEqual((bad['accepted_as'], bad['cqe']), (3, (0, 0, 1, 0)))
        case = self.runs['shared-notify']
        trace = case['failure']['trace']
        cqe = case['trace_states'][trace[-2]['after']]['cq']['rows'][0]
        self.assertEqual((cqe['req'], cqe['sources'], cqe['words']), (3, (1,), (2 << 32, 0, 1, 0)))
        self.assertFalse(any(s['op'] == 'SIGNAL' and s['data']['for'] == 3 for s in trace))
        self.assertEqual(trace[-1]['data']['probes'][0]['result'], 0)

    def test_exact_status_and_wrap(self):
        c = words(1 << 32, CANCELLED)
        self.assertEqual(c, (1 << 32, 0xFFFFFFF5, 0, 0))
        self.assertEqual(self.client.accept(MASK32, c, c), 0)
        for i in range(4):
            changed = list(c)
            changed[i] ^= 1 << 32
            self.assertEqual(self.client.accept(MASK32, c, tuple(changed)), i + 1)
        self.assertEqual(self.client.wait(MASK32, 1 << 32, 1), (29, 1 << 32, 1, 0, 0, 0, 0, 0))

    def test_cancel_every_matching_request(self):
        model = Protocol(self.client, 'slot-tag')
        state = State(posted=3, taken=3, owned=7, pending=7, queue=(1, 2, 3))
        self.assertIsNone(violation(state))
        move = next(m for m in model.client_steps(state) if m.op == 'CANCEL')
        self.assertEqual(move.data['count'], 2)
        self.assertEqual(move.after.cq, (Completion(1, -11, 0), Completion(3, -11, 0)))
        self.assertEqual(move.after.pending, 2)
        self.assertIsNone(violation(move.after))

    def test_coalescence_keeps_sources_only_in_proof(self):
        model = Protocol(self.client, 'shared-notify')
        state = State(
            posted=3,
            taken=3,
            owned=6,
            ack=1,
            cancelled=1,
            attempted=True,
            sent=5,
            bits=1,
            pending=6,
            queue=(2,),
            phase='added',
        )
        after = model.signal(state, 'peer', 4)
        self.assertIsNone(violation(after))
        take = next(model.poll_steps(after))
        self.assertEqual(take.data['value'], 1)
        self.assertEqual(take.after.poll, Delivery(3, 5))
        deliver = next(model.poll_steps(take.after))
        ack = model.acknowledge(deliver.after)
        self.assertEqual(ack.data['cqe'], (2 << 32, 0, 1, 0))
        self.assertEqual(ack.fault, 'stale_signal')

    def test_controls(self):
        for name, fault in EXPECTED.items():
            if fault:
                run = self.runs[name]
                self.assertEqual(run['failure']['kind'], fault)
                self.assertEqual(verdict({'bounds': {'scenario': name}, 'runs': [run]}), 1)
        cycle = self.runs['cycle']['failure']['wait_for']
        self.assertEqual(cycle[0][0], cycle[1][-1])
        self.assertEqual(cycle[1][0], cycle[0][-1])

    def test_incomplete_is_unknown(self):
        for depth, limit, cutoff in [
            (0, 10, 'depth_budget'),
            (8, 50_000, 'depth_budget'),
            (32, 1, 'state_budget'),
        ]:
            report = experiment(self.client, {}, 'fresh', depth, limit, False)
            self.assertEqual(verdict(report), 2)
            self.assertEqual(report['runs'][0]['cutoff'], cutoff)
        for depth, limit in [(True, 1), (-1, 500), (65, 10), (30, 0), (0, False)]:
            with self.assertRaises(ValueError):
                experiment(self.client, {}, 'fresh', depth, limit, False)

    def test_replay_does_not_trust_artifacts_or_traces(self):
        saved = experiment(self.client, {}, 'slot-tag', 32, 5000, False)
        with patch('verification.research.ipc_model.Client', return_value=self.client):
            replay(json.loads(json.dumps(saved)), {}, False)
            for path, new in [
                (('aid', 'post_notify', 'aarch64_o2_elf_sha256'), '0' * 64),
                (('model_sha256', 'protocol_steps.py'), '1' * 64),
                (('core', 'abi'), 3),
                (('runs', 0, 'stats', 'states'), 0),
                (('runs', 0, 'graph_sha256'), '2' * 64),
                (('runs', 0, 'failure', 'trace', 0, 'actor'), 'peer'),
                (('runs', 0, 'failure', 'trace', -1, 'data', 'accepted_as'), 1),
                (('runs', 0, 'trace_states', 0, 'client', 'owned'), [1]),
            ]:
                report = json.loads(json.dumps(saved))
                target = report
                for field in path[:-1]:
                    target = target[field]
                target[path[-1]] = new
                with self.assertRaises(ValueError):
                    replay(report, {}, False)

    def test_conservation(self):
        full = State(posted=2, taken=1, pending=1, queue=(1,), owned=3)
        self.assertIsNone(violation(full))
        self.assertEqual(violation(replace(full, queue=())), 'lost_origin')
        self.assertEqual(violation(replace(full, owned=2)), 'lost_ownership')
        self.assertEqual(violation(replace(full, cq=(Completion(1, CANCELLED, 0),))), 'double_completion')
        self.assertEqual(violation(replace(full, sent=1)), 'lost_signal')
        self.assertEqual(violation(replace(full, sent=2, bits=2, used=2)), 'double_signal')
        self.assertEqual(violation(replace(full, posted=3, taken=0)), 'sq_capacity')
        self.assertEqual(violation(replace(full, cq=(Completion(1, CANCELLED, 0),) * 4)), 'cq_capacity')

    def test_cannot_pass_by_truncating_control(self):
        short = explore(Protocol(self.client, 'slot-tag'), 8, 5000)
        self.assertEqual(short['status'], 'UNKNOWN')
        self.assertFalse(short['failure'])
        self.assertEqual(len(self.runs['slot-tag']['failure']['trace']), 9)


if __name__ == '__main__':
    unittest.main()
