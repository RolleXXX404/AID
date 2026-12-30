"""Compiling an adapter plan must never turn a stale or abstract fact into evidence."""

from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from unittest import TestCase
from unittest.mock import patch

from mutation_model import Inconclusive
from solver_bridge import Unknown
from verification.handoff import Rejected
from verification.handoff.plan import analyze

ROOT = Path(__file__).resolve().parents[1]
LAB = ROOT / 'verification/lab'
SOURCE = (LAB / 'Handoff.aid').read_text('ascii')
TEXT = (LAB / 'Handoff.json').read_text('ascii')


class PlanTests(TestCase):
    def test_explicit_bounds_and_concrete_failure(self):
        plan = json.loads(TEXT)
        r = analyze(SOURCE, TEXT)
        self.assertEqual(r['status'], 'proved')
        self.assertEqual([x['trace']['stop'] for x in r['examples']], ['done', 'reject'])
        self.assertEqual(
            r['proofs']['prepare']['claims'],
            ['result == 0 => block[1] <= 255', 'result == 0 => block[2] <= 255'],
        )
        self.assertEqual(
            r['proofs']['read']['claims'], ['(data[0] <= 255 && data[1] <= 255) => result == 0']
        )
        plan['links'][1]['upper'] = 254
        bad = analyze(SOURCE, json.dumps(plan))
        violation = bad['proofs']['prepare']
        self.assertEqual((bad['status'], violation['status']), ('counterexample', 'counterexample'))
        self.assertEqual(violation['condition'], 10)
        self.assertEqual(violation['recheck']['cause'], 'false')
        event = bad['examples'][violation['example']]['trace']['events'][0]
        self.assertEqual(event['outputs']['block'][1], 255)
        plan['links'][1]['upper'] = 256
        with self.assertRaisesRegex(Inconclusive, 'no concrete path'):
            analyze(SOURCE, json.dumps(plan))
        del plan['links'][1]['upper']
        self.assertEqual(analyze(SOURCE, json.dumps(plan))['status'], 'preserved')

    def test_rejected_bound_must_match_a_supplied_path(self):
        plan = json.loads(TEXT)
        plan['links'][1]['upper'] = 254
        plan['examples'][0]['input']['source'] = [100]
        with self.assertRaisesRegex(Inconclusive, 'no concrete path'):
            analyze(SOURCE, json.dumps(plan))
        plan['links'][1]['upper'] = 255
        plan['examples'] = plan['examples'][1:]
        with self.assertRaisesRegex(Inconclusive, 'exercise'):
            analyze(SOURCE, json.dumps(plan))
        with patch('solver_bridge.solve', side_effect=Unknown(0, 'budget')):
            with self.assertRaisesRegex(Inconclusive, 'E74'):
                analyze(SOURCE, TEXT)

    def test_unconditional_paths_and_scope_invalidations(self):
        plan = json.loads(TEXT)
        plan['steps'][0]['ok'] = 'start'
        plan['steps'][1:1] = [
            dict(op='loan', label='start', at=dict(area='pool'), next='end'),
            dict(op='end', label='end', at=dict(area='pool', via='start'), next='read'),
        ]
        self.assertEqual(analyze(SOURCE, json.dumps(plan))['status'], 'proved')
        plan['steps'][1]['op'] = 'edit'
        with self.assertRaisesRegex(Rejected, 'version'):
            analyze(SOURCE, json.dumps(plan))
        for kind in ('write', 'acquire'):
            altered = deepcopy(plan)
            altered['steps'][1:3] = [
                dict(op=kind, label='start', at=dict(area='pool', start=2), next='read', value=255)
            ]
            with self.assertRaisesRegex(Rejected, 'version'):
                analyze(SOURCE, json.dumps(altered))

    def test_strict_shape_and_limits(self):
        doc = json.loads(TEXT)
        for obj, key, value in (
            ('link', 'upper', True),
            ('link', 'upper', 2**32),
            ('link', 'upper', -1),
            ('link', 'start', 2**32),
            ('link', 'start', True),
            ('call', 'accepted', True),
            ('step', 'test', 1),
            ('step', 'test', False),
            ('step', 'ok', 'prepare'),
            ('step', 'op', 'comment'),
            ('root', 'version', True),
            ('root', 'extra', 0),
        ):
            plan = deepcopy(doc)
            entry = {
                'link': plan['links'][1],
                'call': plan['calls']['read'],
                'step': plan['steps'][0],
                'root': plan,
            }[obj]
            entry[key] = value
            with self.subTest(obj=obj, key=key, value=value), self.assertRaises(ValueError):
                analyze(SOURCE, json.dumps(plan))
        with self.assertRaises(ValueError):
            analyze(SOURCE, TEXT.replace('"version": 1', '"version": 1, "version": 1'))
        doc['steps'] *= 1025
        with self.assertRaisesRegex(Inconclusive, 'budget'):
            analyze(SOURCE, json.dumps(doc))

    def test_reports_are_new_files_and_replay_is_exact(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            plan = folder / 'input.json'
            out = folder / 'report.json'

            def invoke(option, expected):
                cmd = [
                    sys.executable,
                    '-B',
                    ROOT / 'aidc.py',
                    'handoff',
                    LAB / 'Handoff.aid',
                    '--plan',
                    plan,
                    option,
                    out,
                ]
                p = subprocess.run(cmd, capture_output=True, timeout=60)
                self.assertEqual(p.returncode, expected, p.stderr)
                return p

            plan.write_text(TEXT)
            invoke('--json', 0)
            original = out.read_text()
            invoke('--json', 1)
            self.assertEqual(out.read_text(), original)
            invoke('--replay', 0)
            out.write_text(original.replace('"status": "proved"', '"status": "changed"', 1))
            self.assertIn(b'does not match', invoke('--replay', 1).stderr)
            out.unlink()
            plan.write_text(TEXT.replace('"upper": 255', '"upper": 256'))
            self.assertIn(b'UNKNOWN', invoke('--json', 2).stderr)
            self.assertFalse(out.exists())
