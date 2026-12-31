"""Reduction cannot turn an archived diagnosis into permission to emit code."""

from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from mutation_model import Inconclusive
from semantic_verify import analyze, replay
from solver_bridge import Unknown
from test_mutation import ALT, SAME, POST, SNAPSHOT
from test_mutation_calls import PRIVATE, CHAIN, LOOP, ABSTRACT, callers

ROOT = Path(__file__).resolve().parents[1]
EDGE = 'proc f(x:u32)->u32 uses[] ensures[x>=4=>result==1]{if x<4{return 0;}return 1;}'
SIGNAL = """proc f(s:signal<u32>)->u32 uses[acquire(s)]
    ensures[observed(s,0)>=4=>result==1] {
    let x=acquire(s);
    if x<4{return 0;}
    return 1;
}"""


def reduced(source, op='invert', index=0):
    archive = analyze(source, operators=[op])
    copy = deepcopy(archive)
    item = archive['mutations'][index]
    out = replay(archive, item['id'], shrink_budget=80)
    if archive != copy or out['classification'] != item['classification'] or not out['verified']:
        raise AssertionError('the archive or the original classification changed')
    return out['reduction']


class ReducedReports(unittest.TestCase):
    def test_exact_exit_condition_and_history(self):
        for text, want in [(EDGE, [4]), (SIGNAL, [{'reads': [4]}])]:
            result = reduced(text)
            self.assertEqual(result['search']['status'], 'local')
            case = result['reduced']
            self.assertEqual(case['input'], want)
            self.assertEqual((case['code'], case['condition'], case['cause']), ('E72', 1, 'false'))
            self.assertEqual(case['recheck']['condition'], 1)
            self.assertEqual(case['recheck']['cause'], 'false')
            self.assertEqual(case['mutant']['result'], 0)
        self.assertEqual(case['mutant']['observations'], {'s': [4]})
        self.assertEqual(case['mutant']['acquire_order'], ['s'])

    def test_precondition_at_the_same_call_and_unrolled_instance(self):
        for label, text, _, callee, condition in callers():
            result = reduced(text)['reduced']
            self.assertEqual(
                (result['code'], result['condition'], result['failed_call']), ('E76', condition, callee)
            )
            self.assertEqual(result['arguments'], {'n': '4'}, label)
            self.assertNotIn('mutant', result)
            if label == 'signals':
                self.assertEqual(result['acquire_order'], ['a'])
                self.assertEqual(result['observations'], {'a': ['4'], 'b': []})
        case = reduced(LOOP)['reduced']
        self.assertEqual(case['recheck']['expanded_call']['instance'], 2)
        self.assertEqual(len(case['recheck']['completed_calls']), 1)
        self.assertEqual(reduced(CHAIN)['reduced']['input'], [4])

    def test_publication_and_reordered_signals(self):
        item = reduced(POST, 'publish')['reduced']
        self.assertEqual(item['mutant']['actions'], [dict(action='publish', resource='q')])
        self.assertEqual(item['input'][0]['tail'], 0)
        self.assertEqual(item['input'][0]['next'], 1)
        order = reduced(SNAPSHOT, 'acquire_swap')['reduced']
        self.assertEqual(order['original']['acquire_order'], ['epoch', 'payload'])
        self.assertEqual(order['mutant']['acquire_order'], ['payload', 'epoch'])

    def test_two_verified_bodies_and_explicit_budget(self):
        plan = {
            'format': 'aid.mutation-plan',
            'version': 1,
            'procedure': 'f',
            'args': [1000],
            'cases': [{'id': 'A', 'operator': 'invert', 'change': ['x<4', 'x>=4']}],
        }
        archive = analyze(ALT, plan=plan)
        plain = replay(archive, 'A')
        self.assertNotIn('reduction', plain)
        result = replay(archive, 'A', shrink_budget=90)
        self.assertEqual(result['reduction']['original_input'], [1000])
        self.assertEqual(result['reduction']['reduced']['input'], [4])
        self.assertEqual(result['witness'], plain['witness'])
        limited = replay(archive, 'A', shrink_budget=1)
        self.assertEqual(limited['status'], 'UNKNOWN')
        self.assertEqual(limited['reduction']['search']['attempts'], 1)
        self.assertEqual(replay(archive, 'A', shrink_budget=0)['reduction']['reduced']['input'], [1000])

    def test_reject_stale_archive_equivalence_and_unknown(self):
        alt = analyze(ALT, operators=['invert'])
        for field in ('original', 'mutant'):
            copy = deepcopy(alt)
            side = copy['mutations'][0]['witness'][field]
            side['result'] = bool(side['result'])
            with self.assertRaisesRegex(ValueError, 'witness changed'):
                replay(copy, 'M0001', shrink_budget=5)
        alt['version'] = True
        with self.assertRaises(ValueError):
            replay(alt, 'M0001')
        archive = analyze(PRIVATE, operators=['invert'])
        case = archive['mutations'][0]
        with patch('case_replay.confirm_violation', side_effect=Unknown(0, 'deadline')) as deny:
            with self.assertRaises(Unknown):
                replay(archive, case['id'], shrink_budget=10)
            self.assertEqual(deny.call_count, 1)
        case['counterexamples']['python']['recheck']['sha256'] = '0' * 64
        with self.assertRaises(Inconclusive):
            replay(archive, case['id'], shrink_budget=10)
        for src in (ABSTRACT, SAME):
            archive = analyze(src, operators=['invert'])
            with self.assertRaises(ValueError):
                replay(archive, archive['mutations'][0]['id'], shrink_budget=10)

    def test_cli_writes_new_reduction_only(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            data = folder / 'mutations.json'
            archive = analyze(EDGE, operators=['invert'])
            data.write_text(json.dumps(archive))
            old = data.read_bytes()
            out = folder / 'smaller.json'
            cmd = [
                sys.executable,
                '-B',
                ROOT / 'aid',
                'replay',
                data,
                '--case',
                'M0001',
                '--shrink',
                '50',
                '-o',
                out,
            ]
            subprocess.run(cmd, check=True, timeout=60, capture_output=True)
            self.assertEqual(json.loads(out.read_bytes())['reduction']['reduced']['input'], [4])
            self.assertEqual(data.read_bytes(), old)
            self.assertNotEqual(subprocess.run(cmd, timeout=60, capture_output=True).returncode, 0)
