"""Finite boolean inputs, strict replay and explicit cutoffs in the cases CLI."""

from itertools import product
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from casecheck import evaluate

ROOT = Path(__file__).resolve().parents[1]
FLAGS = (ROOT / 'examples/systems/flags.aid').read_bytes()
SWITCH = b"""proc both(a:bool,b:boolean)->bool uses[]{return a && b;}
proc left(a:bool,b:boolean)->bool uses[]{return a;}
proc right(a:bool,b:boolean)->bool uses[]{return b;}
proc alternative(a:bool,b:boolean)->bool uses[]{return !(!b || !a);}
proc either(a:bool,b:boolean)->bool uses[]{return a || b;}
proc never(a:bool,b:boolean)->bool uses[]{return false;}
proc code(a:bool,b:boolean)->u32 uses[]{return when {a && b->1;else->0;};}
"""
ROWS = [[False, False], [False, True], [True, False], [True, True]]


class TruthTable(unittest.TestCase):
    def test_exact_input_order_and_output_types(self):
        for source, name, expected in (
            (FLAGS, 'same', [True, False, False, True]),
            (SWITCH, 'code', [0, 0, 0, 1]),
        ):
            out = evaluate(source, name, truth_table=True, max_words=8)
            self.assertEqual(out['status'], 'generated')
            self.assertEqual(out['input'], 'truth_table')
            self.assertFalse(out['proves_equivalence'])
            self.assertEqual(out['truth_table'], dict(parameters=['a', 'b'], complete=True))
            self.assertEqual([out[k] for k in ('requested', 'drawn', 'checked')], [4, 4, 4])
            self.assertEqual([row['args'] for row in out['cases']], ROWS)
            for row, answer in zip(out['cases'], expected, strict=True):
                self.assertTrue(all(type(bit) is bool for bit in row['args']))
                self.assertIs(type(row['output']['result']), type(answer))
                self.assertEqual(row['output']['result'], answer)

    def test_all_rows_for_six_parameters(self):
        args = [f'b{i}' for i in range(6)]
        src = (
            'proc f('
            + ','.join(n + ':bool' for n in args)
            + ')->bool uses[]{return '
            + ' || '.join(args)
            + ';}'
        ).encode()
        out = evaluate(src, 'f', truth_table=True)
        self.assertEqual(out['checked'], 64)
        self.assertEqual(out['truth_table']['parameters'], args)
        for bits, item in zip(product((False, True), repeat=6), out['cases'], strict=True):
            self.assertEqual(item['args'], list(bits))
            self.assertIs(item['output']['result'], any(bits))

    def test_one_missing_row_and_unchanged_seed(self):
        sampled = evaluate(SWITCH, 'both', against='left', seed=529, count=4)
        self.assertEqual(sampled['status'], 'sampled')
        self.assertNotIn('truth_table', sampled)
        generated = evaluate(SWITCH, 'both', seed=529, count=4)
        self.assertEqual([r['args'] for r in generated['cases']], [ROWS[i] for i in (0, 3, 3, 1)])
        mismatch = evaluate(SWITCH, 'both', against='left', truth_table=True)
        self.assertEqual(mismatch['status'], 'difference')
        self.assertFalse(mismatch['truth_table']['complete'])
        self.assertEqual(mismatch['checked'], 3)
        self.assertEqual(mismatch['original']['args'], ROWS[2])
        self.assertEqual(mismatch['reduced']['args'], ROWS[2])
        self.assertIs(mismatch['original']['left']['result'], False)
        self.assertIs(mismatch['original']['right']['result'], True)
        same = evaluate(SWITCH, 'both', against='alternative', truth_table=True)
        self.assertEqual((same['status'], same['checked']), ('sampled', 4))
        self.assertTrue(same['truth_table']['complete'])
        self.assertFalse(same['proves_equivalence'])

    def test_filters_preserve_the_finite_domain(self):
        report = evaluate(SWITCH, 'both', where=['either'], truth_table=True)
        self.assertEqual((report['drawn'], report['checked']), (4, 3))
        self.assertEqual([row['args'] for row in report['cases']], ROWS[1:])
        self.assertTrue(report['truth_table']['complete'])
        filtered = evaluate(SWITCH, 'both', against='left', where=['right'], truth_table=True)
        self.assertEqual((filtered['status'], filtered['drawn'], filtered['checked']), ('sampled', 4, 2))
        empty = evaluate(SWITCH, 'both', where=['never'], truth_table=True)
        self.assertEqual(
            (empty['status'], empty['cutoff'], empty['checked']), ('unknown', 'empty_domain', 0)
        )
        self.assertFalse(empty['truth_table']['complete'])

    def test_checked_budget_before_iteration(self):
        many = (
            'proc f(' + ','.join(f'v{i}:bool' for i in range(64)) + ')->bool uses[]{return v0;}'
        ).encode()
        with patch('casecheck.product', side_effect=AssertionError('budget must precede iterator')):
            for code, proc, budget in ((SWITCH, 'left', 7), (many, 'f', 2**20)):
                report = evaluate(code, proc, truth_table=True, max_words=budget)
                self.assertEqual((report['status'], report['cutoff']), ('unknown', 'input_words'))
                self.assertEqual((report['drawn'], report['checked']), (0, 0))
                self.assertFalse(report['truth_table']['complete'])
                self.assertNotIn('cases', report)

    def test_partial_or_duplicated_domain_is_not_complete(self):
        for rows in (ROWS[:-1], [ROWS[0], ROWS[1], ROWS[1], ROWS[3]], [[0, False]] + ROWS[1:]):
            with self.subTest(rows=rows), patch('casecheck.product', return_value=rows):
                result = evaluate(SWITCH, 'both', truth_table=True)
                self.assertEqual(
                    (result['status'], result['cutoff']), ('unknown', 'incomplete_truth_table')
                )
                self.assertFalse(result['truth_table']['complete'])
                self.assertNotIn('cases', result)
        last = evaluate(SWITCH, 'both', against='never', truth_table=True)
        self.assertEqual(last['status'], 'difference')
        self.assertEqual(last['original']['args'], [True, True])
        self.assertEqual(last['drawn'], 4)
        self.assertTrue(last['truth_table']['complete'])

    def test_guide_example_from_stdin(self):
        from aidguide import render

        source = render(['truth', '--example']).encode()
        cmd = [sys.executable, '-B', ROOT / 'aid', 'cases', '-', '--proc', 'both', '--truth-table']
        for arguments, code in (([], 0), (['--against', 'first'], 1)):
            task = subprocess.run([*cmd, *arguments], input=source, capture_output=True, timeout=30)
            self.assertEqual(task.returncode, code, task.stderr)
            result = json.loads(task.stdout)
            self.assertEqual(result['input'], 'truth_table')
            self.assertEqual(result['checked'], 4 if not arguments else 3)
            if arguments:
                self.assertEqual(result['reduced']['args'], [True, False])

    def test_incompatible_requests(self):
        for args in (
            dict(truth_table=1),
            dict(count=3),
            dict(seed=9),
            dict(args=[False, False]),
            dict(model=b'{}'),
            dict(ranges={'b': (0, 2)}),
            dict(where=['left'], max_draws=4),
        ):
            with self.subTest(args=args), self.assertRaises(ValueError):
                evaluate(SWITCH, 'both', **dict({'truth_table': True}, **args))
        for name in ('choose', 'classify'):
            with self.assertRaisesRegex(ValueError, 'all bool'):
                evaluate(FLAGS, name, truth_table=True)

    def test_replay_unknown_and_strict_json(self):
        with TemporaryDirectory() as work:
            folder = Path(work)
            src = folder / 'test.aid'
            src.write_bytes(SWITCH)
            cmd = [sys.executable, '-B', ROOT / 'aid', 'cases', src, '--proc', 'both', '--truth-table']
            for flags, code in (([], 0), (['--against', 'left'], 1), (['--max-words', '7'], 3)):
                output = folder / f'{code}.json'
                p = subprocess.run([*cmd, *flags, '-o', output], capture_output=True, timeout=30)
                self.assertEqual(p.returncode, code, p.stderr)
                self.assertFalse(p.stdout)
                replay = subprocess.run([*cmd, *flags, '--replay', output], capture_output=True, timeout=30)
                self.assertEqual(replay.returncode, code, replay.stderr)
                self.assertTrue(json.loads(replay.stdout)['reproduced'])
            report = json.loads((folder / '0.json').read_bytes())
            report['cases'][0]['args'][0] = 0
            edited = folder / 'tampered.json'
            edited.write_text(json.dumps(report))
            bad = subprocess.run([*cmd, '--replay', edited], capture_output=True, timeout=30)
            self.assertEqual(bad.returncode, 2)
            self.assertFalse(bad.stdout)
            self.assertIn(b'does not match', bad.stderr)
