"""Reachability never treats a possible abstract return as a concrete execution."""

from itertools import product
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from check import compile_source
from mutation_model import trace
from proof_reports import main, outcomes
import solver_bridge
from syntax import AidError

RETRY = (Path(__file__).resolve().parents[1] / 'examples/systems/retry.aid').read_text('ascii')
TWO = """module io {
    pub error Status:u32 { Done=0; Busy=1; Unused=8; }
    pub proc get(a:signal<u32>,b:signal<u32>)->Status uses[acquire(a),acquire(b)]
        ensures [all k in 0..2 { reads(b)>k => before(a,0,b,k) }] {
        if acquire(a)==0 { return Status.Done; }
        let x=acquire(b);
        let y=acquire(b);
        if x==y {return Status.Busy;}
        return Status.Done;
    }
}"""
EMPTY = 'proc sample(s:signal<u32>)->u32 uses[]{return 0;}'
CONSTANT = 'proc sample()->u32 uses[]{return 0;}'
COMPUTED = 'proc sample(x:u64)->u64 uses[]{return x;}'


def intervals(row):
    return {k: (r['min']['reads'], r['max']['reads']) for k, r in row.get('signals', {}).items()}


def check_examples(report, module):
    name = module.resolve(report['procedure'])
    for item in report['witnesses']:
        if trace(module, name, item['args']) != item['trace']:
            raise ValueError('recorded example does not replay')
    for row in report['results']:
        if row['status'] == 'reachable':
            if report['witnesses'][row['witness']]['trace']['result'] != row['code']:
                raise ValueError('incorrect code')
            for name, bounds in row['signals'].items():
                for label in ('min', 'max'):
                    entry = bounds[label]
                    seen = report['witnesses'][entry['witness']]['trace']
                    if seen['result'] != row['code'] or len(seen['observations'][name]) != entry['reads']:
                        raise ValueError('incorrect witness for read bound')


class OutcomeTests(unittest.TestCase):
    def test_shortest_and_longest_for_both_exits(self):
        report = outcomes(RETRY, proc='try_offer')
        self.assertEqual(report['status'], 'complete')
        self.assertEqual(report['other'], {'status': 'unreachable'})
        self.assertEqual([intervals(r) for r in report['results']], [{'ready': (1, 4)}, {'ready': (4, 4)}])
        check_examples(report, compile_source(RETRY))
        rows = report['results']
        self.assertEqual(rows[1]['label'], 'Offer.Busy')
        busy = report['witnesses'][rows[1]['witness']]['trace']
        self.assertEqual(busy['observations']['ready'], [0] * 4)
        self.assertEqual(busy['actions'], [dict(action='cancel', resource='q')])
        self.assertEqual(busy['cursors']['q']['initial'], busy['cursors']['q']['final'])
        sent = report['witnesses'][rows[0]['witness']]['trace']
        self.assertEqual(len(sent['observations']['ready']), 1)
        self.assertEqual(sent['cursors']['q']['final'], 0)

    def test_gaps_and_absent_variants(self):
        report = outcomes(TWO)
        self.assertEqual(report['status'], 'complete')
        self.assertEqual(report['procedure'], 'io::get')
        self.assertEqual(
            [r['label'] for r in report['results']],
            ['io::Status.Done', 'io::Status.Busy', 'io::Status.Unused'],
        )
        self.assertEqual(report['results'][2]['status'], 'unreachable')
        mod = compile_source(TWO)
        check_examples(report, mod)
        counts = [set(), set()]
        for a, b, c in product(range(2), repeat=3):
            run = trace(mod, mod.resolve('io::get'), [a, {'reads': [b, c]}])
            counts[run['result']].add(len(run['observations']['b']))
        self.assertEqual(counts, [{0, 2}, {2}])
        for i, seen in enumerate(counts):
            self.assertEqual(intervals(report['results'][i]), {'a': (1, 1), 'b': (min(seen), max(seen))})

    def test_subset_and_full_width(self):
        high = (1 << 64) - 1
        report = outcomes(COMPUTED, codes=[high])
        self.assertEqual(report['status'], 'complete')
        self.assertEqual(report['other']['status'], 'reachable')
        self.assertEqual(report['results'][0]['code'], high)
        check_examples(report, compile_source(COMPUTED))
        self.assertNotEqual(report['witnesses'][report['other']['witness']]['trace']['result'], high)
        for codes in ([], [-1], [1 << 64], [True], list(range(257))):
            with self.assertRaises(ValueError):
                outcomes(COMPUTED, codes=codes)

    def test_value_class_address_and_zero_reads(self):
        for src, codes in [
            ('value class Lane(val index:u32) in 0..4;proc p(x:Lane)->Lane uses[]{return x;}', []),
            ('address Addr:u64;proc p(x:Addr)->Addr uses[]{return x;}', [1 << 47]),
            (EMPTY, []),
        ]:
            report = outcomes(src, codes=codes)
            self.assertEqual(report['status'], 'complete', report.get('reason'))
            self.assertTrue(all(r['status'] == 'reachable' for r in report['results']))
            check_examples(report, compile_source(src))
        self.assertEqual(intervals(report['results'][0]), {'s': (0, 0)})
        with self.assertRaisesRegex(ValueError, 'signal'):
            outcomes(CONSTANT, signals=['s'])

    def test_unknown_unsupported_and_invalid_contract(self):
        report = outcomes(CONSTANT, budget_ms=0)
        self.assertEqual(report['status'], 'UNKNOWN')
        self.assertEqual(report['other']['status'], 'UNKNOWN')
        self.assertFalse(report['probes'])
        with patch('solver_bridge.solve', side_effect=solver_bridge.Unknown(0, 'timeout')):
            report = outcomes(CONSTANT)
        self.assertEqual(report['status'], 'UNKNOWN')
        self.assertEqual(report['results'][0]['status'], 'UNKNOWN')
        self.assertNotIn('witness', report['results'][0])
        with self.assertRaisesRegex(AidError, 'E72'):
            outcomes(RETRY.replace('current == 0', 'current != 0'))
        opaque = 'fn g()->u32 = 0;proc f()->u32 uses[]{return g();}'
        self.assertEqual(outcomes(opaque, codes=[0])['status'], 'UNKNOWN')

    def test_tampered_history_and_wrong_query(self):
        fake = dict(
            status='rejected',
            code='E72',
            counterexample=dict(cause='false', condition=1, inputs={}, result='8', actions=[]),
        )
        with patch('outcomes.checked', return_value=(None, AidErrorStub(), {'python': fake})):
            report = outcomes(CONSTANT)
        self.assertEqual(report['status'], 'UNKNOWN')
        self.assertEqual(report['witnesses'], [])
        fake['counterexample']['condition'] = 2
        with patch('outcomes.checked', return_value=(None, AidErrorStub(), {'python': fake})):
            report = outcomes(CONSTANT)
        self.assertIn('outside its own claim', report['reason'])

    def test_cli_writes_new_files_and_reports_timeout(self):
        with tempfile.TemporaryDirectory() as work:
            source = Path(work) / 'main.aid'
            source.write_text(CONSTANT)
            output = Path(work) / 'report.json'
            argv = ['outcomes', str(source), '--budget-ms', '0', '-o', str(output)]
            self.assertEqual(main(argv), 2)
            data = output.read_bytes()
            self.assertEqual(json.loads(data)['status'], 'UNKNOWN')
            with patch('sys.stderr'):
                self.assertEqual(main(argv), 1)
            self.assertEqual(output.read_bytes(), data)


class AidErrorStub:
    code = 'E72'
