"""Static word policies, admissible inputs and non-upgrading strategy comparisons."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from check import compile_source
from independence import reconcile, replay
from mutation_model import Inconclusive
from proof_reports import independent, main
import solver_bridge

ROOT = Path(__file__).resolve().parents[1]
COPY = 'proc copy(x:loan view<u32,4>,y:edit view<u32,4>)->u32 uses[read(x),write(y)]{for i in 0..4{y[i]=x[i];}return 0;}'
RULE = dict(secret=['x[1,3]'], public_words=['y[0,2]'])
SELECT = 'proc select(x:loan view<u32,2>,scale:u32)->u32 uses[read(x)]{return x[0]*%scale;}'


class ObserverPolicyTests(unittest.TestCase):
    def test_explicit_word_sets_keep_addresses(self):
        for opts in (RULE, dict(secret=['x[3]', 'x[1]'], local=['y[1,3]'])):
            self.assertEqual(independent(COPY, **opts)['status'], 'independent')
        exposed = independent(COPY, secret=['x[1,3]'], public_words=['y[1]'])
        self.assertEqual(exposed['status'], 'different')
        a, b = [r['objects']['y'] for r in exposed['witness']['visible']]
        self.assertNotEqual(a[1], b[1])
        self.assertEqual([a[i] for i in (0, 2, 3)], [None] * 3)
        pair = exposed['witness']['inputs']
        pair[0][0][2] ^= 1
        with self.assertRaises(Inconclusive):
            replay(compile_source(COPY), 'copy', {'x[1,3]'}, (), pair, public_words=['y[1]'])
        more = COPY.replace('return 0;', 'if x[1]==0 {y[3]=0;}return 0;')
        extra = independent(more, **RULE)
        self.assertEqual(extra['witness']['differences'], ['events'])

    def test_assumptions_are_explicit_and_nonvacuous(self):
        self.assertEqual(independent(SELECT, secret=['x[0]'])['status'], 'different')
        for constraints in (['scale==0'], ['scale<=0', 'x<0x10000'], ['scale<1', 'x[1]!=0']):
            report = independent(SELECT, secret=['x[0]'], assume=constraints)
            self.assertEqual(report['assumptions'], constraints)
            self.assertEqual(report['status'], 'independent')
            self.assertEqual([q['status'] for q in report['relation']['checks']], ['sat', 'unsat'])
        for constraints in (['scale==0', 'scale>0'], ['x[0]==0']):
            result = independent(SELECT, secret=['x[0]'], assume=constraints)
            self.assertEqual(result['status'], 'UNKNOWN')
            self.assertEqual([q['status'] for q in result['relation']['checks']], ['unsat'])
        inputs = [[[2, 0], 4], [[3, 0], 4]]
        with self.assertRaisesRegex(Inconclusive, 'assumption'):
            replay(compile_source(SELECT), 'select', {'x[0]'}, (), inputs, assume=['x[0]<=2'])

    def test_refuse_ambiguous_and_nonstatic_sets(self):
        for invalid in ['x[1,1]', 'x[]', 'x[i]', 'x[0..4]', 'x[4]', 'x[-1]', 'x[0,]', 'x[0] || 1']:
            with self.subTest(selector=invalid), self.assertRaises(ValueError):
                independent(COPY, secret=[invalid])
        for option in [
            dict(public_words=['x']),
            dict(public_words=['y[1]'], local=['y[2]']),
            dict(assume=['y[2]<=13']),
            dict(assume=['x[0]==4294967296']),
            dict(assume=['x[0]==0) (assert true']),
            dict(assume=['x[0]<x[2]']),
            dict(strategy='unknown'),
        ]:
            with self.assertRaises(ValueError):
                independent(COPY, secret=['x[1]'], **option)

    def test_compare_does_not_promote_unknown(self):
        data = []
        result = independent(COPY, **RULE, strategy='compare', export=data.append)
        self.assertEqual(result['status'], 'independent')
        a, b = [x['relation'] for x in result['runs']]
        self.assertEqual((a['mode'], b['mode']), ('default', 'simplify'))
        self.assertEqual(len(a['checks']), 2)
        self.assertEqual(b['strategy'], solver_bridge.strategy('', 'simplify'))
        native, simplified = data[0].split('(reset)\n')
        self.assertEqual(native, simplified.replace(b['strategy'], a['strategy']))
        self.assertTrue(a['z3'] and a['z3'] == b['z3'])
        self.assertTrue(all(c['ns'] >= 0 for c in a['checks'] + b['checks']))
        with patch('solver_bridge.solve', side_effect=[solver_bridge.Unknown(0, 'deadline'), None]) as run:
            refused = independent(COPY, **RULE, strategy='compare')
            self.assertEqual(run.call_count, 2)
            self.assertEqual(refused['status'], 'UNKNOWN')
            self.assertEqual(refused['runs'][1]['status'], 'independent')
        self.assertEqual(
            reconcile({'status': 'independent'}, {'status': 'different'})['status'], 'conflict'
        )
        with patch('solver_bridge.solve', side_effect=solver_bridge.Unknown(0, 'deadline')) as run:
            self.assertEqual(independent(COPY, **RULE)['status'], 'UNKNOWN')
            self.assertEqual(run.call_count, 1)

    def test_transient_writes_demo_and_cli(self):
        with tempfile.TemporaryDirectory() as folder:
            for name, expected in [('public', 0), ('transient', 1)]:
                source = ROOT / 'verification/onair' / f'{name}.aid'
                out = Path(folder) / f'{name}.json'
                args = [
                    'independent',
                    str(source),
                    '--strategy',
                    'simplify',
                    '--secret',
                    'cue',
                    '-o',
                    str(out),
                ]
                self.assertEqual(main(args), expected)
                data = json.loads(out.read_text())
                self.assertEqual(data['strategy'], 'simplify')
                if expected:
                    self.assertEqual(data['witness']['differences'], ['events'])
                    a, b = data['witness']['visible']
                    self.assertEqual(a['objects'], b['objects'])
                    self.assertNotEqual(a['events'][1], b['events'][1])
