"""Observe two executions, including public writes hidden by a later store."""

from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from check import compile_source
from independence import public, replay
from model import run
from mutation_model import Inconclusive, trace
from proof_reports import independent, main
import solver_bridge
from syntax import AidError

PAIR_PATH = Path(__file__).resolve().parents[1] / 'verification/lumen/pair.aid'
PAIR = PAIR_PATH.read_text('ascii')
LEAK = PAIR.replace('cmd.x = cast[1]', 'cmd.x = priv[1]')
TEMP = 'proc f(s:u64,a:edit view<u64,1>)->u32 uses[write(a)]{a[0]=s;a[0]=0;return 0;}'
STREAM = 'proc p(s:u32,a:signal<u32>,b:signal<u32>)->u32 uses[acquire(a),acquire(b)]{if s==0{let x=acquire(a);}else{let y=acquire(b);}return 0;}'


class IndependenceTests(unittest.TestCase):
    def test_command_source_does_not_change_colors(self):
        for source, status in [(PAIR, 'independent'), (LEAK, 'different')]:
            data = []
            result = independent(source, secret=['priv'], local=['local'], export=data.append)
            self.assertEqual(result['status'], status, result.get('reason'))
            query = data[0].encode()
            self.assertEqual(query.count(b'(check-sat'), 2)
            self.assertNotRegex(query, rb'\((forall|exists|Array)\b')
            self.assertEqual(result['relation']['sha256'], sha256(query).hexdigest())
            self.assertEqual(result['relation']['bytes'], len(query))
            if status == 'independent':
                self.assertNotIn('witness', result)
                continue
            witness = result['witness']
            self.assertEqual(witness['changed_inputs'], ['priv'])
            a, b = [entry['objects'] for entry in witness['visible']]
            self.assertEqual(a['cast'], b['cast'])
            self.assertEqual(a['cmd']['color'], b['cmd']['color'])
            self.assertNotEqual(a['cmd']['x'], b['cmd']['x'])
            self.assertNotIn('local', a)
            mod = compile_source(source)
            self.assertEqual(replay(mod, 'compose', {'priv'}, {'local'}, witness['inputs']), witness)
            witness['inputs'][0][0][0] ^= 1
            with self.assertRaises(Inconclusive):
                replay(mod, 'compose', {'priv'}, {'local'}, witness['inputs'])

    def test_transient_store_and_local_policy(self):
        data = independent(TEMP, secret=['s'])
        self.assertEqual(data['status'], 'different')
        self.assertEqual(data['witness']['differences'], ['events'])
        self.assertEqual(independent(TEMP, secret=['s'], local=['a'])['status'], 'independent')
        self.assertEqual(independent(PAIR, secret=['priv'])['status'], 'different')
        src = TEMP.replace('a[0]=s;', 'if s==0 {a[0]=0;}')
        data = independent(src, secret=['s'], local=['a'])
        self.assertEqual(data['status'], 'different')
        self.assertEqual(data['witness']['differences'], ['events'])
        ordinary = run(compile_source(TEMP), 'f', [1, [9]])
        self.assertEqual(ordinary['events'], [['store', 'a', 0], ['store', 'a', 0]])

    def test_public_signals_are_shared_but_read_order_is_visible(self):
        left = independent(STREAM, secret=['s'])
        self.assertEqual(left['status'], 'different')
        a, b = left['witness']['inputs']
        self.assertEqual(a[1:], b[1:])
        self.assertNotEqual(
            left['witness']['traces'][0]['acquire_order'], left['witness']['traces'][1]['acquire_order']
        )
        both = STREAM.replace('let y=acquire(b);', 'let y=acquire(a);').replace(
            'return 0;', 'return acquire(b);'
        )
        self.assertEqual(independent(both, secret=['s'])['status'], 'independent')

    def test_slot_outcome_and_record_fields(self):
        pub = 'proc f(s:u32,q:slot<u32,1>)->u32 uses[publish(q) on 0]{stage q[0]=s;publish q->0;}'
        self.assertIn('slots', independent(pub, secret=['s'])['witness']['differences'])
        cancel = pub.replace('stage q[0]=s;', 'if s==0{cancel q->1;} stage q[0]=4;')
        self.assertIn('cursors', independent(cancel, secret=['s'])['witness']['differences'])
        record = 'record A{x:u32;y:u64;}proc f(v:loan A)->u64 uses[read(v)]{return v.y;}'
        self.assertEqual(independent(record, secret=['v'])['status'], 'different')

    def test_nonempty_domain_and_inconclusive_results(self):
        one = 'value class Tag(u32) in 4..5;proc f(s:Tag)->u32 uses[]{return 0;}'
        data = independent(one, secret=['s'])
        self.assertEqual(data['status'], 'UNKNOWN')
        self.assertIn('no admissible', data['reason'])
        with patch('solver_bridge.solve', side_effect=solver_bridge.Unknown(0, 'timeout')):
            data = independent(TEMP, secret=['s'])
        self.assertEqual(data['status'], 'UNKNOWN')
        self.assertNotIn('witness', data)
        with patch('independence.replay', side_effect=Inconclusive('mismatch')):
            data = independent(TEMP, secret=['s'])
        self.assertEqual(data['status'], 'UNKNOWN')
        heavy = TEMP.replace('a[0]=s;', 'for i in 0..256 {a[0]=s;a[0]=s;}')
        self.assertEqual(independent(heavy, secret=['s'])['status'], 'UNKNOWN')
        with self.assertRaisesRegex(AidError, 'E72'):
            independent(PAIR.replace('result == 1', 'result == 2'), secret=['priv'])

    def test_scalar_helpers_use_verified_bodies(self):
        helper = 'fn g(s:u32)->u32 = s & 0;proc f(s:u32)->u32 uses[]{return g(s);}'
        self.assertEqual(independent(helper, secret=['s'])['status'], 'independent')
        self.assertEqual(independent(helper.replace('s & 0', 's & 1'), secret=['s'])['status'], 'different')

    def test_policy_requires_declared_inputs(self):
        for secrets, local in [([], []), (['b'], []), (['s'], ['b']), (['typo'], []), (['s'], ['s'])]:
            with self.assertRaises(ValueError):
                independent(STREAM, secret=secrets, local=local)
        with self.assertRaises(ValueError):
            independent(TEMP, secret=['s'], timeout=0)

    def test_finite_oracle(self):
        for expr, branch in product(('p', 's', 's^s', 'p^s'), ('p', 's', 's&0')):
            source = f'proc f(s:u32,p:u32,a:edit view<u32,1>)->u32 uses[write(a)]{{if {branch}==0 {{a[0]={expr};}}a[0]=0;return 0;}}'
            mod = compile_source(source)

            def observe(s, p):
                return public(trace(mod, 'f', [s, p, [0]], store_values=True), set())

            differs = any(observe(0, p) != observe(1, p) for p in (0, 1))
            self.assertEqual(
                independent(source, secret=['s'])['status'], 'different' if differs else 'independent'
            )

    def test_cli_status_and_fresh_files(self):
        with tempfile.TemporaryDirectory() as work:
            for i, (text, status) in enumerate([(PAIR, 0), (LEAK, 1)]):
                src = Path(work) / 'source.aid'
                src.write_text(text)
                out = Path(work) / f'{i}.json'
                smt = Path(work) / f'{i}.smt2'
                args = [
                    'independent',
                    str(src),
                    '--secret',
                    'priv',
                    '--local',
                    'local',
                    '--smt2',
                    str(smt),
                    '-o',
                    str(out),
                ]
                self.assertEqual(main(args), status)
                previous = out.read_bytes()
                self.assertEqual(
                    json.loads(previous)['relation']['sha256'], sha256(smt.read_bytes()).hexdigest()
                )
                with patch('sys.stderr'):
                    self.assertEqual(main(args), 1)
                self.assertEqual(previous, out.read_bytes())
