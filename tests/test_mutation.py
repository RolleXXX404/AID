"""Small independent controls for the optional mutation and replay commands."""

from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from check import compile_source
from mutation_model import Inconclusive, compare, paired
from mutation_sites import Body, Candidate, Edit, OPERATORS
from semantic_verify import analyze, jobs, replay
from solver_bridge import SolverError
from test_before import ORDER_AB, SNAPSHOT, FRAME, source, LAB
from verification.frame_gate import check_full

ROOT = Path(__file__).resolve().parents[1]
PLAN = json.loads((LAB / 'framegate.json').read_text(encoding='ascii'))
SAME = 'proc f(x:u32)->u32 uses[] ensures [result==x] {if x<4{return x;}return x;}'
ALT = 'proc f(x:u32)->u32 uses[] {if x<4{return 1;}return 0;}'
POST = """proc push(q:slot<u32,1>,x:u32)->u32 uses[publish(q) on 0]
ensures [published(q) && q[0]==x] {stage q[0]=x;publish q->0;}"""
GROUP = """proc f(a:slot<u32,1>,b:receipt<u32,1>)->u32
uses[publish(a) on 0,read(b),consume(b) on 0] ordered[a,b]{
    stage a[0]=b[0];finish[publish a,consume b]->0;
}"""


class MutationTests(unittest.TestCase):
    def test_incomplete_frame_scan_is_not_a_changed_plan_result(self):
        complete = analyze(ALT, operators=['invert'])
        self.assertEqual(complete['status'], 'complete')
        check_full(complete, complete, 'different')
        expired = analyze(ALT, operators=['invert'], budget_ms=0)
        with self.assertRaisesRegex(ValueError, 'incomplete.*analysis time budget'):
            check_full(complete, expired, 'different')
        with self.assertRaisesRegex(ValueError, 'plan result changed'):
            check_full(complete, complete, 'contract_rejected')

    def test_only_body_and_correlated_selections(self):
        ops = set()
        for src in (source('FrameGate'), FRAME, ORDER_AB, SAME):
            m = compile_source(src)
            body = Body(src, m, next(iter(m.exports)))
            for variant in body.generate():
                changed = body.apply(variant)
                self.assertNotEqual(changed, src)
                self.assertTrue(changed.startswith(src[: body.start]))
                self.assertTrue(changed.endswith(src[body.end :]))
                ops.add(variant.operator)
            if 'queue_frame' in src:
                selected, cut = jobs(body, PLAN, OPERATORS)
                self.assertFalse(cut)
                self.assertEqual(len(selected), 7)
                for job, spec in zip(selected, PLAN['cases'], strict=True):
                    self.assertEqual(body.apply(job.change), src.replace(*spec['change']))
            with self.assertRaises(ValueError):
                body.apply(Candidate('limit', (Edit(0, 1, 'X'),)))
        self.assertEqual(ops, set(OPERATORS))

    def test_comments_are_not_mutation_sites(self):
        src = '// acquire(s)\n' + SAME.replace('if x<4', '// if x<4 {return 1;}\nif x<4')
        b = Body(src, compile_source(src), 'f')
        items = list(b.generate(['invert']))
        self.assertEqual(len(items), 1)
        self.assertEqual(b.describe(items[0])[0]['start']['line'], 3)
        self.assertIn('// if x<4', b.apply(items[0]))

    def test_static_rejection_and_contract_failure_are_distinct(self):
        r = analyze(POST, operators=['finish', 'publish'])
        self.assertEqual(r['status'], 'complete')
        self.assertEqual(r['counts']['contract_rejected'], 2)
        self.assertEqual(r['counts']['static_rejected'], 1)
        for item in r['mutations']:
            self.assertTrue(replay(r, item['id'])['verified'])
            if item['classification'] == 'contract_rejected':
                proof = item['counterexamples']['python']
                self.assertEqual(proof['recheck']['queries'], 1)
                self.assertIn('slots', proof['changed'])
        # Changing the complete group and outcome coherently can be a
        # type-correct alternative. Partial changes must not count as kills.
        r = analyze(GROUP, operators=['finish'])
        self.assertEqual((r['counts']['different'], r['counts']['static_rejected']), (1, 3))
        diff = next(m['witness'] for m in r['mutations'] if m['classification'] == 'different')
        self.assertIn('actions', diff['changed'])
        self.assertIn('cursors', diff['changed'])

    def test_acquire_swap_and_proof_order(self):
        for text, kind in ((ORDER_AB, 'different'), (SNAPSHOT, 'contract_rejected')):
            r = analyze(text, operators=['acquire_swap'])
            self.assertEqual(r['counts'][kind], 1)
            item = r['mutations'][0]
            key = item['witness'] if kind == 'different' else item['counterexamples']['python']
            self.assertEqual(key['original']['acquire_order'], ['epoch', 'payload'])
            self.assertEqual(key['mutant']['acquire_order'], ['payload', 'epoch'])
            self.assertTrue(replay(r, item['id'])['verified'])

    def test_equivalent_requires_unsat_and_a_nonempty_domain(self):
        report = analyze(SAME)
        self.assertGreater(report['counts']['equivalent'], 0)
        self.assertEqual(len(report['mutations']), report['counts']['equivalent'])
        for item in report['mutations']:
            self.assertEqual(item['relation']['queries'], 2)
            self.assertTrue(replay(report, item['id'])['verified'])
        with patch('mutation_model.solver_bridge.solve', side_effect=SolverError('unknown')):
            r = analyze(ALT, operators=['invert'])
        self.assertEqual(r['counts']['UNKNOWN'], 1)
        self.assertEqual(r['status'], 'UNKNOWN')
        with self.assertRaises(Inconclusive):
            replay(r, r['mutations'][0]['id'])

    def test_witness_tampering_is_rejected(self):
        report = analyze(ALT, operators=['invert'])
        self.assertEqual(report['counts']['different'], 1)
        item = report['mutations'][0]
        self.assertTrue(replay(report, item['id'])['verified'])
        for action in ('trace', 'text', 'span', 'hash'):
            bad = deepcopy(report)
            m = bad['mutations'][0]
            if action == 'trace':
                m['witness']['mutant']['result'] ^= 1
            if action == 'text':
                bad['source'] += ' '
            if action == 'span':
                m['edits'][0]['start']['column'] += 1
            if action == 'hash':
                m['mutant_sha256'] = 'bad'
            with self.subTest(case=action), self.assertRaises(ValueError):
                replay(bad, item['id'])

    def test_different_signals_use_the_same_inputs(self):
        src = """proc f(a:signal<u32>,b:signal<u32>,n:u32)->u32 uses[acquire(a),acquire(b)]{
            if n==0{let t=acquire(a);}else{let v=acquire(b);}return acquire(a);}"""
        # Reordering mutually exclusive static sites is harmless.
        other = src.replace(
            'if n==0{let t=acquire(a);}else{let v=acquire(b);}',
            'if n!=0{let v=acquire(b);}else{let t=acquire(a);}',
        )
        a, b = map(compile_source, (src, other))
        self.assertEqual(compare(a, b, 'f')[0], 'equivalent')
        for n, x, y, z in product((0, 1), repeat=4):
            self.assertFalse(paired(a, b, 'f', [{'reads': [x, y]}, z, n])['changed'])
        # The second value is not a copy of the first observation.
        swapped = other.replace('return acquire(a);', 'return acquire(b);')
        result, pair, _ = compare(a, compile_source(swapped), 'f')
        self.assertEqual(result, 'different')
        self.assertIn('acquire_order', pair['changed'])

    def test_data_writes_and_discarded_inputs(self):
        for src in (
            'record R{x:u32;}proc f(c:edit R,k:u32)->u32 uses[write(c)]{if k<4{c.x=5;}return 0;}',
            'proc f(a:view<u32,1>,k:u32)->u32 uses[read(a)]{if k<4{let x=a[0];}return 0;}',
        ):
            r = analyze(src, operators=['invert'])
            self.assertEqual(r['counts']['different'], 1)
            self.assertIn('events', r['mutations'][0]['witness']['changed'])

    def test_helpers_and_preconditions_are_independent(self):
        src = 'fn id(n:u32)->u32=n;fn g(n:u32)->u32=id(id(n));proc f(x:u32)->u32 uses[]{if x<3{return g(0);}return 0;}'
        self.assertEqual(analyze(src, operators=['invert'])['counts']['equivalent'], 1)
        self.assertEqual(
            analyze(src.replace('g(0)', 'g(1)'), operators=['invert'])['counts']['different'], 1
        )
        src = 'fn s(n:u32)->u32 requires [n<4]=n;proc f(x:u32)->u32 uses[]{guard x<4 else return 0;return s(x);}'
        r = analyze(src, operators=['invert'])
        self.assertEqual(r['counts']['contract_rejected'], 1)
        self.assertEqual(r['mutations'][0]['frontends']['python']['code'], 'E76')
        self.assertTrue(replay(r, r['mutations'][0]['id'])['verified'])

    def test_budgets_and_missing_plan_do_not_succeed(self):
        for options in (dict(max_mutants=0), dict(budget_ms=0)):
            r = analyze(ALT, **options)
            self.assertEqual(len(r['mutations']), r['counts']['UNKNOWN'])
            self.assertEqual(r['status'], 'UNKNOWN')
        self.assertEqual(analyze(ALT, operators=['finish'])['status'], 'UNKNOWN')
        with self.assertRaises(ValueError):
            analyze(ALT, plan=PLAN)
        with self.assertRaises(ValueError):
            analyze(ALT, timeout=0)

    def test_limitations_must_not_look_like_equivalence(self):
        src = (
            'record R{x:u32;}fn read_x(r:loan R)->u32 uses[read(r)]=r.x;'
            'proc f(x:u32,r:loan R)->u32 uses[read(r)]{if x<1{return read_x(&r);}return 0;}'
        )
        report = analyze(src, operators=['invert'])
        self.assertEqual(report['counts']['UNKNOWN'], 1)
        self.assertIn('loans', report['mutations'][0]['reason'])

    def test_incomplete_solver_cannot_authorize_a_replay(self):
        report = analyze(SNAPSHOT, operators=['acquire_swap'])
        model = report['mutations'][0]['frontends']['python']['counterexample']
        model['observations']['epoch'] = ['4294967296']
        with self.assertRaises(ValueError):
            replay(report, 'M0001')

    def test_comparison_agrees_with_a_finite_oracle(self):
        # All choices and returned values depend only on low bits. Equal input
        # streams and all 2^5 bit histories cover the whole projection.
        src = (
            'proc f(a:signal<u32>,b:signal<u32>,x:u32)->u32 uses[acquire(a),acquire(b)]{'
            'if (x&1)==0{let t=acquire(a);}else{let t=acquire(b);}return acquire(a)&1;}'
        )
        left = compile_source(src)
        for condition, sig, mask in product(('==', '!='), ('a', 'b'), (0, 1)):
            body = src.replace('==', condition).replace(
                'return acquire(a)&1', f'return acquire({sig})&{mask}'
            )
            right = compile_source(body)
            actual = compare(left, right, 'f')[0]
            changes = [
                paired(left, right, 'f', [{'reads': [a, b]}, {'reads': [c, d]}, x])['changed']
                for a, b, c, d, x in product((0, 1), repeat=5)
            ]
            self.assertEqual(actual, 'different' if any(changes) else 'equivalent')

    def test_cli_writes_new_files_and_replays(self):
        with tempfile.TemporaryDirectory() as tmp:
            src, report = Path(tmp) / 'input file.aid', Path(tmp) / 'results.json'
            src.write_text(ALT, encoding='utf-8')
            cmd = [sys.executable, '-B', ROOT / 'aidc.py']
            task = [*cmd, 'verify', '--mutate', src, '--operator', 'invert', '--summary', '-o', report]
            result = subprocess.run(task, capture_output=True, timeout=30)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn(b'different=1', result.stdout)
            before = report.read_bytes()
            self.assertNotEqual(subprocess.run(task, capture_output=True, timeout=30).returncode, 0)
            self.assertEqual(before, report.read_bytes())
            proof = json.loads(
                subprocess.check_output([*cmd, 'replay', report, '--case', 'M0001'], timeout=30)
            )
            self.assertTrue(proof['verified'])
            q = subprocess.run(
                [*cmd, 'verify', src, '--mutate', '--budget-ms', '0'], capture_output=True, timeout=30
            )
            self.assertEqual(q.returncode, 2)
            self.assertEqual(json.loads(q.stdout)['status'], 'UNKNOWN')
            self.assertEqual(src.read_text(encoding='utf-8'), ALT)
