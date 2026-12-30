"""General controls, independent of the optional external projects."""

from copy import deepcopy
from itertools import permutations
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from check import compile_source
from mutation_model import Inconclusive
from mutation_sites import Body, OPERATORS, digest
from semantic_verify import analyze, jobs, replay
from solver_bridge import Unknown


THREE = """module link {
    const ONE: u32 = 1;
    pub error Refusal: u32 { Ok=0; Stale=1; Short=2; Full=3; }
    pub proc process(s:signal<u32>, a:view<u32,2>, x:u32)->Refusal
        uses [acquire(s),read(a)] ensures [reads(s) == 1] {
        let version = acquire(s);
        guard version == x else return Refusal.Stale;
        // A comment with guard, else, and a semicolon ;
        let n = a[1];
        let size = n & 255;
        guard size >= ONE else { return Refusal.Short; }
        let end: u32 = add_checked(x, ONE)
            else return Refusal.Full;
        return Refusal.Ok;
    }
}"""
STORES = """module codec {
    const LAST:u32 = 3;
    pub proc fill(dst:edit view<u64,2>, tick:signal<u64>)->u32
        uses [write(dst), acquire(tick)] {
        edit dst as output {
            for word in 1..LAST {
                store output[word - 1] = acquire(tick); // not dst[0]=0;
            }
        }
        return 2;
    }
}"""


def simple(body):
    return 'proc f(x:u32,y:u32)->u32 uses [] { ' + body + ' return 0; }'


def generated(src, operator):
    module = compile_source(src)
    body = Body(src, module, next(iter(module.exports)))
    return body, list(body.generate((operator,)))


class PriorityTests(unittest.TestCase):
    def test_public_example_and_stricter_requirements(self):
        source = (Path(__file__).resolve().parents[1] / 'verification/lab/Coverage.aid').read_text('ascii')
        extra = """result == Copy.WrongSize || result == Copy.Wrap => enabled != 0,
                   result == Copy.Wrap => count == 3,
                   result == Copy.Done => dst[1] == src[1] && dst[2] == src[2],"""
        strong = source.replace('ensures [', 'ensures [' + extra)
        for src, rejections in ((source, 4), (strong, 17)):
            r = analyze(src, operators=['priority', 'store_bit'])
            self.assertEqual(r['status'], 'complete')
            self.assertEqual(r['counts']['different'], 17 - rejections)
            self.assertEqual(r['counts']['contract_rejected'], rejections)
            self.assertEqual([m['operator'] for m in r['mutations']], ['priority'] * 5 + ['store_bit'] * 12)
            for key in ('M0001', 'M0006', 'M0010'):
                self.assertTrue(replay(r, key)['verified'])
        self.assertEqual(compile_source(source).ir, compile_source(strong).ir)

    def test_priority_and_all_conflict_subsets(self):
        r = analyze(THREE, operators=['priority'])
        self.assertEqual(r['status'], 'complete')
        self.assertEqual(r['counts']['different'], 5)
        self.assertEqual(
            {tuple(m['site']['order']) for m in r['mutations']},
            set(permutations((1, 2, 3))) - {(1, 2, 3)},
        )
        for m in r['mutations']:
            self.assertIn('result', m['witness']['changed'])
            self.assertEqual([x['failed'] for x in m['conflicts']], [[1, 2], [1, 3], [2, 3], [1, 2, 3]])
            for row in m['conflicts']:
                self.assertEqual(row['status'], 'reachable')
                self.assertEqual(row['query']['queries'], 3)
                args = row['witness']['input']
                word = args[0]['reads'][0]
                self.assertEqual(len(args[0]['reads']), 1)
                flags = (word != args[2], (args[1][1] & 255) == 0, args[2] == 2**32 - 1)
                self.assertEqual(row['failed'], [i + 1 for i, yes in enumerate(flags) if yes])
                for which, order in [('original', [1, 2, 3]), ('mutant', m['site']['order'])]:
                    out = row['witness'][which]
                    self.assertEqual(out['acquire_order'], ['s'])
                    self.assertEqual(out['result'], next(k for k in order if k in row['failed']))
        m = r['mutations'][3]
        self.assertTrue(replay(json.loads(json.dumps(r)), m['id'])['verified'])

    def test_refusal_precedence_is_an_explicit_author_requirement(self):
        src = simple('guard x != 0 else return 1; guard y != 0 else return 2;')
        strong = src.replace('uses []', 'uses [] ensures [x==0 => result==1]')
        r = analyze(strong, operators=['priority'])
        self.assertEqual(r['counts']['contract_rejected'], 1)
        m = r['mutations'][0]
        self.assertEqual(m['frontends']['python']['code'], 'E72')
        self.assertEqual(m['conflicts'][0]['witness']['input'], [0, 0])
        self.assertTrue(replay(r, m['id'])['verified'])

    def test_unreachable_and_read_only_difference(self):
        src = simple('guard x != 1 else return 1; guard x != 2 else return 2;')
        r = analyze(src, operators=['priority'])
        self.assertEqual(r['counts']['equivalent'], 1)
        m = r['mutations'][0]
        self.assertEqual(m['conflicts'][0]['status'], 'unreachable')
        self.assertNotIn('witness', m['conflicts'][0])
        self.assertTrue(replay(r, m['id'])['verified'])
        src = """proc pick(a:view<u32,2>)->u32 uses[read(a)] {
         guard a[0]!=1 else return 1; guard a[0]!=2 else return 2; return 0;}"""
        r = analyze(src, operators=['priority'])
        self.assertEqual(r['counts']['different'], 1)
        m = r['mutations'][0]
        self.assertEqual(m['conflicts'][0]['status'], 'unreachable')
        self.assertEqual(m['witness']['changed'], ['events'])

    def test_no_lifetime_dataflow_or_effect_barriers_crossed(self):
        for src in (
            simple('let m=add_checked(x,1) else return 1; guard m!=y else return 2;'),
            simple('let v=x&255; guard v!=0 else return 1; guard y!=v else return 2;'),
            simple('guard x!=0 else return 1; let unused=x; guard y!=0 else return 2;'),
            simple('guard x!=0 else return 1; guard y!=0 else return 1;'),
            simple('guard x!=0 else return 1; guard x-1!=y else return 2;'),
            simple('guard x!=0 else return 1; if y==0 {return 2;}'),
            """proc f(x:u32,s:signal<u32>)->u32 uses[acquire(s)]{
                 guard x!=0 else return 1; let v=acquire(s); guard v!=0 else return 2; return 0;}""",
            """proc f(x:u32,s:signal<u32>)->u32 uses[acquire(s)]{
                 guard x!=0 else return 1; guard acquire(s)!=0 else return 2; return 0;}""",
            """proc f(x:u32,a:edit view<u32,1>)->u32 uses[write(a)]{
                 guard x!=0 else return 1; edit a as t { store t[0]=0; }
                 guard x!=1 else return 2; return 0;}""",
            """proc f(x:u32,a:edit view<u32,1>)->u32 uses[write(a)]{
                 guard x!=0 else return 1; store a[0]=0;
                 guard x!=1 else return 2; return 0;}""",
        ):
            with self.subTest(src=src):
                self.assertEqual(generated(src, 'priority')[1], [])

    def test_conflict_timeout_and_tampering(self):
        src = simple('guard x!=0 else return 1; guard y!=0 else return 2;')
        r = analyze(src, operators=['priority'])
        m = r['mutations'][0]
        for field in ('order', 'failed', 'answer', 'query', 'missing', 'incomplete', 'unreachable'):
            bad = deepcopy(r)
            first = bad['mutations'][0]
            row = first['conflicts'][0]
            if field == 'order':
                first['site']['order'][1] = True
            elif field == 'failed':
                row['failed'] = [1]
            elif field == 'answer':
                row['witness']['mutant']['result'] = 33
            elif field == 'query':
                row['query']['queries'] = 0
            elif field == 'incomplete':
                first['conflicts'] = []
            elif field == 'unreachable':
                row['status'] = 'unreachable'
            else:
                del first['conflicts']
            with self.subTest(field=field), self.assertRaises(ValueError):
                replay(bad, m['id'])
        import solver_bridge

        original = solver_bridge.solve

        def fail(program, count, names):
            if count == 2:
                raise Unknown(1, 'budget')
            return original(program, count, names)

        with patch('solver_bridge.solve', side_effect=fail):
            expired = analyze(src, operators=['priority'])
            self.assertEqual(expired['status'], 'UNKNOWN')
            self.assertEqual(expired['counts']['UNKNOWN'], 1)
            with self.assertRaises(Inconclusive):
                replay(expired, m['id'])


class StoreBitTests(unittest.TestCase):
    def test_dynamic_read_after_edit_survives_overwrite(self):
        source = """proc pick(dst:edit view<u32,2>, n:u32)->u32 uses[read(dst),write(dst)] {
            guard n<2 else return 99;
            edit dst as d { for i in 0..2 {store d[i]=i;} }
            let saved = dst[n];
            dst[0]=0;
            dst[1]=0;
            return saved;
        }"""
        strong = source.replace('] {', '] ensures [n<2 => result==n] {')
        for src, outcome in ((source, 'different'), (strong, 'contract_rejected')):
            r = analyze(src, operators=['store_bit'])
            self.assertEqual(r['counts'][outcome], 8)
            for item in r['mutations']:
                pair = item.get('witness') or item['counterexamples']['python']
                self.assertEqual(pair['input'][1], item['site']['index'])
                self.assertEqual(pair['changed'], ['result'])
                self.assertEqual(pair['original']['objects']['dst'], [0, 0])
                self.assertEqual(
                    pair['original']['result'] ^ pair['mutant']['result'], 1 << item['site']['bit']
                )
            self.assertTrue(replay(r, 'M0008')['verified'])

    def test_default_framegate_ids_text_and_order_match_ad2e521(self):
        lab = Path(__file__).resolve().parents[1] / 'verification/lab'
        for stem, expected in (
            ('FrameGate', 'b0c9538085e0166d2bc900afe831f1c13acaf062456568e452f3000e1c362cdc'),
            ('FrameGateHistory', 'e987d38d72a86b0524f6ce33b1e460973325e21b85371d6fa90a30c62d3bd16a'),
        ):
            src = (lab / f'{stem}.aid').read_text('utf-8')
            body = Body(src, compile_source(src), 'queue_frame')
            changes, cut = jobs(body, None, OPERATORS)
            self.assertFalse(cut)
            self.assertEqual(len(changes), 83)
            rows = ''.join(
                f'{job.label} {job.change.operator} {digest(body.apply(job.change))}\n' for job in changes
            )
            self.assertEqual(digest(rows), expected)

    def test_shifted_alias_u64_preserves_acquires(self):
        r = analyze(STORES, operators=['store_bit'])
        self.assertEqual(r['counts']['different'], 16)
        for i, m in enumerate(r['mutations']):
            s = m['site']
            self.assertEqual((s['resource'], s['index'], s['bit']), ('dst', i // 8, i % 8 * 8))
            self.assertEqual(s['iterations'][0]['value'], 1 + s['index'])
            pair = m['witness']
            self.assertEqual(pair['changed'], ['objects'])
            out = pair['original']
            self.assertEqual(out['acquire_order'], ['tick', 'tick'])
            expected = out['objects']['dst'].copy()
            expected[s['index']] ^= 1 << s['bit']
            self.assertEqual(pair['mutant']['objects']['dst'], expected)
        self.assertTrue(replay(r, m['id'])['verified'])
        m['site']['bit'] -= 8
        with self.assertRaisesRegex(ValueError, 'site'):
            replay(r, m['id'])

    def test_nested_coordinates_change_one_write(self):
        src = """proc f(dst:edit view<u32,2>)->u32 uses[write(dst)] {
            for j in 0..2 { for i in 0..2 { dst[i]=j; } } return 0;}"""
        r = analyze(src, operators=['store_bit'])
        self.assertEqual(r['counts']['equivalent'], 8)
        self.assertEqual(r['counts']['different'], 8)
        for i, m in enumerate(r['mutations']):
            self.assertEqual([x['value'] for x in m['site']['iterations']], [i // 8, (i // 4) % 2])
            self.assertEqual(m['classification'], 'equivalent' if i < 8 else 'different')
        for index in (0, -1):
            self.assertTrue(replay(r, r['mutations'][index]['id'])['verified'])

    def test_empty_dynamic_compound_and_constant_store_are_excluded(self):
        for loop in (
            'for k in 0..0 { store a[k]=1; }',
            'for k in 0..n limit 2 {store a[k]=1;} else return 1;',
            'for k in 0..2 { a[k] ^= 1; }',
            'for k in 0..2 { store a[1]=k; }',
            'do {for k in 0..2 {store a[k]=1;}} when n>0 limit 2 exhausted return 1;',
        ):
            with self.subTest(loop=loop):
                src = (
                    'proc f(a:edit view<u32,2>, n:u32)->u32 uses[read(a),write(a)]{ '
                    + loop
                    + ' return 0; }'
                )
                self.assertEqual(generated(src, 'store_bit')[1], [])

    def test_legacy_defaults_and_budget(self):
        body, changes = generated(STORES, 'store_bit')
        self.assertEqual(len(changes), 16)
        self.assertTrue(all(c.operator in OPERATORS and c.site is None for c in body.generate()))
        r = analyze(STORES, operators=['priority', 'store_bit'], budget_ms=0)
        self.assertEqual(r['counts']['UNKNOWN'], 16)
        self.assertEqual(r['mutations'][0]['site'], changes[0].site)
        self.assertEqual(r['status'], 'UNKNOWN')
        self.assertEqual(analyze(simple(''), operators=['priority'])['status'], 'UNKNOWN')
