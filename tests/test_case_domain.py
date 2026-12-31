"""Admission is a runtime question about test data, never a proof hypothesis."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from casecheck import evaluate
from check import compile_source
from model import run
from mutation_model import trace
from syntax import AidError
from tool_reports import same

ROOT = Path(__file__).resolve().parents[1]
PAIR = b"""
record Stock { head:u32; delayed:u32; delivered:u32; }
proc order(s:loan Stock)->u32 uses[read(s)] {
    guard s.head>0 else return 1;
    guard s.delayed<=s.head else return 2;
    return 0;
}
proc inventory(s:loan Stock)->u32 uses[read(s)] {
    guard s.head>0 else return 1;
    guard s.delivered==s.head-1 else return 2;
    return 0;
}
proc correct(s:edit Stock, op:u32)->u32 uses[read(s), write(s)] {
    guard op==1 else return 1;
    guard s.delayed!=0 else return 1;
    if s.head==s.delayed { s.head +%= 1; }
    return 0;
}
proc late(s:edit Stock, op:u32)->u32 uses[read(s), write(s)] {
    guard op==1 else return 1;
    guard s.delayed!=0 else return 1;
    s.head +%= 1;
    return 0;
}
"""
INPUT = [dict(head=2, delayed=1, delivered=1), 1]
WORD = b"""
proc left(n:u32)->u32 uses[] {return n;}
proc right(n:u32)->u32 uses[] {return 0;}
proc even(n:u32)->u32 uses[] {return n & 1;}
proc floor(x:u32)->u32 uses[] { guard x >= 5 else return 7; return 0; }
proc reject(n:u32)->u32 uses[] {return 1;}
"""
NAMES = b"""
module m {
    fn hidden(n:u32)->u32 = 0;
    pub proc allow(x:u32, y:u32)->u32 uses[]{ if x<y {return 0;} return 3;}
    pub proc target(y:u32,x:u32)->u32 uses[] {return y;}
}
"""
WORK = b"""
workspace Values{ v:buffer<u32,4>; }
proc test(w:edit Values,x:u32)->u32 uses[read(w), write(w)] { w.v[0]=x;return x;}
proc allowed(w:loan Values)->u32 uses[read(w)] { return w.v[0]; }
proc block(b:loan buffer<u32,4>)->u32 uses[read(b)] { return b[0]; }
"""
TYPED = b"""
enum Red:u32 { A=0; B=1; }
enum Blue:u32 { A=0; B=1; }
record X{ n:u32; }
record Y{ n:u32; }
proc play(s:edit X,code:Red,sig:signal<u32>,v:loan view<u32,3>)->u32
    uses[read(s),write(s),read(v),acquire(sig)]{
    s.n=acquire(sig);
    return v[0];
}
proc nominal(code:Blue)->u32 uses[]{return 0;}
proc raw(code:u32)->u32 uses[]{return 0;}
proc swapped(s:loan Y)->u32 uses[read(s)]{return s.n;}
proc edit(s:edit X)->u32 uses[read(s)]{return 0;}
proc acquire_input(sig:signal<u32>)->u32 uses[acquire(sig)]{return acquire(sig);}
proc bad_count(v:loan view<u32,4>)->u32 uses[read(v)]{return v[0];}
proc bad_kind(v:loan buffer<u32,3>)->u32 uses[read(v)]{return v[0];}
proc good(s:loan X)->u32 uses[read(s)]{return s.n;}
proc wide(code:Red)->u64 uses[]{return 0;}
proc named(code:Red)->Red uses[]{return code;}
fn internal_only(n:u32)->u32=n;
"""


class Predicates(unittest.TestCase):
    def test_each_reduction_respects_laws_before_comparison(self):
        def compare(**extra):
            return evaluate(PAIR, 'correct', against='late', count=1, args=INPUT, **extra)

        m = compile_source(PAIR.decode())
        uncontrolled = compare()
        self.assertNotIn('where', uncontrolled)
        state = uncontrolled['reduced']['args'][0]
        self.assertNotEqual(run(m, 'order', [state])['result'], 0)
        limited = compare(where=['order'])
        state = limited['reduced']['args'][0]
        self.assertNotEqual(run(m, 'inventory', [state])['result'], 0)
        with patch('casecheck.trace', wraps=trace) as invoke:
            safe = compare(where=['order', 'inventory'])
        self.assertEqual(safe['status'], 'difference')
        self.assertEqual(safe['reduced']['args'], INPUT)
        self.assertEqual(safe['difference']['results'], [0, 0])
        self.assertEqual(safe['difference']['path'], ['objects', 's', 'head'])
        self.assertTrue(all(x['rejected_shrinks'] > 0 for x in safe['where']))
        self.assertGreater(invoke.call_count, 0)
        for actual in invoke.call_args_list:
            state = actual.args[2][0]
            self.assertEqual([run(m, key, [state])['result'] for key in ('order', 'inventory')], [0, 0])
        self.assertEqual(INPUT, [dict(head=2, delayed=1, delivered=1), 1])
        self.assertEqual(
            compare(where=['order', 'inventory'], max_shrinks=1)['shrink']['status'], 'unknown'
        )

    def test_filters_on_generation_replay_and_reference(self):
        opts = dict(count=12, where=['even', 'floor(n)'], seed=8, ranges={'n': (0, 51)})
        r = evaluate(WORD, 'left', **opts)
        self.assertTrue(same(r, evaluate(WORD, 'left', **opts)))
        self.assertEqual(r['status'], 'generated')
        self.assertEqual(r['checked'], 12)
        self.assertGreater(r['drawn'], r['checked'])
        self.assertEqual(r['drawn'], 12 + sum(x['rejected'] for x in r['where']))
        self.assertTrue(all(q['args'][0] >= 5 and q['args'][0] % 2 == 0 for q in r['cases']))
        ref = WORD.replace(b'return n & 1;', b'return 1;')
        case = evaluate(WORD, 'left', against='right', reference=ref, **opts)
        self.assertEqual(case['status'], 'difference')
        self.assertEqual(case['reduced']['args'], [6])
        with self.assertRaisesRegex(ValueError, 'floor=7'):
            evaluate(WORD, 'left', count=1, args=[4], where=['floor(n)'])

    def test_cutoffs_and_bad_inputs_do_not_pass(self):
        for opts, reason, limit in [
            (dict(max_draws=4), 'draws', 4),
            (dict(max_words=3), 'input_words', 3),
            (dict(max_draws=1), 'draws', 1),
        ]:
            with patch('casecheck.trace', side_effect=AssertionError):
                r = evaluate(WORD, 'left', against='right', count=3, where=['reject'], **opts)
            self.assertEqual(
                (r['status'], r['cutoff'], r['drawn'], r['checked']), ('unknown', reason, limit, 0)
            )
            self.assertNotIn('reduced', r)
            self.assertFalse(r['proves_equivalence'])
        partial = evaluate(WORD, 'left', count=4, where=['even'], max_draws=3)
        self.assertEqual(partial['status'], 'unknown')
        self.assertTrue(0 < partial['checked'] < 4)
        self.assertNotIn('cases', partial)
        for bad in [
            None,
            'floor',
            ['floor'],
            ['even', 'even(n)'],
            ['invisible'],
            ['x;'],
            ['even()'],
            ['even(x)'],
            ['even(n,n)'],
            ['even(n+1)'],
            [1],
            ['even(n.)'],
        ]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                evaluate(WORD, 'left', where=bad)
        for opts in [
            dict(max_draws=3),
            dict(max_draws=True, where=['even']),
            dict(where=['even'], max_draws=-2),
            dict(where=['even'], max_draws=2, count=1, args=[2]),
        ]:
            with self.assertRaises(ValueError):
                evaluate(WORD, 'left', **opts)

    def test_visibility_and_argument_order(self):
        for name in ('m::allow', 'm::allow(x, y)'):
            r = evaluate(NAMES, 'm::target', count=1, args=[8, 3], where=[name])
            self.assertEqual(r['cases'][0]['output']['result'], 8)
        for bad in ['m::allow(y,x)', 'm::hidden(x)', 'aidm_1_m_5_allow(x,y)']:
            with self.assertRaises(ValueError):
                evaluate(NAMES, 'm::target', count=1, args=[8, 3], where=[bad])
        with self.assertRaisesRegex(AidError, 'E72'):
            evaluate(
                WORD.replace(b'uses[] {return n;}', b'uses[] ensures[result!=n] {return n;}'),
                'left',
                where=['reject'],
            )

    def test_workspaces_and_projected_buffers(self):
        args = [dict(v=[0, 3, 2, 1]), 21]
        r = evaluate(WORK, 'test', count=1, args=args, where=['allowed', 'block(w.v)'])
        self.assertEqual(r['cases'][0]['output']['objects']['w']['v'], [21, 3, 2, 1])
        self.assertEqual(args[0]['v'][0], 0)
        for invalid in ('block(w)', 'allowed(w.v)', 'test'):
            with self.assertRaises(ValueError):
                evaluate(WORK, 'test', count=1, args=args, where=[invalid])

    def test_types_and_ownership(self):
        args = [dict(n=0), 1, {'reads': [17]}, [3, 2, 1]]
        r = evaluate(TYPED, 'play', count=1, args=args, where=['good'])
        self.assertEqual(r['cases'][0]['output']['observations'], {'sig': [17]})
        for name in (
            'nominal',
            'raw',
            'swapped',
            'edit',
            'acquire_input',
            'bad_count',
            'bad_kind',
            'wide',
            'named',
            'internal_only',
        ):
            with self.subTest(name=name), self.assertRaises(ValueError):
                evaluate(TYPED, 'play', count=1, args=args, where=[name])

    def test_cli_replays_only_same_filter_and_diagnostic(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            src = folder / 'test.aid'
            src.write_bytes(PAIR)
            p = folder / 'report.json'
            cmd = [
                sys.executable,
                '-B',
                ROOT / 'aid',
                'cases',
                src,
                '--proc',
                'correct',
                '--against',
                'late',
                '--where',
                'order',
                '--where',
                'inventory',
                '--args',
                json.dumps(INPUT),
            ]

            def call(code, *args):
                proc = subprocess.run([*cmd, *args], capture_output=True, timeout=30)
                self.assertEqual(proc.returncode, code, proc.stderr)
                self.assertNotIn(b'Traceback', proc.stderr)
                return proc

            call(1, '-o', p)
            self.assertTrue(json.loads(call(1, '--replay', p).stdout)['reproduced'])
            report = json.loads(p.read_bytes())
            cmd[cmd.index('inventory')] = 'order(s)'
            call(2, '--replay', p)
            cmd[cmd.index('order(s)')] = 'inventory'
            report['where'][0]['rejected_shrinks'] = False
            p.write_text(json.dumps(report))
            call(2, '--replay', p)
            p.unlink()
            cmd[-1] = json.dumps([{'head': 1, 'delayed': 2, 'delivered': 0}, 1])
            self.assertIn(b'order=2', call(2, '-o', p).stderr)
            self.assertFalse(p.exists())
