"""Reproducible type-aware generation, differential execution and reduction."""

from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from casecheck import evaluate, difference
from check import compile_source
from library.cases import normalize, shape, words, Word, reductions
from model import run
from syntax import AidError
from tool_reports import parse, same

ROOT = Path(__file__).resolve().parents[1]
REWIND = (ROOT / 'examples/models/rewind.aid').read_bytes()
FIELDS = {'s.turn': (0, 5), 's.saved': (0, 5), 's.credits': (0, 3), 'action': (0, 2)}
ROW = b"""proc last(a:loan view<u32,8>)->u32 uses[read(a)] {return a[7];}
proc first(a:loan view<u32,8>)->u32 uses[read(a)] {return a[0];}"""
READS = b"""proc twice(s:signal<u32>,n:u32)->u32 uses[acquire(s)]{
    let x=acquire(s);
    if x==0 {return acquire(s);}
    return n;
}
proc once(s:signal<u32>,n:u32)->u32 uses[acquire(s)]{
    let x=acquire(s); return n;
}"""
ORDER = b"""proc left(a:signal<u64>,b:signal<u32>)->u32 uses[acquire(a),acquire(b)]{
    let x=acquire(a);let y=acquire(b);return 0;
}
proc right(a:signal<u64>,b:signal<u32>)->u32 uses[acquire(a),acquire(b)]{
    let y=acquire(b);let x=acquire(a);return 0;
}"""
SLOTS = b"""record Note {tag:u64; flags:u32;}
proc send(q:slot<Note>,n:u32)->u32 uses[publish(q) on 0] {
    stage q.tag=0; stage q.flags=n; publish q->0;
}
proc abort(q:slot<Note>,n:u32)->u32 uses[publish(q) on 1] {cancel q->0;}"""
DOMAINS = b"""value class Region(val lane:u32) in 4..12;
enum Mode:u32 {Zero=0;Far=42;Max=4294967295;}
record Pair {left:i32; right:u64;}
proc check_input(region:Region,mode:Mode,a:loan view<Pair,2>,b:i64)->u32
uses[read(a)] {return region.lane;}"""
FP = b"""proc keep(x:f32)->f32 uses[fp]{return x;}
proc reverse(x:f32)->f32 uses[fp]{return -x;}"""


def compare(raw, left, right, args, **kw):
    return evaluate(raw, left, against=right, count=1, args=args, **kw)


class GeneratedCases(unittest.TestCase):
    def test_seed_domains_ranges_and_exact_replay(self):
        options = dict(seed=984, count=32, ranges={'a.left': (-5, 5), 'mode': (1, 43)})
        report = evaluate(DOMAINS, 'check_input', **options)
        self.assertTrue(same(report, evaluate(DOMAINS, 'check_input', **options)))
        self.assertFalse(
            same(report['cases'], evaluate(DOMAINS, 'check_input', **dict(options, seed=985))['cases'])
        )
        self.assertFalse(report['proves_equivalence'])
        m = compile_source(DOMAINS.decode())
        signed = set()
        for case in report['cases']:
            region, mode, records, b = case['args']
            self.assertTrue(4 <= region < 12)
            self.assertEqual(mode, 42)
            self.assertIsNot(records[0], records[1])
            self.assertTrue(all(-5 <= r['left'] < 5 and 0 <= r['right'] < 2**64 for r in records))
            self.assertEqual(run(m, 'check_input', case['args'])['result'], case['output']['result'])
            signed.add(b)
        self.assertTrue({0, -(2**63), 2**63 - 1} <= signed)
        self.assertEqual(report['checked'], 32)
        for ranges in [{'region': (3, 10)}, {'mode': (1, 42)}, {'z': (0, 3)}, {'b': (4, 4)}]:
            with self.assertRaises(ValueError):
                evaluate(DOMAINS, 'check_input', ranges=ranges)

    def test_signed_float_zero_infinities_and_nan_class(self):
        rows = evaluate(FP, 'keep', count=12)['cases']
        values = [row['args'][0] for row in rows]
        self.assertTrue(
            {'0x00000000', '0x80000000', '0x7f800000', '0xff800000', '0x7f800001'} <= set(values)
        )
        witness = compare(FP, 'keep', 'reverse', ['0x80000000'])
        self.assertEqual(witness['status'], 'difference')
        self.assertEqual(witness['reduced']['args'], ['0x80000000'])
        self.assertEqual(witness['difference']['order'], 'same number')
        self.assertEqual(compare(FP, 'keep', 'reverse', ['nan'])['status'], 'sampled')
        with self.assertRaises(ValueError):
            parse(b'1e9999')
        with self.assertRaises(ValueError):
            evaluate(FP, 'keep', ranges={'x': (-1, 1)})

    def test_rewind_case_reduces_the_same_object_field(self):
        r = evaluate(REWIND, 'play', against='refund', ranges=FIELDS, count=32, seed=5)
        self.assertEqual(r['status'], 'difference')
        self.assertEqual(r['difference']['path'], ['objects', 's', 'credits'])
        self.assertEqual(r['reduced']['args'], [dict(turn=1, saved=0, credits=1), 1])
        self.assertEqual(r['shrink']['status'], 'local')
        self.assertLess(r['checked'], 32)
        self.assertEqual(r['reduced']['left']['result'], r['reduced']['right']['result'])
        original = r['original']['args']
        for variant in (r['original'], r['reduced']):
            self.assertTrue(same(difference(variant['left'], variant['right'], 'effects'), r['difference']))
        limited = compare(REWIND, 'play', 'refund', original, max_shrinks=1)
        self.assertEqual(limited['shrink']['status'], 'unknown')
        self.assertEqual(limited['shrink']['attempts'], 1)
        self.assertEqual(limited['status'], 'difference')
        plain = compare(REWIND, 'play', 'refund', original, max_shrinks=0)
        self.assertEqual(plain['original'], plain['reduced'])
        self.assertEqual(compare(REWIND, 'play', 'refund', original, observe='result')['status'], 'sampled')

    def test_fixed_size_blocks_are_neutralized_not_shortened(self):
        args = [[53, 66, 77, 88, 99, 111, 222, 333]]
        r = compare(ROW, 'last', 'first', args)
        final = r['reduced']['args'][0]
        self.assertEqual(len(final), 8)
        self.assertEqual(final, [1, 0, 0, 0, 0, 0, 0, 2])
        self.assertEqual(args, r['original']['args'])
        self.assertEqual(r['shrink']['status'], 'local')
        m = compile_source(ROW.decode())
        spec = shape(m.procs['last'], {}, {})
        self.assertEqual(words(spec), 8)
        for candidate in reductions(spec, [final]):
            self.assertEqual(normalize(spec, candidate), candidate)
            self.assertNotEqual(
                compare(ROW, 'last', 'first', candidate, max_shrinks=0).get('difference'), r['difference']
            )
        with self.assertRaises(ValueError):
            compare(ROW, 'last', 'first', [[1]])

    def test_signals_preserve_reachability_and_order(self):
        args = [dict(reads=[0, 77, 66, 44]), 0]
        r = compare(READS, 'twice', 'once', args)
        self.assertEqual(r['reduced']['args'], [dict(reads=[0, 1]), 0])
        self.assertEqual(r['reduced']['left']['observations'], {'s': [0, 1]})
        self.assertEqual(r['reduced']['right']['observations'], {'s': [0]})
        with self.assertRaises(ValueError):
            compare(READS, 'twice', 'once', [dict(reads=[0]), 0])
        order = evaluate(ORDER, 'left', against='right', count=10)
        self.assertEqual(order['difference']['path'], ['acquire_order', 0])
        self.assertEqual(order['reduced']['left']['acquire_order'], ['a', 'b'])
        self.assertEqual(order['reduced']['right']['acquire_order'], ['b', 'a'])
        self.assertEqual(evaluate(ORDER, 'left', against='right', observe='result')['status'], 'sampled')

    def test_resource_dispositions_and_wrap(self):
        item = {'tail': 4294967295, 'next': 0, 'row': dict(tag=11, flags=7)}
        report = compare(SLOTS, 'send', 'abort', [item, 64])
        self.assertEqual(report['difference']['path'], ['actions', 0, 'action'])
        self.assertEqual(report['original']['left']['slots']['q']['row']['flags'], 64)
        self.assertEqual(report['original']['left']['cursors']['q']['final'], 0)
        self.assertEqual(report['original']['right']['cursors']['q']['final'], 4294967295)
        for case in ('original', 'reduced'):
            q = report[case]['args'][0]
            self.assertEqual(q['next'], (q['tail'] + 1) % 2**32)

    def test_no_proof_from_a_sample_or_a_budget_cut(self):
        cut = evaluate(ROW, 'last', against='first', count=2, max_words=15)
        self.assertEqual((cut['status'], cut['cutoff'], cut['checked']), ('unknown', 'input_words', 0))
        self.assertNotIn('original', cut)
        self.assertEqual(evaluate(ROW, 'last', against='last')['status'], 'sampled')
        with self.assertRaises(ValueError):
            evaluate(ROW, 'last', reference=ROW.replace(b'<u32,8>', b'<u32,9>'))
        with self.assertRaisesRegex(AidError, 'E24'):
            evaluate(ROW, 'last', reference=ROW.replace(b'a[7]', b'a[8]'))
        for param in [{'seed': -1}, {'seed': 2**64}, {'count': 0}, {'max_shrinks': -1}, {'max_words': 0}]:
            with self.assertRaises(ValueError):
                evaluate(ROW, 'last', **param)

    def test_worker_group_and_signal_examples(self):
        for file, name in [
            ('systems/workspace', 'advance'),
            ('systems/retry', 'try_offer'),
            ('contracts/relay', 'relay'),
        ]:
            source = (ROOT / 'examples' / (file + '.aid')).read_bytes()
            p = compile_source(source.decode()).exports[name]
            rows = evaluate(source, name, count=4)['cases']
            for row in rows:
                spec = shape(p, Counter(ready=4), {})
                self.assertEqual(normalize(spec, row['args']), row['args'])
                self.assertIn('result', row['output'])
        self.assertEqual(len(evaluate(source, name, count=3)['cases']), 3)

    def test_candidate_word_order_is_strict(self):
        from library.cases import shrink

        pair = (Word(0, 100), Word(0, 100))
        reduced, stats = shrink(pair, [85, 80], lambda p: abs(p[0] - p[1]) == 5, 256)
        self.assertEqual((reduced, stats['status']), ([0, 5], 'local'))
        for typ in (
            Word(-8, 7),
            Word(5, 13),
            Word(-12, -2),
            Word(0, 7, variants=(('A', 1), ('B', 5), ('C', 6))),
        ):
            for v in range(typ.lo, typ.hi + 1):
                if not typ.accepts(v):
                    continue
                for new in typ.smaller(v):
                    self.assertTrue(typ.accepts(new))
                    self.assertLess(abs(new - typ.edges[0]), abs(v - typ.edges[0]))

    def test_cli_witness_is_recomputed_and_typed(self):
        cmd = [
            sys.executable,
            '-B',
            ROOT / 'aid',
            'cases',
            ROOT / 'examples/models/rewind.aid',
            '--proc',
            'play',
            '--against',
            'refund',
            '--count',
            '32',
            '--seed',
            '5',
        ]
        for key, (a, b) in FIELDS.items():
            cmd += ['--range', f'{key}={a}..{b}']

        def check(code, *flags):
            p = subprocess.run([*cmd, *flags], capture_output=True, timeout=40)
            self.assertNotIn(b'Traceback', p.stderr)
            self.assertEqual(p.returncode, code, p.stderr)
            return p

        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / 'case.json'
            self.assertFalse(check(1, '-o', path).stdout)
            raw = path.read_bytes()
            check(2, '-o', path)
            self.assertEqual(path.read_bytes(), raw)
            self.assertTrue(json.loads(check(1, '--replay', path).stdout)['reproduced'])
            report = json.loads(raw)
            report['reduced']['args'][0]['saved'] = False
            path.write_text(json.dumps(report))
            check(2, '--replay', path)
            check(2, '--range', 'action=0..4')
            check(2, '--args', 'null')
            check(3, '--max-words', '1')
