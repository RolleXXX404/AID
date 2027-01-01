"""Reproduce the whole journal before comparing any commands or reducing a witness."""

from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from casecheck import evaluate
from finite_session import evaluate as make
from proof_profile import Session
from tool_reports import parse, same

ROOT = Path(__file__).resolve().parents[1]
DEMO = ROOT / 'examples/models/tickets.aid'
RAW = DEMO.read_bytes()
SPEC = DEMO.with_suffix('.json').read_bytes()

ALTERNATE = b"""
record S { n:u32; }
proc normal(s:edit S,c:u32)->u32 uses[read(s), write(s)] {
    if c==1 {s.n=1;return 0;}
    if c==2 {s.n=2;return 0;}
    if c==3 {guard s.n==2 else return 1;s.n=1;return 0;}
    guard s.n==1 else return 1;s.n=2;return 0;
}
proc other(s:edit S,c:u32)->u32 uses[read(s), write(s)] {
    if c==1 {s.n=2;return 0;}
    if c==2 {s.n=2;return 0;}
    if c==3 {guard s.n==2 else return 1;s.n=1;return 0;}
    guard s.n==1 else return 1;s.n=3;return 0;
}
"""
SMALL = dict(
    format='aid.model',
    version=1,
    step='normal',
    fields={'n': [1, 4]},
    initial=[{'n': 3}],
    actions={'Short': 1, 'Two': 2, 'One': 3, 'Final': 4},
    invariants=[],
    edges=[],
    assumptions=[],
    limits=dict(depth=6, states=3, attempts=16, queue=3),
)


def encode(data):
    return json.dumps(data, separators=(',', ':')).encode()


def journal(steps, step='deliver', **options):
    return encode(make(RAW, SPEC, commands=steps, step=step, **options)['original'])


def both(session, **options):
    return evaluate(RAW, 'deliver', against='unchecked', model=SPEC, session=session, **options)


class SessionInputs(unittest.TestCase):
    def setUp(self):
        self.enterContext(Session())

    def test_event_order_including_zero_and_repeated_states(self):
        session = journal([0, 7, 0, 0, 11, 0, 23, 11], watch=['balance=account'])
        opts = dict(model=SPEC, session=session, watch=['balance=account'], where=['order', 'account'])
        r = evaluate(RAW, 'deliver', **opts)
        self.assertEqual((r['status'], r['input'], r['checked']), ('generated', 'model_session', 8))
        self.assertEqual(r['session']['side'], 'left')
        self.assertEqual([x['session_step'] for x in r['cases']], list(range(1, 9)))
        self.assertEqual([x['args'][1] for x in r['cases']], [0, 7, 0, 0, 11, 0, 23, 11])
        self.assertEqual(r['cases'][2]['args'], r['cases'][3]['args'])
        r = evaluate(RAW, 'deliver', against='unchecked', enabled_only=True, **opts)
        self.assertEqual((r['requested'], r['checked'], r['status']), (8, 7, 'difference'))
        self.assertEqual(r['session']['first_split'], 7)
        self.assertTrue(r['session']['history_verified'])
        self.assertEqual(r['session']['steps'], 8)
        self.assertEqual(r['original']['session_step'], 7)
        self.assertEqual(r['original']['prefix']['codes'], [0, 7, 0, 0, 11, 0])
        self.assertEqual(r['original']['prefix']['depth'], 6)
        self.assertEqual(r['original']['prefix']['model_depth'], 2)
        self.assertEqual(r['reduced']['prefix']['codes'], [7, 11])
        self.assertTrue(r['reduced']['prefix']['same_states'])
        self.assertEqual(r['difference']['path'], ['objects', 's', 'head'])
        self.assertEqual(r['difference']['results'], [0, 0])
        self.assertFalse(r['proves_equivalence'])

    def test_violation_is_valid_input_when_the_other_program_owns_the_journal(self):
        data = journal([7, 11, 23], 'unchecked')
        r = both(data)
        self.assertEqual(r['session']['side'], 'right')
        self.assertEqual(r['session']['status'], 'violation')
        self.assertEqual(r['session']['failure']['label'], 'account=2')
        self.assertEqual(r['checked'], 3)
        self.assertEqual(r['status'], 'difference')
        self.assertEqual(r['original']['prefix']['codes'], [7, 11])
        self.assertEqual(r['reduced']['args'], [dict(head=2, delayed=1, paid=1), 23])
        y = both(data, observe='result')
        self.assertEqual((y['status'], y['checked'], y['session']['first_split']), ('sampled', 3, 3))
        self.assertNotIn('difference', y)
        x = both(data, observe='trace')
        self.assertEqual(x['status'], 'difference')
        self.assertLessEqual(x['checked'], 3)

    def test_both_sources_are_bound_even_with_the_same_public_name(self):
        reference = RAW.replace(b'apply(&mut s, command, 0)', b'apply(&mut s, command, 1)')
        self.assertNotEqual(reference, RAW)
        data = encode(make(reference, SPEC, commands=[7, 11, 23])['original'])
        with self.assertRaisesRegex(ValueError, 'selected procedure'):
            evaluate(RAW, 'deliver', model=SPEC, session=data)
        r = evaluate(RAW, 'deliver', reference=reference, model=SPEC, session=data)
        self.assertEqual((r['session']['side'], r['checked'], r['status']), ('right', 3, 'difference'))
        self.assertEqual(r['session']['source_sha256'], r['reference']['sha256'])
        self.assertNotEqual(r['session']['source_sha256'], r['sha256'])
        src = b'enum Op:u32 { Short=1; Two=2; One=3; Final=4; }' + ALTERNATE
        shifted = src.replace(b'Final=4', b'Final=5')
        spec = encode(dict(SMALL, actions='Op'))
        session = encode(make(shifted, spec, commands=[2, 3])['original'])
        with self.assertRaisesRegex(ValueError, 'different model command mappings'):
            evaluate(src, 'normal', reference=shifted, model=spec, session=session)

    def test_no_trust_in_a_suffix_even_after_an_earlier_difference(self):
        data = parse(journal([7, 11, 23, 11], watch=['balance=account']))
        data['position'] = 0
        self.assertEqual(both(encode(data), watch=['balance=account'])['checked'], 3)
        for path, replacement in [
            (('history', -1, 'state', 'head'), 1),
            (('history', -1, 'balance'), True),
            (('history', -1, 'code'), 23),
            (('commands', -1), True),
            (('position',), False),
            (('mode',), 'account'),
            (('source_sha256',), 'wrong'),
            (('spec_sha256',), 'wrong'),
            (('watch', 'balance'), 'order'),
            (('format',), 'foreign.session'),
        ]:
            changed = deepcopy(data)
            cell = changed
            for key in path[:-1]:
                cell = cell[key]
            cell[path[-1]] = replacement
            with self.subTest(path=path), patch('casecheck.trace') as trace, self.assertRaises(ValueError):
                both(encode(changed), watch=['balance=account'])
            trace.assert_not_called()
        for attr in ('spec_sha256', 'watch', 'initial'):
            del data[attr]
        data['format'] = 'external.session'
        good = both(encode(data), session_format='external.session', watch=['balance=account'])
        self.assertTrue(good['session']['history_verified'])
        self.assertFalse(good['session']['spec_hash_supplied'])
        with self.assertRaises(ValueError):
            both(encode(data), session_format='external.session')
        with self.assertRaisesRegex(ValueError, 'duplicate JSON key'):
            both(b'{"mode":"deliver","mode":"unchecked"}')

    def test_missing_evidence_and_conflicting_inputs(self):
        session = journal([7, 11, 23])
        for options in [
            dict(count=3),
            dict(seed=1),
            dict(trace_report=b'{}'),
            dict(args=[]),
            dict(max_draws=10),
            dict(watch=['balance=account']),
            dict(initial=True),
        ]:
            with self.subTest(options=options), self.assertRaises(ValueError):
                both(session, **options)
        with self.assertRaisesRegex(ValueError, '--model'):
            evaluate(RAW, 'deliver', session=session)
        for opts in (dict(watch=['k=order']), dict(initial=0), dict(session_format='some.type')):
            with self.assertRaisesRegex(ValueError, '--from-session'):
                evaluate(RAW, 'deliver', model=SPEC, **opts)
        guarded = RAW + b'proc empty(s:loan Mailbox)->u32 uses[read(s)]{return s.paid;}'
        history = make(guarded, SPEC, commands=[7, 11, 23])['original']
        with self.assertRaisesRegex(ValueError, 'rejected by empty=1'):
            evaluate(guarded, 'deliver', model=SPEC, session=encode(history), where=['empty'])
        for data in (b'null', b'{}', b'false', b'[]', {}, b'{"mode":"account"}'):
            with self.subTest(data=data), self.assertRaises(ValueError):
                both(data)

    def test_cuts_do_not_authorize_samples_or_skips(self):
        q = both(journal([]))
        self.assertEqual((q['status'], q['checked'], q['cutoff']), ('unknown', 0, 'empty_domain'))
        s = journal([0, 7, 11, 23])
        r = both(s, max_words=8)
        self.assertEqual((r['status'], r['cutoff'], r['checked']), ('unknown', 'input_words', 2))
        self.assertEqual(r['session']['steps'], 4)
        with self.assertRaises(ValueError):
            both(s, ranges={'command': (0, 12)})
        cut = parse(SPEC)
        cut['limits']['depth'] = 1
        spec = encode(cut)
        raw = parse(s)
        raw['format'] = 'demo'
        del raw['spec_sha256']
        with patch('casecheck.trace') as trace:
            result = evaluate(RAW, 'deliver', model=spec, session=encode(raw), session_format='demo')
            trace.assert_not_called()
        self.assertEqual(
            (result['status'], result['cutoff'], result['checked']), ('unknown', 'session_depth', 0)
        )
        self.assertFalse(result['session']['history_verified'])
        stop = encode(make(RAW, spec, commands=[0])['original'])
        y = evaluate(RAW, 'deliver', model=spec, session=stop)
        self.assertTrue(y['session']['history_verified'])
        self.assertEqual((y['status'], y['cutoff'], y['checked']), ('unknown', 'model_unknown', 0))

    def test_lost_reachability_after_reference_divergence(self):
        source = ALTERNATE.replace(b's.n=1;return 0;', b's.n=2;return 0;', 2)
        spec = encode(SMALL)
        session = encode(make(source, spec, step='other', commands=[2, 3, 4])['original'])

        def check(mode):
            return evaluate(source, 'normal', model=spec, session=session, against='other', observe=mode)

        r = check('effects')
        self.assertEqual((r['status'], r['checked']), ('difference', 2))
        x = check('result')
        self.assertEqual(
            (x['status'], x['cutoff'], x['checked'], x['at']),
            ('unknown', 'session_unreachable_state', 2, 3),
        )
        self.assertEqual(x['session']['first_split'], 2)

    def test_keep_a_shared_path_when_the_shortest_path_diverges(self):
        spec = encode(SMALL)
        saved = make(ALTERNATE, spec, step='other', commands=[2, 3, 4])['original']
        result = evaluate(
            ALTERNATE, 'normal', model=spec, session=encode(saved), against='other', max_shrinks=0
        )
        self.assertEqual((result['status'], result['checked']), ('difference', 3))
        for name in ('original', 'reduced'):
            prefix = result[name]['prefix']
            self.assertTrue(prefix['same_states'])
            self.assertEqual((prefix['source'], prefix['codes']), ('session', [2, 3]))
            self.assertEqual((prefix['depth'], prefix['model_depth']), (2, 1))
        # Proof of reachability alone uses the shorter route [1]. The peer
        # reaches a different state on it, which the report must show.
        no_session = evaluate(
            ALTERNATE, 'normal', model=spec, against='other', args=[{'n': 1}, 4], max_shrinks=0
        )
        self.assertFalse(no_session['original']['prefix']['same_states'])

    def test_explicit_root_is_required(self):
        spec = encode(dict(SMALL, initial=[{'n': 3}, {'n': 2}]))
        data = encode(make(ALTERNATE, spec, commands=[3, 4], initial=1)['original'])
        for initial in (None, 0, False):
            with self.assertRaises(ValueError):
                evaluate(ALTERNATE, 'normal', model=spec, session=data, initial=initial)
        result = evaluate(ALTERNATE, 'normal', model=spec, session=data, against='other', initial=1)
        self.assertEqual(result['session']['initial'], 1)
        self.assertEqual(result['original']['prefix']['states'], [{'n': 2}, {'n': 1}])

    def test_cli_replays_the_same_session_and_rejects_stale_output(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            s = folder / 'session.json'
            spec = DEMO.with_suffix('.json')
            cmd = [sys.executable, '-B', ROOT / 'aid']

            def execute(rc, *args):
                run = subprocess.run([*cmd, *args], capture_output=True, timeout=60)
                self.assertEqual(run.returncode, rc, run.stderr)
                self.assertNotIn(b'Traceback', run.stderr)
                if rc == 2:
                    self.assertFalse(run.stdout)
                return run.stdout

            setup = [
                'model',
                DEMO,
                '--spec',
                spec,
                '--step',
                'unchecked',
                '--commands',
                '[7,11,23]',
                '--session-out',
                s,
                '--watch',
                'law=account',
            ]
            execute(2, *setup, '-o', s)
            self.assertFalse(s.exists())
            wrong = folder / 'wrong-report.json'
            wrong.write_text('{}')
            execute(2, *setup, '--replay', wrong)
            self.assertFalse(s.exists())
            execute(1, *setup)
            run = [
                'cases',
                DEMO,
                '--proc',
                'deliver',
                '--against',
                'unchecked',
                '--model',
                spec,
                '--from-session',
                s,
                '--watch',
                'law=account',
            ]
            report = folder / 'report.json'
            execute(1, *run, '-o', report)
            out = parse(execute(1, *run, '--replay', report))
            self.assertTrue(out.pop('reproduced'))
            self.assertTrue(same(out, parse(report.read_bytes())))
            execute(2, *run, '--args', '[]')
            execute(2, *run, '--from-trace', s)
            execute(3, *run, '--max-words', '1')
            execute(0, *run, '--observe', 'result')
            execute(2, *run, '-o', report)
            altered = parse(s.read_bytes())
            altered['position'] = 0
            s.write_bytes(encode(altered))
            execute(2, *run, '--replay', report)
            execute(1, *run)
            altered['history'][-1]['state']['paid'] = 2
            s.write_bytes(encode(altered))
            execute(2, *run)
