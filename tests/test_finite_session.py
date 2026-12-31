"""A command journal is evidence only after every transition has been recomputed."""

from copy import deepcopy
from dataclasses import replace
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from finite_session import evaluate
from library.finite import Failure, Field, Limits, Model, ModelError, Move
from library.finite_session import execute, reduce_failure
from tool_reports import parse, same

ROOT = Path(__file__).resolve().parents[1]
PROGRAM = ROOT / 'examples/models/tickets.aid'
RAW = PROGRAM.read_bytes()
SPEC = PROGRAM.with_suffix('.json').read_bytes()
FULL = Limits(20, 6, 20, 1)
SAMPLE = Model(
    (Field('word', 0, 4),),
    ((0,),),
    ('next', 'wait', 'back', 'blocked'),
    lambda s, a: None if a == 'blocked' else s if a == 'wait' else (0,) if a == 'back' else (s[0] + 1,),
    invariant=lambda s: 'too far' if s[0] == 3 else None,
)


class Sequences(unittest.TestCase):
    def test_explicit_run_checks_every_occurrence_of_each_edge(self):
        edges = []

        def law(u, a, v):
            edges.append((u, a, v))

        m = replace(SAMPLE, edge=law)
        outcome = execute(m, FULL, ('next', 'wait', 'back', 'next', 'wait'))
        self.assertEqual((outcome.status, outcome.attempts), ('executed', 5))
        self.assertEqual(len(edges), 5)
        self.assertEqual(edges[:2], edges[3:])
        self.assertEqual(outcome.route.states, ((0,), (1,), (1,), (0,), (1,), (1,)))
        with self.assertRaises(TypeError):
            bool(outcome)
        for key in ['depth', 'attempts', 'states']:
            r = execute(m, replace(FULL, **{key: 1}), ('next', 'next'))
            self.assertEqual((r.status, r.cutoff), ('unknown', key))
        self.assertEqual(execute(m, FULL, ('blocked',)).status, 'disabled')
        for bad in (('bad',), (True,), ['wait']):
            with self.assertRaises(ModelError):
                execute(m, FULL, bad)

    def test_all_failure_classes_and_multiple_starts(self):
        for changed, steps, kind in [
            (dict(invariant=lambda _: 'at start'), (), 'invariant'),
            (dict(step=lambda s, a: Move(s, 'bad status')), ('next',), 'step'),
            (dict(edge=lambda s, a, t: 'fault' if s == t else None), ('wait',), 'edge'),
            (dict(step=lambda s, a: (4,)), ('back',), 'outside'),
        ]:
            m = replace(SAMPLE, **changed)
            r, stats = reduce_failure(m, FULL, steps, 12)
            self.assertEqual((r.status, r.failure.kind, stats['status']), ('violation', kind, 'local'))
        m = replace(SAMPLE, initial=((0,), (2,)))
        r, stats = reduce_failure(m, FULL, ('wait', 'next'), 6, initial=1)
        self.assertEqual(r.route.states, ((2,), (3,)))
        self.assertEqual(stats['accepted'], 1)
        for bad in [2, -1, True, '0']:
            with self.assertRaises(ModelError):
                execute(m, FULL, (), initial=bad)

    def test_local_reduction_against_all_single_deletions(self):
        m = replace(SAMPLE, edge=lambda s, a, t: 'moving backwards' if a == 'back' and s[0] == 2 else None)
        tested = 0
        for seq in product(('next', 'wait', 'back'), repeat=6):
            r = execute(m, FULL, seq)
            if r.status != 'violation' or r.route.actions != seq:
                continue
            best, stats = reduce_failure(m, FULL, seq, 128)
            self.assertEqual(stats['status'], 'local')
            self.assertEqual(best.failure, r.failure)
            self.assertEqual(best.route.actions[-1], seq[-1])
            for i in range(len(best.route.actions)):
                actions = best.route.actions[:i] + best.route.actions[i + 1 :]
                removed = execute(m, FULL, actions)
                self.assertFalse(removed.failure == r.failure and removed.route.actions == actions)
            tested += 1
        self.assertGreater(tested, 20)

    def test_no_success_from_budget_cut_in_a_trial(self):
        m = replace(
            SAMPLE,
            invariant=lambda s: None,
            step=lambda s, a: (3,) if a == 'back' else ((s[0] + 1,) if a == 'next' and s[0] < 3 else s),
            edge=lambda s, a, t: 'hit' if a == 'wait' and s[0] == 3 else None,
        )
        seq = ('back', 'next', 'next', 'wait')
        small = replace(FULL, states=2)
        r, stats = reduce_failure(m, small, seq, 12)
        self.assertEqual((stats['status'], r.route.actions), ('local', ('back', 'wait')))
        self.assertEqual(r.failure, Failure('edge', 'hit'))
        r, stats = reduce_failure(m, small, seq, 1)
        self.assertEqual((stats['status'], stats['cutoff']), ('unknown', 'shrink_budget'))
        # A simulated inconclusive attempt cannot be used to claim local minimality.
        original = execute(m, small, seq)
        cutoff = execute(m, small, ('next', 'next'))
        with patch('library.finite_session.execute', side_effect=[original, cutoff]):
            retained, stats = reduce_failure(m, small, seq, 12)
        self.assertEqual((stats['status'], stats['cutoff']), ('unknown', 'states'))
        self.assertEqual(retained, original)
        with self.assertRaises(ModelError):
            reduce_failure(SAMPLE, FULL, ('blocked',), 1)

    def test_preserve_last_action_even_when_another_one_can_also_fail(self):
        m = replace(
            SAMPLE, step=lambda s, a: ((s[0] + 1) % 4,), edge=lambda s, a, t: 'error' if s[0] == 2 else None
        )
        r, _ = reduce_failure(m, FULL, ('wait', 'back', 'next'), 50)
        self.assertEqual(r.route.actions, ('wait', 'back', 'next'))
        with self.assertRaisesRegex(ModelError, 'end'):
            reduce_failure(m, FULL, ('next',) * 4, 8)


def encode(row):
    return json.dumps(row, separators=(',', ':')).encode()


class Journal(unittest.TestCase):
    def test_successful_prefix_is_distinct_from_closure(self):
        r = evaluate(RAW, SPEC, commands=['Delay', 11, 23], watch=['balance=account', 'end=done'])
        self.assertEqual((r['status'], r['steps'], r['can_stop']), ('executed', 3, False))
        j = r['original']
        self.assertEqual(j['commands'], [7, 11, 23])
        self.assertEqual([x['code'] for x in j['history']], [0, 7, 11, 23])
        self.assertEqual(
            j['history'][-1], dict(state=dict(head=2, delayed=0, paid=1), code=23, balance=0, end=0)
        )
        ok = evaluate(RAW, SPEC, commands=['Complete', 'Complete'])
        self.assertTrue(ok['can_stop'])
        self.assertTrue(
            evaluate(RAW, SPEC, session=encode(j), watch=['end=done', 'balance=account'])[
                'history_verified'
            ]
        )
        self.assertEqual(evaluate(RAW, SPEC, commands=[])['steps'], 0)
        with self.assertRaisesRegex(ValueError, 'violation'):
            evaluate(RAW, SPEC, commands=[], shrink=8)
        with self.assertRaisesRegex(ValueError, 'disabled'):
            evaluate(RAW, SPEC, commands=['Deliver'])
        for bad in [[True], [0.0], ['0'], ['unknown'], [{}], [None], [-1], [2**32], {}, 'abc']:
            with self.assertRaises(ValueError):
                evaluate(RAW, SPEC, commands=bad)

    def test_reject_frame_errors_even_after_the_viewing_position(self):
        opts = dict(watch=['test=order'])
        session = evaluate(RAW, SPEC, commands=[0, 7, 11, 23, 11], **opts)['original']
        session['position'] = 1
        r = evaluate(RAW, SPEC, session=encode(session), **opts)
        self.assertTrue(r['can_stop'] and r['history_verified'])
        self.assertEqual((r['position'], r['steps']), (1, 5))
        for path, value in [
            (('position',), True),
            (('position',), 6),
            (('version',), True),
            (('source_sha256',), 'bad'),
            (('spec_sha256',), 'bad'),
            (('initial',), False),
            (('mode',), 'unchecked'),
            (('watch', 'test'), 'done'),
            (('history', 0, 'code'), False),
            (('history', -1, 'state', 'paid'), 7),
            (('history', -1, 'state', 'delayed'), False),
            (('history', -1, 'test'), 1),
            (('history', -1, 'extra'), 3),
            (('history', 2, 'code'), 11),
            (('commands', 0), False),
            (('commands', 0), 'Poll'),
            (('commands', 1), 11),
            (('extra',), 1),
        ]:
            changed = deepcopy(session)
            row = changed
            for key in path[:-1]:
                row = row[key]
            row[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                evaluate(RAW, SPEC, session=encode(changed), **opts)
        for field in session:
            with self.subTest(remove=field), self.assertRaises(ValueError):
                evaluate(
                    RAW, SPEC, session=encode({k: v for k, v in session.items() if k != field}), **opts
                )

    def test_selected_model_and_readers_are_never_loaded_from_input(self):
        bad = evaluate(RAW, SPEC, commands=[7, 11, 23], watch=['law=account'], step='unchecked')['original']
        external = {k: v for k, v in bad.items() if k not in ('spec_sha256', 'initial', 'watch')}
        external['format'] = 'some.external.session'
        opts = dict(session=encode(external), session_format=external['format'])
        with self.assertRaisesRegex(ValueError, 'mode'):
            evaluate(RAW, SPEC, **opts)
        with self.assertRaisesRegex(ValueError, 'history'):
            evaluate(RAW, SPEC, **opts, step='unchecked')
        with self.assertRaisesRegex(ValueError, 'format'):
            evaluate(RAW, SPEC, session=encode(external))
        r = evaluate(RAW, SPEC, step='unchecked', watch=['law=account'], **opts)
        self.assertTrue(r['history_verified'])
        self.assertFalse(r['spec_hash_supplied'])
        self.assertEqual(r['failure'], {'kind': 'invariant', 'label': 'account=2'})
        for reader in ['x=deliver', 'state=done', 'code=order', '=done', 'x', 'w=drain', 'p=none']:
            with self.assertRaises(ValueError):
                evaluate(RAW, SPEC, commands=[], watch=[reader])
        with self.assertRaises(ValueError):
            evaluate(RAW, SPEC, commands=[], watch=['w=done', 'w=done'])

    def test_earliest_failure_must_be_last_and_shrinking_is_checked(self):
        cmds = [0, 7, 0, 0, 11, 0, 23]
        r = evaluate(RAW, SPEC, commands=cmds, step='unchecked', shrink=128, watch=['stock=account'])
        self.assertEqual(r['status'], 'violation')
        self.assertEqual(r['failure']['label'], 'account=2')
        self.assertEqual((r['original']['position'], r['reduced']['position']), (7, 3))
        self.assertEqual(r['original']['commands'], cmds)
        self.assertEqual(r['reduced']['commands'], [7, 11, 23])
        self.assertEqual(r['shrink']['status'], 'local')
        self.assertEqual(r['reduced']['history'][-1]['stock'], 2)
        again = evaluate(RAW, SPEC, session=encode(r['reduced']), step='unchecked', watch=['stock=account'])
        self.assertTrue(again['history_verified'])
        self.assertTrue(same(again['failure'], r['failure']))
        with self.assertRaisesRegex(ValueError, 'continues'):
            evaluate(RAW, SPEC, commands=cmds + [0], step='unchecked')
        for n, status in ((1, 'unknown'), (0, 'skipped')):
            partial = evaluate(RAW, SPEC, commands=cmds, step='unchecked', shrink=n)
            self.assertEqual((partial['status'], partial['shrink']['status']), ('violation', status))
        for control in ('states', 'depth', 'attempts'):
            cut = evaluate(
                RAW,
                SPEC,
                session=encode(r['original']),
                step='unchecked',
                watch=['stock=account'],
                overrides={control: 1},
                shrink=10,
            )
            self.assertEqual(
                (cut['status'], cut['cutoff'], cut['history_verified']), ('unknown', control, False)
            )
            self.assertNotIn('reduced', cut)
            self.assertNotIn('original', cut)
        a, b = [evaluate(RAW, SPEC, commands=[0, i], overrides={'depth': 0}) for i in (0, 7)]
        self.assertNotEqual(a['commands_sha256'], b['commands_sha256'])

    def test_multiple_roots_require_explicit_selection(self):
        spec = parse(SPEC)
        spec['initial'].append(dict(head=2, delayed=1, paid=1))
        manifest = encode(spec)
        with self.assertRaisesRegex(ValueError, 'initial'):
            evaluate(RAW, manifest, commands=[23])
        r = evaluate(RAW, manifest, commands=[23], step='unchecked', initial=1, shrink=10)
        self.assertEqual(r['status'], 'violation')
        self.assertEqual(r['reduced']['initial'], 1)
        with self.assertRaises(ValueError):
            evaluate(RAW, manifest, session=encode(r['reduced']), initial=0, step='unchecked')

    def test_cli_fresh_session_and_exact_replay(self):
        base = [
            sys.executable,
            '-B',
            ROOT / 'aid',
            'model',
            PROGRAM,
            '--spec',
            PROGRAM.with_suffix('.json'),
        ]

        def cli(rc, *args):
            r = subprocess.run([*base, *args], capture_output=True, timeout=60)
            self.assertEqual(r.returncode, rc, r.stderr)
            if rc == 2:
                self.assertFalse(r.stdout)
            self.assertNotIn(b'Traceback', r.stderr)
            return r.stdout

        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            p = folder / 'session.json'
            report = folder / 'result.json'
            cmd = ['--commands', '[7,0,11,23]', '--step', 'unchecked', '--shrink', '50']
            cli(1, *cmd, '--session-out', p)
            saved = p.read_bytes()
            self.assertEqual(parse(saved)['commands'], [7, 11, 23])
            cli(2, *cmd, '--session-out', p)
            self.assertEqual(p.read_bytes(), saved)
            inp = ['--session', p, '--step', 'unchecked']
            cli(1, *inp, '-o', report)
            replay = parse(cli(1, *inp, '--replay', report))
            self.assertTrue(replay.pop('reproduced') and same(replay, parse(report.read_bytes())))
            cli(2, *inp, '--policy', 'stalled')
            cli(2, '--watch', 'law=order')
            cli(2, '--commands', '[0]', '--session-format', 'foreign')
            cli(2, '--commands', '[0]', '--graph')
            cli(2, '--commands', 'null')
            cli(3, *inp, '--depth', '1', '--session-out', folder / 'cut')
            self.assertFalse((folder / 'cut').exists())
            p.write_bytes(saved.replace(b'"version": 1', b'"version": 1, "version": 1'))
            cli(2, *inp)
