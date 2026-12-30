"""Independent finite path oracle, replay, bound cuts, and the typed AID adapter."""

from dataclasses import replace
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from check import compile_source
from finite_check import bind, evaluate
from library.finite import Failure, Field, Limits, Model, ModelError, Move, Trace, explore, replay
from tool_reports import parse, same

ROOT = Path(__file__).resolve().parents[1]
PROGRAM = ROOT / 'examples/models/rewind.aid'
SPEC = PROGRAM.with_suffix('.json')
WIDE = Limits(10, 32, 100, 32)
SIMPLE = Model(
    (Field('state', 0, 4),),
    ((0,),),
    ('next', 'back'),
    lambda s, a: ((s[0] + 1) % 4,) if a == 'next' else (0,),
)


def independent(table):
    # Enumerate paths with repetitions, without using the library, a
    # visited set or parent links. A shortest path to a state is simple.
    frontier = [0]
    for depth in range(4):
        if any(s == 2 or table[2 * s : 2 * s + 2] == (-1, -1) for s in frontier):
            return depth
        targets = []
        for s in frontier:
            for a in range(2):
                t = table[2 * s + a]
                if t == -1:
                    continue
                if s == 1 and a == 1 and t == 0:
                    return depth + 1
                targets.append(t)
        frontier = targets
    return None


class FiniteModels(unittest.TestCase):
    def test_all_4096_three_state_transition_tables(self):
        for table in product((-1, 0, 1, 2), repeat=6):

            def step(s, a):
                t = table[2 * s[0] + int(a)]
                return None if t == -1 else (t,)

            m = Model(
                (Field('x', 0, 3),),
                ((0,),),
                ('0', '1'),
                step,
                lambda s: 'forbidden' if s == (2,) else None,
                lambda s, a, t: 'reverse' if s == (1,) and a == '1' and t == (0,) else None,
            )
            expected = independent(table)
            result = explore(m, Limits(3, 3, 6, 3))
            if expected is None:
                self.assertEqual(result.status, 'closed', table)
                self.assertIsNone(result.trace)
            else:
                self.assertEqual(result.status, 'violation', table)
                self.assertEqual(result.depth, expected, table)
                replay(m, result.trace)
            self.assertLessEqual(result.attempts, 6)
            self.assertLessEqual(result.transitions, result.attempts)

    def test_budget_is_unknown_and_never_implicit_success(self):
        for key, n in [('attempts', 2), ('states', 2), ('depth', 2)]:
            limited = replace(WIDE, **{key: n})
            result = explore(SIMPLE, limited)
            self.assertEqual((result.status, result.cutoff, result.trace), ('unknown', key, None))
            with self.assertRaises(TypeError):
                bool(result)
        fork = replace(SIMPLE, step=lambda s, a: (1 if a == 'next' else 2,))
        result = explore(fork, replace(WIDE, queue=1))
        self.assertEqual((result.status, result.cutoff), ('unknown', 'queue'))
        self.assertEqual(result.queue_peak, 1)
        self.assertEqual(explore(SIMPLE, WIDE).status, 'closed')
        self.assertEqual(explore(SIMPLE, WIDE).attempts, 8)
        self.assertEqual(explore(SIMPLE, WIDE).transitions, 8)
        self.assertEqual(explore(SIMPLE, WIDE).max_transition_depth, 4)
        self.assertEqual(explore(SIMPLE, WIDE).depth, 3)

    def test_initial_states_and_shallower_deadlocks_take_priority(self):
        m = replace(SIMPLE, initial=((0,), (3,)), invariant=lambda s: 'bad initial' if s == (3,) else None)
        r = explore(m, WIDE)
        self.assertEqual((r.status, r.depth, r.trace.actions), ('violation', 0, ()))
        replay(m, r.trace)
        m = replace(SIMPLE, initial=((0,), (3,)), step=lambda s, a: (8,) if s == (0,) else None)
        r = explore(m, WIDE)
        self.assertEqual((r.trace.states, r.trace.failure.kind), (((3,),), 'deadlock'))
        replay(m, r.trace)
        terminal = replace(m, can_stop=lambda s: True)
        r = explore(terminal, WIDE)
        self.assertEqual((r.trace.states, r.trace.failure.kind), (((0,), (8,)), 'outside'))
        replay(terminal, r.trace)

    def test_hidden_edge_into_seen_state_and_damaged_traces(self):
        m = replace(SIMPLE, edge=lambda s, a, t: 'late' if s == (2,) and t == (0,) else None)
        r = explore(m, WIDE)
        self.assertEqual(r.trace.actions, ('next', 'next', 'back'))
        replay(m, r.trace)
        for trace in (
            replace(r.trace, states=((False,), *r.trace.states[1:])),
            replace(r.trace, states=((1,), *r.trace.states[1:])),
            replace(r.trace, states=(*r.trace.states[:-1], (2,))),
            replace(r.trace, actions=(*r.trace.actions[:-1], 'bad')),
            replace(r.trace, failure=Failure('edge', 'different')),
            Trace(((0,),), (), Failure('deadlock', 'no enabled action')),
        ):
            with self.assertRaises(ModelError):
                replay(m, trace)
        bad = replace(SIMPLE, step=lambda s, a: Move(s, 'unexpected status'))
        result = explore(bad, WIDE)
        self.assertEqual(result.trace.failure.kind, 'step')
        replay(bad, result.trace)

    def test_shape_and_callbacks_must_be_explicit(self):
        for bad in (
            lambda: replace(SIMPLE, initial=((0,), (0,))),
            lambda: replace(SIMPLE, actions=('x', 'x')),
            lambda: replace(SIMPLE, initial=((True,),)),
            lambda: replace(SIMPLE, initial=((4,),)),
            lambda: Field('x', 0, 0),
            lambda: Limits(False, 4, 0, 2),
            lambda: Limits(4, 4, 4, 0),
        ):
            with self.assertRaises(ModelError):
                bad()
        for bad in (
            replace(SIMPLE, step=lambda s, a: True),
            replace(SIMPLE, step=lambda s, a: (1, False)),
            replace(SIMPLE, invariant=lambda s: False),
            replace(SIMPLE, edge=lambda *args: 0),
            replace(SIMPLE, step=lambda s, a: None, can_stop=lambda s: None),
        ):
            with self.assertRaises(ModelError):
                explore(bad, WIDE)


class AidModels(unittest.TestCase):
    def test_verified_local_steps_can_violate_a_global_law(self):
        original = evaluate(PROGRAM.read_bytes(), SPEC.read_bytes())
        self.assertEqual(
            (original['status'], original['states'], original['transitions']), ('closed', 21, 26)
        )
        bad = evaluate(PROGRAM.read_bytes(), SPEC.read_bytes(), step='refund')
        self.assertEqual(bad['status'], 'violation')
        self.assertEqual(bad['trace']['failure'], dict(kind='edge', label='payment=3'))
        self.assertEqual(bad['trace']['actions'], ('forward', 'rewind'))
        self.assertEqual(bad['trace']['states'][0], bad['trace']['states'][-1])
        shallow = evaluate(PROGRAM.read_bytes(), SPEC.read_bytes(), step='refund', overrides={'depth': 1})
        self.assertEqual((shallow['status'], shallow['cutoff']), ('unknown', 'depth'))

    def test_disabled_writes_and_stale_status(self):
        text = PROGRAM.read_text()
        # The existing proof blocks this body. Give test procedures their
        # own weaker contracts to exercise the model boundary independently.
        for statement, detail in [
            ('s.credits=s.credits;return 1;', 'disabled action wrote state'),
            ('return 2;', 'invalid status 2'),
        ]:
            code = (
                text
                + 'proc faulty(s:edit Progress,action:u32)->u32 uses[read(s), write(s)]{'
                + statement
                + '}'
            )
            report = evaluate(code.encode(), SPEC.read_bytes(), step='faulty')
            self.assertEqual(report['trace']['failure'], dict(kind='step', label=detail))

    def test_spec_does_not_hide_state_or_unknown_fields(self):
        module = compile_source(PROGRAM.read_text())
        spec = parse(SPEC.read_bytes())
        for edit in [
            {'step': 'apply'},
            {'step': 'done'},
            {'invariants': ['play']},
            {'edges': ['ordered']},
            {'can_stop': 'unknown'},
            {'fields': {'turn': [0, 5]}},
            {'fields': dict(spec['fields'], credits=[0, 2**32 + 1])},
            {'actions': {'move': 0, 'rewind': 0}},
            {'actions': {'move': True}},
            {'initial': [{}]},
            {'initial': [dict(spec['initial'][0], turn=False)]},
            {'version': True},
            {'unknown': 1},
            {'assumptions': [0]},
            {'limits': dict(spec['limits'], states=-1)},
        ]:
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                bind(module, {**spec, **edit})
        with self.assertRaises(ValueError):
            parse(b'{"x":0,"x":1}')
        self.assertFalse(same({'a': True}, {'a': 1}))

    def test_cli_rechecks_claims_and_rejects_modified_file(self):
        cmd = [sys.executable, '-B', ROOT / 'aid', 'model', PROGRAM, '--spec', SPEC]

        def call(code, *args):
            p = subprocess.run([*cmd, *args], capture_output=True, timeout=30)
            self.assertEqual(p.returncode, code, p.stderr)
            if code != 2:
                self.assertFalse(p.stderr)
            self.assertNotIn(b'Traceback', p.stderr)
            return p

        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / 'trace.json'
            self.assertEqual(json.loads(call(0).stdout)['status'], 'closed')
            self.assertEqual(json.loads(call(3, '--states', '1').stdout)['status'], 'unknown')
            self.assertEqual(call(1, '--step', 'refund', '-o', path).stdout, b'')
            saved = path.read_bytes()
            call(2, '-o', path)
            self.assertEqual(path.read_bytes(), saved)
            self.assertTrue(json.loads(call(1, '--step', 'refund', '--replay', path).stdout)['reproduced'])
            call(2, '--replay', path)
            data = json.loads(saved)
            data['trace']['states'][0]['saved'] = False
            path.write_text(json.dumps(data))
            call(2, '--step', 'refund', '--replay', path)
