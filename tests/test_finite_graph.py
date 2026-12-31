"""Observer order, graph completeness, total policies and nominal action IDs."""

from collections import Counter
from dataclasses import FrozenInstanceError, replace
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from check import compile_source
from finite_check import bind, evaluate
from library.finite import Field, Limits, Model, ModelError, Move, explore
from library.finite_graph import Policy, collect
from tool_reports import same

ROOT = Path(__file__).resolve().parents[1]
FULL = Limits(12, 20, 60, 20)
DEMO = Model(
    (Field('x', 0, 4),),
    ((0,),),
    ('forward', 'reset', 'stay'),
    lambda s, a: (s[0] + 1,)
    if a == 'forward' and s[0] < 3
    else None
    if a == 'forward'
    else (0,)
    if a == 'reset'
    else s,
)
STOP = Policy(lambda s: s == (3,), lambda s: 'forward')
AID = b"""
record Level { n:u32; }
enum Action:u32 { Next=0; Back=17; Wait=4294967295; }
proc move_to(s:edit Level,code:Action)->u32 uses[read(s),write(s)] {
    when (code) {
        Action.Next -> {guard s.n<3 else return 1; s.n+=1; }
        Action.Back -> { s.n=0; }
        Action.Wait -> {}
    }
    return 0;
}
proc goal(s:loan Level)->u32 uses[read(s)]{ if s.n==3{return 1;} return 0; }
proc select_step(s:loan Level)->Action uses[read(s)]{return Action.Next;}
proc alternate(s:loan Level)->u32 uses[read(s)]{ if s.n==1 {return 17;}return 0;}
proc stuck(s:loan Level)->u32 uses[read(s)]{return 4294967295;}
proc invalid(s:loan Level)->u32 uses[read(s)]{return 18;}
proc status(s:loan Level)->u32 uses[read(s)]{return 2;}
proc not_done(s:loan Level)->u32 uses[read(s)]{return 0;}
proc law(a:loan Level,k:Action,b:loan Level)->u32 uses[read(a),read(b)] {
    if k==Action.Next {guard b.n>a.n else return 1;}
    return 0;
}
"""
SPEC = dict(
    format='aid.model',
    version=1,
    step='move_to',
    actions='Action',
    fields={'n': [0, 4]},
    initial=[{'n': 0}],
    invariants=[],
    edges=['law'],
    can_stop='goal',
    assumptions=[],
    limits={'depth': 6, 'states': 4, 'attempts': 12, 'queue': 4},
)


def encoded(**opts):
    return json.dumps({**SPEC, **opts}).encode()


class ObserverTests(unittest.TestCase):
    def test_graph_against_all_three_vertex_tables(self):
        labels = ('a', 'b')
        for data in product(range(4), repeat=6):

            def step(s, label):
                i = data[2 * s[0] + labels.index(label)]
                return (i,) if i < 3 else None

            m = Model((Field('n', 0, 3),), ((0,),), labels, step, can_stop=lambda _: True)
            result, g = collect(m, FULL)
            self.assertEqual(result.status, 'closed')
            # Independently enumerate every word up to length three. A path
            # of three edges must repeat a vertex in a three-vertex graph.
            paths = {0: ()}
            cyclic = False
            for length in (1, 2, 3):
                for actions in product(range(2), repeat=length):
                    position = 0
                    for a in actions:
                        position = data[2 * position + a]
                        if position == 3:
                            break
                    else:
                        paths.setdefault(position, tuple(labels[i] for i in actions))
                        cyclic |= length == 3
            self.assertEqual(tuple(g.visits), tuple((i,) for i in paths))
            for i, route in paths.items():
                self.assertEqual(g.path((i,)).actions, route)
                expected = {k: (data[2 * i + j],) for j, k in enumerate(labels) if data[2 * i + j] != 3}
                self.assertEqual(g.outgoing[(i,)], expected)
            cycle = g.cycle()
            self.assertEqual(cycle is not None, cyclic)
            if cycle:
                self.assertEqual(cycle.states[0], cycle.states[-1])
                self.assertTrue(cycle.actions)
                for u, a, v in zip(cycle.states[:-1], cycle.actions, cycle.states[1:], strict=True):
                    self.assertEqual(step(u, a), v)

    def test_exactly_once_even_when_a_successor_was_seen(self):
        calls = Counter()

        def step(s, a):
            calls[s, a] += 1
            return DEMO.step(s, a)

        visited = []
        edges = []
        r = explore(replace(DEMO, step=step), FULL, on_state=visited.append, on_edge=edges.append)
        self.assertEqual(r, explore(DEMO, FULL))
        self.assertEqual([x.parent for x in visited], [None, *[((i,), 'forward') for i in range(3)]])
        self.assertEqual([(x.state, x.depth) for x in visited], [((i,), i) for i in range(4)])
        self.assertEqual((len(visited), len(edges), len(calls)), (4, 11, 12))
        self.assertTrue(all(n == 1 for n in calls.values()))
        self.assertEqual(sum(e.target == e.source for e in edges), 5)
        self.assertTrue(all(v.failure is None for v in [*edges, *visited]))
        self.assertEqual([e.depth for e in edges], [1] * 3 + [2] * 3 + [3] * 3 + [4] * 2)
        with self.assertRaises(FrozenInstanceError):
            visited[0].state = (99,)
        self.assertEqual(r, explore(DEMO, FULL, on_edge=lambda _: False, on_state=lambda _: True))
        with self.assertRaisesRegex(RuntimeError, 'observer'):
            explore(DEMO, FULL, on_edge=lambda _: (_ for _ in ()).throw(RuntimeError('observer')))
        with self.assertRaises(ModelError):
            explore(DEMO, FULL, on_state=1)

    def test_failed_checks_are_observable_but_no_partial_graph_is_exposed(self):
        for kind, bad in [
            ('step', replace(DEMO, step=lambda s, a: Move(s, 'wrong'))),
            ('outside', replace(DEMO, step=lambda s, a: (4,))),
            ('edge', replace(DEMO, edge=lambda s, a, t: 'fault' if a == 'stay' else None)),
            ('invariant', replace(DEMO, invariant=lambda s: 'wrong state' if s == (1,) else None)),
            ('invariant', replace(DEMO, invariant=lambda s: 'bad initial')),
        ]:
            events = []
            result = explore(bad, FULL, on_state=events.append, on_edge=events.append)
            self.assertEqual(result.status, 'violation')
            self.assertEqual(events[-1].failure.kind, kind)
            self.assertEqual(collect(bad, FULL), (result, None))
        for low in [dict(depth=0), dict(states=1), dict(attempts=1)]:
            limited = replace(FULL, **low)
            seen = []
            r = explore(DEMO, limited, on_edge=seen.append)
            self.assertEqual((r.status, len(seen)), ('unknown', r.transitions))
            self.assertEqual(collect(DEMO, limited, policy=STOP), (r, None))
        s, e = [], []
        r = explore(DEMO, replace(FULL, depth=0), on_state=s.append, on_edge=e.append)
        self.assertEqual((len(s), len(e), r.attempts), (1, 0, 1))
        branch = replace(DEMO, step=lambda s, a: (DEMO.actions.index(a),))
        r, g = collect(branch, replace(FULL, queue=1))
        self.assertEqual((r.cutoff, g), ('queue', None))

    def test_parent_links_and_directed_cycles(self):
        m = replace(DEMO, initial=((0,), (2,)))
        result, index = collect(m, FULL)
        self.assertEqual(result.status, 'closed')
        self.assertEqual(index.path((3,)).states, ((2,), (3,)))
        self.assertEqual(index.path((0,)).actions, ())
        for s in ((False,), [0], (55,)):
            with self.assertRaises(ModelError):
                index.path(s)
        cycle = index.cycle()
        self.assertEqual(cycle.states[0], cycle.states[-1])
        for before, action, after in zip(cycle.states[:-1], cycle.actions, cycle.states[1:], strict=True):
            self.assertEqual(index.outgoing[before][action], after)
        with self.assertRaises(TypeError):
            index.outgoing[(0,)]['reset'] = (1,)
        with self.assertRaises(TypeError):
            index.visits[(0,)] = None
        _, few = collect(m, FULL, edges=False)
        self.assertIsNone(few.outgoing)
        with self.assertRaises(ModelError):
            few.cycle()

    def test_recovery_visits_each_state_once_without_replaying_steps(self):
        visits = Counter()
        edges = Counter()

        def choose(s):
            visits[s] += 1
            return 'forward'

        def step(s, a):
            edges[s, a] += 1
            return DEMO.step(s, a)

        r, index = collect(replace(DEMO, step=step), FULL, edges=False, policy=Policy(STOP.goal, choose))
        self.assertEqual((r.transitions, r.attempts), (11, 12))
        self.assertEqual(visits, Counter({(0,): 1, (1,): 1, (2,): 1}))
        self.assertTrue(all(n == 1 for n in edges.values()))
        self.assertIsNone(index.outgoing)
        self.assertEqual(index.recovery.histogram(), {0: 1, 1: 1, 2: 1, 3: 1})
        self.assertEqual(index.recovery.witness.states, ((0,), (1,), (2,), (3,)))
        for goal, bad in [(lambda s: 0, lambda s: 'forward'), (lambda s: False, lambda s: 7)]:
            with self.assertRaises(ModelError):
                collect(DEMO, FULL, policy=Policy(goal, bad))
        for selection in ('missing', None):
            _, bad = collect(DEMO, FULL, policy=Policy(STOP.goal, lambda s: selection))
            self.assertEqual(bad.recovery.status, 'unavailable')
            with self.assertRaises(ModelError):
                bad.recovery.histogram()

    def test_no_recursion_on_long_policy_and_unrestricted_graph(self):
        n = 2500
        long = Model(
            (Field('x', 0, n),),
            ((0,),),
            ('go',),
            lambda s, a: (s[0] + 1,) if s[0] < n - 1 else None,
            can_stop=lambda s: True,
        )
        policy = Policy(lambda s: s[0] == n - 1, lambda s: 'go')
        _, index = collect(long, Limits(n, n, n, 1), policy=policy)
        self.assertIsNone(index.cycle())
        self.assertEqual(index.recovery.distances[(0,)], n - 1)
        self.assertEqual(len(index.path((n - 1,)).states), n)
        cyclic = replace(long, step=lambda s, a: ((s[0] + 1) % n,))
        _, index = collect(cyclic, Limits(n, n, n, 1), policy=Policy(lambda s: False, policy.choose))
        self.assertEqual(len(index.cycle().actions), n)
        self.assertEqual(index.recovery.status, 'cycle')
        self.assertEqual(len(index.recovery.witness.actions), n)

    def test_policy_against_exhaustive_simulation(self):
        # The four states are all initial, so even a component unreachable
        # from state zero must be accounted for. A fifth symbol disables.
        size = 4
        for row in product(range(size + 1), repeat=size - 1):
            m = Model(
                (Field('idx', 0, size),),
                tuple((i,) for i in range(size)),
                ('try', 'stay'),
                lambda s, a: s
                if a == 'stay'
                else None
                if not s[0] or row[s[0] - 1] == size
                else (row[s[0] - 1],),
            )
            _, index = collect(m, FULL, policy=Policy(lambda s: s[0] == 0, lambda s: 'try'))
            distances = {}
            for start in range(size):
                cur = start
                for n in range(size):
                    if cur == 0:
                        distances[(start,)] = n
                        break
                    if cur == size:
                        break
                    cur = row[cur - 1]
            success = len(distances) == size
            self.assertEqual(index.recovery.status == 'terminates', success)
            if success:
                self.assertEqual(index.recovery.distances, distances)
            else:
                self.assertIsNone(index.recovery.distances)
                witness = index.recovery.witness
                if index.recovery.status == 'cycle':
                    self.assertEqual(witness.states[0], witness.states[-1])
                    for u, v in zip(witness.states, witness.states[1:]):
                        self.assertEqual(row[u[0] - 1], v[0])
                else:
                    self.assertEqual(row[witness.states[0][0] - 1], size)


class ActionModels(unittest.TestCase):
    def test_public_tickets_example(self):
        src = ROOT / 'examples/models/tickets.aid'
        raw, spec = src.read_bytes(), src.with_suffix('.json').read_bytes()
        result = evaluate(raw, spec, policy='drain', graph=True)
        self.assertEqual((result['states'], result['transitions'], result['attempts']), (7, 15, 28))
        self.assertEqual(result['policy']['histogram'], {'0': 1, '1': 3, '2': 3})
        bad = evaluate(raw, spec, policy='stalled')
        self.assertEqual(bad['policy']['witness']['actions'], ('Poll',))
        self.assertEqual(
            evaluate(raw, spec, step='unchecked')['trace']['actions'], ('Delay', 'Complete', 'Deliver')
        )

    def test_graph_policy_and_unsigned_extremes(self):
        default = evaluate(AID, encoded())
        self.assertNotIn('graph', default)
        self.assertEqual(default['actions'], {'Next': 0, 'Back': 17, 'Wait': 2**32 - 1})
        r = evaluate(AID, encoded(), graph=True, policy='select_step')
        self.assertEqual(r['status'], 'closed')
        self.assertEqual(r['graph']['initial'], [0])
        self.assertEqual(r['graph']['policy_steps'], [3, 2, 1, 0])
        self.assertEqual(r['graph']['depths'], [0, 1, 2, 3])
        self.assertEqual(len(r['graph']['edges']), r['transitions'])
        self.assertEqual(r['graph']['cycle']['states'], [0, 1, 2, 3, 0])
        self.assertEqual(r['policy']['histogram'], {'0': 1, '1': 1, '2': 1, '3': 1})
        self.assertEqual(r['policy']['witness']['actions'], ('Next',) * 3)
        slim = evaluate(AID, encoded(), policy='select_step')
        self.assertNotIn('graph', slim)
        self.assertTrue(same(slim['policy'], r['policy']))

    def test_hidden_and_wrong_domains_and_modes(self):
        mutated = b'enum Other:u32{A=0;B=17;C=4294967295;}\n' + AID
        for actions in ('Unknown', 'Other', {}, True, 3, {'Next': 0, 'Back': 17}):
            with self.subTest(actions=actions), self.assertRaises(ValueError):
                evaluate(mutated, encoded(actions=actions))
        for decl in [
            b'error Other:u32{Ok=0;}',
            b'enum Other:u64{First=0;}',
            b'value class Other(u32) in 0..4;',
        ]:
            with self.assertRaises(ValueError):
                bind(compile_source((decl + AID).decode()), {**SPEC, 'actions': 'Other'})
        for opts in [
            dict(goal='goal'),
            dict(policy='move_to'),
            dict(policy='status', goal='status'),
            dict(policy='select_step', goal='select_step'),
            dict(policy='law'),
            dict(graph=1),
        ]:
            with self.subTest(opts=opts), self.assertRaises(ValueError):
                evaluate(AID, encoded(), **opts)
        s = {k: v for k, v in SPEC.items() if k != 'can_stop'}
        with self.assertRaisesRegex(ValueError, '--goal'):
            evaluate(AID, json.dumps(s).encode(), policy='select_step')
        self.assertEqual(
            evaluate(AID, json.dumps(s).encode(), policy='select_step', goal='goal')['status'], 'closed'
        )

    def test_qualified_visible_enum_and_raw_command(self):
        data = b"""module ops {pub enum Op:u32 {A=47;B=8;} enum Secret:u32 {Q=1;} }
        record Level { n:u32; }
        proc step(s:edit Level,a:u32)->u32 uses[read(s)] {return 0;}
        proc permits(a:loan Level,k:u32,b:loan Level)->u32 uses[read(a),read(b)] {return 0;}
        """
        m = compile_source(data.decode())
        doc = {k: v for k, v in SPEC.items() if k != 'can_stop'}
        doc.update(step='step', edges=['permits'], actions='ops::Op')
        r = evaluate(data, json.dumps(doc).encode(), graph=True)
        self.assertEqual(list(r['actions'].items()), [('A', 47), ('B', 8)])
        self.assertEqual(r['action_enum'], 'ops::Op')
        for bad in ['Op', 'ops::Secret', m.resolve('ops::Op')]:
            with self.assertRaises(ValueError):
                bind(m, {**doc, 'actions': bad})

    def test_policy_failure_does_not_change_the_search(self):
        for selector, goal, reason in [
            ('alternate', 'goal', 'cycle'),
            ('stuck', 'goal', 'cycle'),
            ('invalid', 'goal', 'unavailable'),
            ('select_step', 'not_done', 'unavailable'),
        ]:
            r = evaluate(AID, encoded(), policy=selector, goal=goal)
            self.assertEqual(
                (r['status'], r['model_status'], r['policy']['status']), ('violation', 'closed', reason)
            )
            self.assertNotIn('histogram', r['policy'])
            self.assertEqual(r['policy']['witness']['states'][0], r['policy']['prefix']['states'][-1])
            if reason == 'cycle':
                self.assertEqual(r['policy']['witness']['states'][0], r['policy']['witness']['states'][-1])
            else:
                d = r['policy']['unavailable']
                self.assertEqual(
                    d, dict(action=None, code=18) if selector == 'invalid' else dict(action='Next', code=0)
                )
        for option in [dict(states=1), dict(attempts=1), dict(depth=0)]:
            r = evaluate(AID, encoded(), policy='select_step', graph=True, overrides=option)
            self.assertEqual(
                (r['status'], r['policy']['status'], r['graph']), ('unknown', 'unchecked', None)
            )
        bad = AID.replace(b'guard b.n>a.n', b'guard b.n==a.n')
        r = evaluate(bad, encoded(), policy='select_step', graph=True)
        self.assertEqual((r['status'], r['policy']['status'], r['graph']), ('violation', 'unchecked', None))
        self.assertEqual(r['trace']['failure']['kind'], 'edge')

    def test_fresh_cli_reproduction_detects_changed_graph_or_policy(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            p = folder / 'test.aid'
            p.write_bytes(AID)
            params = folder / 'spec.json'
            params.write_bytes(encoded())

            def cli(rc, *args):
                r = subprocess.run(
                    [
                        sys.executable,
                        '-B',
                        ROOT / 'aid',
                        'model',
                        p,
                        '--spec',
                        params,
                        '--graph',
                        '--policy',
                        *args,
                    ],
                    capture_output=True,
                    timeout=30,
                )
                self.assertEqual(r.returncode, rc, r.stderr)
                self.assertNotIn(b'Traceback', r.stderr)
                if rc == 2:
                    self.assertFalse(r.stdout)
                return r.stdout

            for key, code in [('select_step', 0), ('stuck', 1)]:
                report = folder / key
                cli(code, key, '-o', report)
                result = json.loads(cli(code, key, '--replay', report))
                self.assertTrue(result.pop('reproduced'))
                self.assertTrue(same(result, json.loads(report.read_bytes())))
                result['graph']['edges'][0]['source'] = False
                report.write_text(json.dumps(result))
                cli(2, key, '--replay', report)
            limited = json.loads(cli(3, 'select_step', '--states', '1'))
            self.assertIsNone(limited['graph'])
