"""Reachability is established by the current model, not by an arbitrary snapshot."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from casecheck import evaluate
from check import compile_source
from finite_check import evaluate as explore
from model import run
from tool_reports import parse

ROOT = Path(__file__).resolve().parents[1]
DEMO = ROOT / 'examples/models/tickets.aid'
RAW = DEMO.read_bytes()
SPEC = DEMO.with_suffix('.json').read_bytes()
LAST = [dict(head=2, delayed=1, paid=1), 23]
DIVERGENT = b"""
record Sample { n:u32; }
proc primary(s:edit Sample,cmd:u32)->u32 uses[read(s), write(s)] {
    if cmd==1 {s.n=1;return 0;}
    if cmd==2 {s.n=2;return 0;}
    if s.n<3 {return 0;}
    return 1;
}
proc peer(s:edit Sample,cmd:u32)->u32 uses[read(s), write(s)] {
    if cmd==1 {s.n=3;return 0;}
    if cmd==2 {s.n=2;return 0;}
    return 1;
}
"""
SMALL = json.dumps(
    dict(
        format='aid.model',
        version=1,
        step='primary',
        fields={'n': [1, 4]},
        initial=[{'n': 3}],
        actions={'first': 1, 'second': 2, 'check': 3},
        invariants=[],
        edges=[],
        assumptions=[],
        limits=dict(states=3, depth=3, attempts=9, queue=3),
    )
).encode()


def compare(**opts):
    return evaluate(RAW, 'deliver', against='unchecked', model=SPEC, **opts)


class Reachability(unittest.TestCase):
    def test_bfs_returns_executable_history_with_same_prefix(self):
        for enabled, attempts in [(False, 15), (True, 10)]:
            r = compare(enabled_only=enabled)
            self.assertEqual((r['status'], r['checked']), ('difference', attempts))
            self.assertFalse(r['proves_equivalence'])
            self.assertEqual(r['model']['states'], 7)
            self.assertGreater(r['model']['rejected_shrinks'], 0)
            for x in ('original', 'reduced'):
                self.assertEqual(r[x]['args'], LAST)
                prefix = r[x]['prefix']
                self.assertEqual(prefix['actions'], ('Delay', 'Complete'))
                self.assertEqual(prefix['codes'], [7, 11])
                self.assertTrue(prefix['enabled'] and prefix['same_states'])
                self.assertEqual(prefix['action'], 'Deliver')
                m = compile_source(RAW.decode())
                for step in ('deliver', 'unchecked'):
                    states = prefix['states']
                    for a, command, b in zip(states[:-1], prefix['codes'], states[1:], strict=True):
                        self.assertEqual(run(m, step, [a, command])['objects']['s'], b)
            self.assertEqual(r['difference']['path'], ['objects', 's', 'head'])
        all_codes = compare(observe='result')
        self.assertEqual((all_codes['status'], all_codes['checked']), ('sampled', 28))
        self.assertEqual(compare(observe='result', enabled_only=True)['checked'], 15)
        self.assertEqual(compare(count=14)['status'], 'sampled')

    def test_explicit_and_unreachable_admissible_inputs(self):
        # Both predicates pass, but the second ticket cannot be closed
        # while an acknowledgement for the first is still pending.
        bad = [dict(head=3, delayed=1, paid=2), 23]
        where = ['order', 'account']
        r = evaluate(RAW, 'deliver', args=bad, where=where)
        self.assertEqual(r['status'], 'generated')
        with self.assertRaisesRegex(ValueError, 'unreachable'):
            compare(args=bad, where=where)
        disabled = [dict(head=1, delayed=0, paid=0), 23]
        self.assertEqual(compare(args=disabled)['status'], 'sampled')
        with self.assertRaisesRegex(ValueError, 'disabled'):
            compare(args=disabled, enabled_only=True)
        self.assertEqual(compare(args=LAST, where=where)['reduced']['args'], LAST)
        self.assertEqual(compare(args=[LAST[0], 'Command.Deliver'])['original']['args'], LAST)
        s = parse(SPEC)
        s['initial'] = [LAST[0], s['initial'][0]]
        multi = evaluate(RAW, 'deliver', against='unchecked', model=json.dumps(s).encode(), args=LAST)
        self.assertEqual(multi['reduced']['prefix']['states'], [LAST[0]])

    def test_prefix_divergence_is_not_hidden_by_reduction(self):
        def difference(n):
            return evaluate(
                DIVERGENT, 'primary', against='peer', args=[{'n': n}, 3], model=SMALL, observe='result'
            )

        r = difference(2)
        self.assertEqual(r['model']['divergent_prefixes'], 1)
        self.assertTrue(r['reduced']['prefix']['same_states'])
        self.assertEqual(r['reduced']['args'], [{'n': 2}, 3])
        self.assertFalse(difference(1)['reduced']['prefix']['same_states'])
        ref = DIVERGENT.replace(b's.n=1;', b's.n=3;').replace(
            b'if s.n<3 {return 0;}', b'if s.n<3 {return 1;}'
        )
        r = evaluate(DIVERGENT, 'primary', reference=ref, model=SMALL, args=[{'n': 1}, 3])
        self.assertFalse(r['original']['prefix']['same_states'])

    def test_generated_cases_use_a_compact_parent_table_and_respect_ranges(self):
        r = evaluate(
            RAW,
            'deliver',
            model=SPEC,
            ranges={'s.head': (2, 4), 'command': (23, 24)},
            where=['account'],
            enabled_only=True,
        )
        self.assertEqual(r['status'], 'generated')
        index = {row['id']: row for row in r['model']['index']}
        self.assertEqual(len(index), len(r['model']['index']))
        self.assertEqual(r['checked'], 3)
        for item in r['cases']:
            state, action = item['args']
            self.assertGreaterEqual(state['head'], 2)
            self.assertEqual(action, 23)
            self.assertTrue(item['position']['enabled'])
            at = item['position']['state']
            self.assertEqual(index[at]['state'], state)
            n = 0
            while index[at]['parent'] is not None:
                n += 1
                parent = index[at]['parent']
                self.assertLess(parent, at)
                at = parent
            self.assertEqual(n, item['position']['depth'])
        one = evaluate(RAW, 'deliver', model=SPEC, count=1)
        self.assertEqual(len(one['model']['index']), 1)
        self.assertEqual(one['checked'], 1)
        pinned = compare(args=LAST, ranges={'s.head': (2, 3), 's.delayed': (1, 2), 'command': (23, 24)})
        self.assertEqual(pinned['reduced']['args'], LAST)

    def test_budget_and_invalid_model_never_claim_success(self):
        over = compare(max_words=4)
        self.assertEqual((over['status'], over['cutoff'], over['checked']), ('unknown', 'input_words', 1))
        empty = compare(ranges={'s.head': (9, 10)})
        self.assertEqual((empty['status'], empty['cutoff']), ('unknown', 'empty_domain'))
        for opts in [
            dict(max_draws=2),
            dict(seed=83),
            dict(args=LAST, count=2),
            dict(trace_report=b'{}', args=LAST),
        ]:
            with self.assertRaises(ValueError):
                compare(**opts)
        with self.assertRaisesRegex(ValueError, 'model step'):
            evaluate(RAW, 'unchecked', model=SPEC)
        with self.assertRaises(ValueError):
            evaluate(RAW, 'deliver', enabled_only=True)
        for depth in (1, 12):
            spec = parse(SPEC)
            spec['limits']['depth'] = depth
            spec['step'] = 'unchecked'
            with patch('casecheck.trace', side_effect=AssertionError):
                limited = evaluate(RAW, 'unchecked', against='deliver', model=json.dumps(spec).encode())
            self.assertEqual(limited['status'], 'unknown')
            self.assertEqual(limited['model']['status'], 'unknown' if depth == 1 else 'violation')
            self.assertNotIn('reduced', limited)
            if depth == 12:
                self.assertEqual(limited['model']['trace']['states'][-1]['paid'], 1)

    def test_from_trace_rechecks_law_location_and_full_search(self):
        failure = explore(RAW, SPEC, step='unchecked')
        trace = json.dumps(failure).encode()
        r = compare(trace_report=trace)
        self.assertEqual((r['status'], r['input'], r['checked']), ('difference', 'model_trace', 1))
        self.assertEqual(r['original']['args'], LAST)
        for patch_key, value in [
            ('depth', 2),
            ('source_sha256', '0' * 64),
            ('actions', {}),
            ('step', 'deliver'),
        ]:
            with self.assertRaisesRegex(ValueError, 'repeated search'):
                compare(trace_report=json.dumps({**failure, patch_key: value}).encode())
        failure['trace']['states'][0]['paid'] = False
        with self.assertRaisesRegex(ValueError, 'repeated search'):
            compare(trace_report=json.dumps(failure).encode())
        with self.assertRaisesRegex(ValueError, 'violation caused'):
            evaluate(
                RAW,
                'deliver',
                model=SPEC,
                against='deliver',
                trace_report=json.dumps(explore(RAW, SPEC)).encode(),
            )

    def test_cli_rejects_replaced_prefix_or_option_drift(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            trace = folder / 'violation.json'
            spec = DEMO.with_suffix('.json')
            cmd = [sys.executable, '-B', ROOT / 'aid']
            failure = subprocess.run(
                [*cmd, 'model', DEMO, '--step', 'unchecked', '--spec', spec, '-o', trace],
                capture_output=True,
                timeout=30,
            )
            self.assertEqual(failure.returncode, 1)
            path = folder / 'case.json'

            def call(rc, *extra):
                p = subprocess.run(
                    [
                        *cmd,
                        'cases',
                        DEMO,
                        '--proc',
                        'deliver',
                        '--against',
                        'unchecked',
                        '--model',
                        spec,
                        '--from-trace',
                        trace,
                        *extra,
                    ],
                    capture_output=True,
                    timeout=30,
                )
                self.assertEqual(p.returncode, rc, p.stderr)
                if rc == 2:
                    self.assertFalse(p.stdout)
                self.assertNotIn(b'Traceback', p.stderr)
                return p

            call(1, '-o', path)
            self.assertTrue(json.loads(call(1, '--replay', path).stdout)['reproduced'])
            call(2, '--enabled-only', '--replay', path)
            value = parse(path.read_bytes())
            value['reduced']['prefix']['codes'][0] = 0
            path.write_text(json.dumps(value))
            call(2, '--replay', path)
            path.unlink()
            trace.write_text('{}')
            call(2, '-o', path)
            self.assertFalse(path.exists())
