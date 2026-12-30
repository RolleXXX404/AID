"""Grouped queries keep the full conjunction, order and exit conditions."""

from hashlib import sha256
import json
from pathlib import Path
import tempfile
from unittest import TestCase
from unittest.mock import patch

import aidc
from check import compile_source, compile_with_proofs
from model import run
from postcheck import group_claims
from proof_profile import Session
import solver_bridge
from syntax import AidError


def family(count=17, *, bad=(), undefined=False):
    test = ' && '.join(f'i!={n + 3}' for n in bad)
    predicate = 'result==x' if not bad else f'({test}) || ' + ('x+1>x' if undefined else 'result>x')
    return (
        f'proc sample(x:u32)->u32 uses[] ensures [all i in 4..{count + 4} {{ {predicate} }}] {{return x;}}'
    )


def helper(bound):
    return f"""fn lookup(x:u32)->u32 requires[x<8,x!=6] ensures [result==x, result<8]=x;
       proc caller(x:u32)->u32 uses[] ensures[all i in 0..10 {{result<8}}]{{
         guard x<{bound} else return 0; return lookup(x);
       }}"""


def assertions(text):
    return [line for line in text.splitlines() if line.startswith('(assert (not ')]


def negative_cases():
    for failures in ((1, 9), (7, 8), (8, 9), (9, 14), (15, 17), (16, 17), (17,)):
        for undefined in (False, True):
            yield family(bad=failures, undefined=undefined), failures[0], undefined


class GroupTests(TestCase):
    def test_complete_ordered_partition_and_last_partial_group(self):
        for size in range(1, 9):
            for count in (1, 2, 7, 8, 9, 16, 17, 65):
                for leading in range(count + 1):
                    groups = solver_bridge.groups(count, leading, size)
                    if groups is None:
                        self.assertTrue(size == 1 or count - leading <= 1)
                        continue
                    self.assertEqual([i for a, b in groups for i in range(a, b)], list(range(count)))
                    self.assertTrue(
                        all(0 < b - a <= size and (a >= leading or b == a + 1) for a, b in groups)
                    )
        for args in ((1, 2, 3), (0, 0, 1), (3, -1, 2), (4, 1, 0), (2, 0, 9), (3, 0, False)):
            with self.assertRaises(solver_bridge.SolverError):
                solver_bridge.groups(*args)
        for size in (0, -1, 9, True, 1.0):
            with self.assertRaises(ValueError), group_claims(size):
                self.fail('accepted invalid width')

    def test_queries_and_code(self):
        original, (single,) = compile_with_proofs(family())
        self.assertNotIn('group_size', single.summary())
        for size in range(2, 9):
            with group_claims(size):
                module, (proof,) = compile_with_proofs(family())
                self.assertEqual(module.ir, original.ir)
                self.assertEqual(proof.conditions, 17)
                self.assertEqual(
                    single.query.partition('(push 1)')[0], proof.query.partition('(push 1)')[0]
                )
                expected = []
                for first in range(0, 17, size):
                    terms = [f'claim{i}' for i in range(first, min(17, first + size))]
                    check = terms[0] if len(terms) == 1 else '(and ' + ' '.join(terms) + ')'
                    expected.append(f'(assert (not {check}))')
                self.assertEqual(assertions(proof.query), expected)
                self.assertEqual(proof.summary()['solver_queries'], len(expected))
        self.assertEqual(compile_with_proofs(family())[1][0].query, single.query)

    def test_first_false_or_undefined_member_and_real_input(self):
        original = compile_source(family())
        for src, number, undefined in negative_cases():
            with self.subTest(first=number, undefined=undefined), group_claims(8):
                with self.assertRaises(AidError) as failed:
                    compile_source(src)
                ex = failed.exception
                self.assertEqual(ex.code, 'E72')
                c = ex.counterexample
                self.assertEqual(c['condition'], number)
                self.assertEqual(c['cause'], 'undefined' if undefined else 'false')
                self.assertEqual(c['family'], dict(binder='i', index=number + 3))
                value = int(c['inputs']['x'])
                self.assertEqual(run(original, 'sample', [value])['result'], int(c['result']))
                if undefined:
                    self.assertEqual(value, 2**32 - 1)

    def test_entry_and_call_requirements_are_not_grouped(self):
        with group_claims(8):
            _, (inner, outer) = compile_with_proofs(helper(6))
            self.assertEqual((inner.conditions, inner.summary()['solver_queries']), (2, 2))
            self.assertEqual((outer.conditions, outer.summary()['solver_queries']), (12, 4))
            self.assertEqual(
                assertions(outer.query)[:2], ['(assert (not claim0))', '(assert (not claim1))']
            )
            self.assertEqual(assertions(outer.query)[-1], '(assert (not (and claim10 claim11)))')
            with self.assertRaises(AidError) as rejected:
                compile_source(helper(7))
            self.assertEqual(rejected.exception.code, 'E76')
            self.assertEqual(rejected.exception.counterexample['condition'], 2)
            with self.assertRaises(AidError) as rejected:
                compile_source(helper(6).replace('x!=6', 'x>9'))
            self.assertEqual(rejected.exception.code, 'E75')

    def test_profile_and_cache_are_scoped_by_schedule(self):
        with Session() as session:
            for n in (1, 8, 4, 8, 1):
                with group_claims(n):
                    _, (p,) = compile_with_proofs(family())
                    self.assertEqual(
                        session.records[-1]['query_sha256'], sha256(p.query.encode()).hexdigest()
                    )
            self.assertEqual([x['reused'] for x in session.records], [False, False, False, True, True])
            steps = session.records[1]['checks']
            self.assertEqual(len(steps), 3)
            self.assertEqual([x['claim'] for x in steps], [1, 9, 17])
            self.assertEqual([x['family']['index'] for x in steps[1]['members']], list(range(12, 20)))
            self.assertEqual(steps[2]['family'], dict(binder='i', index=20))

    def test_unknown_stops_at_group_without_refinement(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            src = folder / 'f.aid'
            src.write_text(family())
            dump = folder / 'unknown.smt2'
            obj = folder / 'f.o'
            args = [
                'aidc.py',
                'obj',
                str(src),
                '-o',
                str(obj),
                '--group-claims',
                '8',
                '--diagnostic-format=json',
                '--dump-unknown',
                str(dump),
            ]
            with (
                patch(
                    'solver_bridge.solve_grouped', side_effect=solver_bridge.Unknown(1, 'budget')
                ) as group,
                patch('solver_bridge.solve_span') as singles,
                patch('sys.argv', args),
                patch('aidc.emit') as emit,
                self.assertRaises(SystemExit) as stopped,
            ):
                aidc.main()
            info = json.loads(stopped.exception.code)['proof']
            self.assertEqual(
                (info['phase'], info['first_condition'], info['last_condition'], info['query']),
                ('ensures_group', 9, 16, 2),
            )
            self.assertNotIn('condition', info)
            self.assertEqual(group.call_count, 1)
            singles.assert_not_called()
            emit.assert_not_called()
            self.assertFalse(obj.exists())
            data = dump.read_text()
            self.assertEqual(data.count('(check-sat'), 2)
            self.assertEqual(
                assertions(data)[-1],
                '(assert (not (and claim8 claim9 claim10 claim11 claim12 claim13 claim14 claim15)))',
            )
            self.assertEqual(dump.stat().st_mode & 0o077, 0)

    def test_inconclusive_refinement_has_its_own_exact_context(self):
        with group_claims(8):
            for response in (None, (0, {}), (17, {})):
                with (
                    patch('solver_bridge.solve_span', return_value=response),
                    self.assertRaises(AidError) as e,
                ):
                    compile_source(family(bad=(11,)))
                self.assertEqual(e.exception.code, 'E74')
            with (
                patch('solver_bridge.solve_span', side_effect=solver_bridge.Unknown(9, 'cancelled')),
                self.assertRaises(AidError) as e,
            ):
                compile_source(family(bad=(11,)))
            error = e.exception
            self.assertEqual(error.code, 'E74')
            self.assertTrue(error.proof['refinement'])
            self.assertEqual(error.proof['condition'], 10)
            self.assertEqual(error.proof['family'], dict(binder='i', index=13))
            self.assertEqual(error.proof['query'], 2)
            self.assertEqual(
                assertions(error.unproved_queries), ['(assert (not claim8))', '(assert (not claim9))']
            )
            self.assertFalse(hasattr(error, 'counterexample') and error.counterexample)
            with (
                patch('solver_bridge.solve_grouped', side_effect=solver_bridge.Unknown(15)),
                self.assertRaises(AidError) as e,
            ):
                compile_source(family())
            self.assertEqual(e.exception.code, 'E74')
            self.assertFalse(hasattr(e.exception, 'unproved_program'))

    def test_profile_does_not_cache_partial_group_results(self):
        with group_claims(8), Session() as session:
            with patch('solver_bridge.solve_grouped', return_value=None), self.assertRaises(AidError) as e:
                compile_source(family())
            self.assertEqual(e.exception.code, 'E74')
            self.assertFalse(session.records)
            compile_source(family())
            self.assertFalse(session.records[-1]['reused'])
