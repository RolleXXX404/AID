"""The contract is fixed independently of the actual adapter graph."""

from dataclasses import replace
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

from check import compile_source
from mutation_model import Inconclusive
from verification.handoff import (
    Area,
    At,
    Branch,
    Call,
    Change,
    Contract,
    Fixed,
    Gate,
    Link,
    Rejected,
    Schedule,
    Stage,
    Stop,
    verify,
)
from verification.handoff.execution import execute, identity
from verification.handoff.forward import track
from verification.handoff.reverse import audit


class HandoffTests(TestCase):
    @classmethod
    def setUpClass(cls):
        source = (Path(__file__).resolve().parents[1] / 'verification/lab/Handoff.aid').read_text('ascii')
        mod = compile_source(source)
        cls.units = {name: (source, mod) for name in mod.exports}
        fill, take = (Stage.bind(source, mod, name) for name in ('fill', 'take'))
        cls.stages = (('make', fill), ('use', take))
        cls.contract = Contract(
            cls.stages,
            (
                Link(None, 'reading', 0, 'make', 'x'),
                Link('make', 'block', 1, 'use', 'data'),
            ),
            (Gate('use', 'done'),),
        )
        cls.a = Call('make', fill, (At('pool', 1), At('reading')), 'use', 'bad')
        cls.b = Call('use', take, (At('pool', 2),), 'done', 'bad')
        cls.areas = (Area('pool', 6), Area('reading', 1), Area('other', 6))
        cls.memory = dict(pool=[300] * 6, reading=[27], other=[333] * 6)

    def plan(self, *steps):
        return Schedule(self.areas, (*steps, Stop('done'), Stop('bad')))

    def both_reject(self, plan, contract=None):
        for checker in (track, audit):
            with self.subTest(checker=checker.__name__), self.assertRaises(Rejected):
                checker(plan, contract or self.contract)

    def test_partial_transfer_and_replay(self):
        plan = self.plan(self.a, self.b)
        self.assertEqual(verify(plan, self.contract)['words'], 3)
        data = execute(plan, self.units, self.memory)
        self.assertEqual(data['stop'], 'done')
        self.assertEqual(data['events'][1]['arguments'], [[27, 27]])
        self.assertEqual(data['storage']['pool'], [300, 27, 27, 27, 27, 300])
        self.assertEqual(execute(plan, self.units, dict(self.memory, reading=[256]))['stop'], 'bad')
        self.assertEqual(self.memory['pool'], [300] * 6)
        alternate = self.plan(self.a, replace(self.b, args=(At('other', 2),)))
        self.both_reject(alternate)
        self.assertNotEqual(identity(plan, self.contract), identity(alternate, self.contract))
        self.assertEqual(execute(alternate, self.units, self.memory)['stop'], 'bad')

    def test_wrong_version_even_when_values_match(self):
        for op in ('write', 'acquire'):
            for index in range(6):
                plan = self.plan(
                    replace(self.a, ok='e'), Change('e', op, At('pool', index), 'use', 27), self.b
                )
                if index in (2, 3):
                    self.both_reject(plan)
                else:
                    self.assertEqual(verify(plan, self.contract)['words'], 3)
            independent = self.plan(Change('new', op, At('reading'), 'make', 27), self.a, self.b)
            self.both_reject(independent)
            self.assertEqual(execute(independent, self.units, self.memory)['stop'], 'done')

    def test_success_only_and_intersection_of_all_reachable_paths(self):
        self.both_reject(self.plan(replace(self.a, fail='use'), self.b))
        self.both_reject(self.plan(self.a, replace(self.b, fail='done')))
        self.both_reject(self.plan(Branch('bypass', 'use', 'make'), self.a, self.b))
        for index in (2, 5):
            for fixed in (None, True, False):
                plan = self.plan(
                    replace(self.a, ok='fork'),
                    Branch('fork', 'use', 'write', fixed),
                    Change('write', 'write', At('pool', index), 'use', 300),
                    self.b,
                )
                if index == 2 and fixed is not True:
                    self.both_reject(plan)
                else:
                    self.assertEqual(verify(plan, self.contract)['reachable'], 5 if fixed is True else 6)
        # Exponentially many paths, but only two incoming states per join.
        branches = [Branch(f's{i}', f's{i + 1}', f's{i + 1}') for i in range(200)]
        plan = self.plan(replace(self.a, ok='s0'), *branches, Branch('s200', 'use', 'use'), self.b)
        self.assertEqual(verify(plan, self.contract)['reachable'], 205)

    def test_borrow_end_does_not_restore_stale_proof(self):
        def scoped(op):
            return self.plan(
                replace(self.a, ok='b'),
                Change('b', op, At('pool'), 'finish'),
                Change('finish', 'end', At('pool', via='b'), 'use'),
                self.b,
            )

        verify(scoped('loan'), self.contract)
        self.both_reject(scoped('edit'))
        expired = replace(self.b, args=(At('pool', 2, 'b'),))
        self.both_reject(self.plan(*scoped('loan').steps[:3], expired))
        acquire = Change('b', 'edit', At('pool'), 'make')
        made = replace(self.a, args=(At('pool', 1, 'b'), At('reading')), ok='end', fail='failed')
        end = Change('end', 'end', At('pool', via='b'), 'use')
        failed = Change('failed', 'end', At('pool', via='b'), 'bad')
        self.both_reject(self.plan(acquire, made, end, failed, self.b))
        moved = self.plan(
            replace(self.a, ok='m'),
            Change('m', 'move', At('pool'), 'use'),
            replace(self.b, args=(At('pool', 2, 'm'),)),
        )
        self.both_reject(moved)
        self.both_reject(self.plan(replace(self.a, ok='d'), Change('d', 'drop', At('pool'), 'use'), self.b))

    def test_reject_lease_conflicts_and_unresolved_lifetimes(self):
        for steps in (
            (Change('l', 'loan', At('pool'), 'make'), self.a, self.b),
            (
                Change('l', 'loan', At('pool'), 'make'),
                replace(self.a, args=(At('pool', 1, 'l'), At('reading'))),
                self.b,
            ),
            (
                replace(self.a, ok='l'),
                Change('l', 'loan', At('pool'), 'use'),
                replace(self.b, args=(At('pool', 2, 'l'),)),
            ),
            (Branch('fork', 'make', 'l'), Change('l', 'loan', At('pool'), 'make'), self.a, self.b),
        ):
            self.both_reject(self.plan(*steps))

    def test_wrong_branch_width_range_procedure_and_fixed_argument(self):
        plan = self.plan(self.a, self.b)
        for actual in (
            self.plan(replace(self.a, test=1), self.b),
            self.plan(replace(self.a, stage=replace(self.a.stage, digest='abc')), self.b),
            self.plan(self.a, replace(self.b, args=(At('pool', 5),))),
            self.plan(self.a, replace(self.b, ok='make')),
            self.plan(replace(self.a, ok='bad'), self.b),
            replace(plan, areas=(Area('pool', 6, 64), *self.areas[1:])),
            replace(plan, areas=(Area('pool', 6, writable=False), *self.areas[1:])),
        ):
            with self.assertRaises(Rejected):
                verify(actual, self.contract)
        spec = replace(self.contract, links=self.contract.links[1:], fixed=(Fixed('make', 'x', 27),))
        verify(self.plan(replace(self.a, args=(At('pool', 1), 27)), self.b), spec)
        self.both_reject(self.plan(replace(self.a, args=(At('pool', 1), 28)), self.b), spec)

    def test_consumption_during_a_live_lease(self):
        begin = Change('lend', 'loan', At('pool'), 'use')
        use = replace(self.b, args=(At('pool', 2, 'lend'),), ok='release', fail='cancel')
        release = Change('release', 'end', At('pool', via='lend'), 'done')
        cancel = Change('cancel', 'end', At('pool', via='lend'), 'bad')
        allowed = self.plan(replace(self.a, ok='lend'), begin, use, release, cancel)
        self.assertEqual(verify(allowed, self.contract)['links'], 2)
        self.assertEqual(execute(allowed, self.units, self.memory)['stop'], 'done')
        hidden = replace(use, args=(At('pool', 2),))
        self.both_reject(self.plan(replace(self.a, ok='lend'), begin, hidden, release, cancel))

    def test_budgets_and_model_identity(self):
        plan = self.plan(self.a, self.b)
        with patch('verification.handoff.forward.MAX_WORK', 1), self.assertRaises(Inconclusive):
            verify(plan, self.contract)
        text, unit = self.units['fill']
        with self.assertRaises(ValueError):
            Stage.bind(text + ' ', unit, 'fill')
        modified = text.replace('x <= 255', 'x <= 256', 2)
        with self.assertRaisesRegex(Rejected, 'another checked unit'):
            execute(plan, {**self.units, 'fill': (modified, compile_source(modified))}, self.memory)

    def test_terminal_words_must_remain_unchanged(self):
        extra = Link(None, 'other', 0, 'done', 'other')
        contract = replace(self.contract, links=(*self.contract.links, extra))
        verify(self.plan(self.a, self.b), contract)
        final = replace(self.b, ok='late')
        self.both_reject(
            self.plan(self.a, final, Change('late', 'write', At('other', 5), 'done', 333)), contract
        )
        self.both_reject(self.plan(self.a, final, Change('late', 'drop', At('other'), 'done')), contract)
