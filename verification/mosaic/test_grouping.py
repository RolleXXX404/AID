"""A group includes every adjacent conjunct, including failures at both boundaries."""

import unittest
from unittest.mock import Mock

from solver_bridge import BOUNDED_CONTEXT
from verification.proof import z3_api
from .grouping import group, replay


def query(bad=None):
    text = '(set-logic QF_BV)\n(set-option :timeout 5000)\n'
    for i in range(136):
        term = 'false' if i == bad else 'true'
        text += f'(define-fun claim{i} () Bool {term})\n'
    for i in range(136):
        text += f'(push 1)\n(assert (not claim{i}))\n{BOUNDED_CONTEXT}\n(pop 1)\n'
    return text.encode()


class Groups(unittest.TestCase):
    def test_grouped_and_replayed(self):
        lib = z3_api()
        for width in (1, 8, 136):
            head, checks = group(query(), width)
            result = replay(lib, head, checks, width)
            self.assertEqual(len(result['queries_ns']), 136 // width)
            self.assertEqual(result['status'], 'unsat')
        for bad in (0, 7, 8, 127, 128, 135):
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, 'SAT'):
                replay(lib, *group(query(bad), 8), 8)

    def test_missing_duplicate_or_changed_command(self):
        text = query()
        for wrong in (
            text.replace(b'claim135))', b'claim0))'),
            text[: text.rindex(b'(push 1)')],
            text.replace(BOUNDED_CONTEXT.encode(), b'(check-sat)', 1),
            text.replace(b':timeout 5000', b':timeout 9000'),
        ):
            with self.assertRaises(ValueError):
                group(wrong, 8)

    def test_unknown_stops_at_the_exact_group(self):
        lib = Mock()
        lib.Z3_eval_smtlib2_string.side_effect = [b'', b'unsat\n', b'unknown\n']
        result = replay(lib, *group(query(), 8), 8)
        self.assertEqual(result['status'], 'UNKNOWN')
        self.assertEqual((result['first'], result['last']), (9, 16))
        self.assertEqual(lib.Z3_eval_smtlib2_string.call_count, 3)
        lib.Z3_del_context.assert_called_once()
