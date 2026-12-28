"""Small trace contracts for non-terminal branches and CQ acknowledgement."""
import unittest

from verification.aid_core import example_ir
from verification.linear_ir import CQ, SQ, counterexample, paths
from verification.proof import z3_api

POST = example_ir('notify', 'aarch64')
ACCEPT = example_ir('completion', 'aarch64')


class LinearIRTests(unittest.TestCase):
    def test_exact_trace_shapes(self):
        sq = paths(POST, SQ)
        cq = paths(ACCEPT, CQ)
        self.assertEqual(sorted(len(t.events) for t in sq), [0, 0, 9, 9])
        self.assertEqual(sorted(len(t.events) for t in cq), [1, 2, 3, 4, 5])
        self.assertEqual(sum(t.events[-1][0] == 'head' for t in cq), 1)
        self.assertEqual(sum(t.events[-1][0] == 'tail' for t in sq if t.events), 2)

    def test_phi_uses_predecessor_labels_not_textual_order(self):
        original = 'phi i64 [ 28, %b3 ], [ 29, %b6 ]'
        reordered = 'phi i64 [ 29, %b6 ], [ 28, %b3 ]'
        self.assertIn(original, POST)
        self.assertEqual(paths(POST.replace(original, reordered), SQ), paths(POST, SQ))

    def test_reject_wrong_edges_or_instructions(self):
        for old, new in [
                ('[ 28, %b3 ]', '[ 28, %b4 ]'),
                ('[ 29, %b6 ]', '[ 29, %b3 ]'),
                ('br label %b5', 'br label %b3'),
                ('ptr %p0tail release', 'ptr %p0head release'),
                ('release, align 4', 'monotonic, align 4'),
                ('%v1 =', 'bad ='),
                ('%v2 =', '%v1 =')]:
            with self.subTest(change=new), self.assertRaises(ValueError):
                paths(POST.replace(old, new, 1), SQ)

    def test_reject_wrong_receipt_access(self):
        for old, new in [
                ('load volatile', 'load'),
                ('ptr %p0, i64 0', 'ptr %p0, i64 4'),
                ('ptr %p0, i64 1', 'ptr %p0head, i64 1'),
                ('icmp eq i64', 'icmp eq i32')]:
            with self.subTest(change=new), self.assertRaises(ValueError):
                paths(ACCEPT.replace(old, new, 1), CQ)

    def test_well_typed_semantic_errors_have_witnesses(self):
        solver = z3_api()
        store = '  store atomic i32 %p0next, ptr %p0tail release, align 4\n'
        too_early = POST.replace(store, '').replace('  %v6 = getelementptr', store + '  %v6 = getelementptr')
        for ir, name in [
                (POST.replace('phi i64 [ 28,', 'phi i64 [ 29,'), SQ),
                (POST.replace('store i64 %p2,', 'store i64 %p1,'), SQ),
                (POST.replace('store atomic i32 %p0next,', 'store atomic i32 0,'), SQ),
                (too_early, SQ),
                (ACCEPT.replace('ret i32 1', 'ret i32 0'), CQ),
                (ACCEPT.replace('store atomic i32 %p0next,', 'store atomic i32 1,'), CQ)]:
            with self.subTest(name=name):
                self.assertIsNotNone(counterexample(solver, ir, name))

    def test_original_pair(self):
        solver = z3_api()
        self.assertIsNone(counterexample(solver, POST, SQ))
        self.assertIsNone(counterexample(solver, ACCEPT, CQ))
