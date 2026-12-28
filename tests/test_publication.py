"""Mutate decoded instruction lists to test rejection by the AArch64 recognizer."""
import unittest

from aidllvm import emit
from verification.aid_core import example_ir
from verification.publication import check_paths, instructions


def code(module, name, opt):
    return instructions(emit(example_ir(module, 'aarch64'), 'aarch64', 'obj', opt), name)


class PublicationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sq = code('ring', 'post_signal', 2)
        cls.debug = code('ring', 'post_signal', 0)
        cls.cq = code('queue', 'post_completion', 2)

    def test_stack_and_all_paths(self):
        self.assertEqual(check_paths('post_signal', self.debug), 48)
        self.assertEqual(check_paths('post_signal', self.sq), 0)
        self.assertEqual(check_paths('post_completion', self.cq), 0)

    def test_store_before_guard_would_touch_cancelled_row(self):
        # Even if the success path would restore the expected value later.
        modified = ['str x3, [x0]'] + self.sq
        with self.assertRaisesRegex(ValueError, 'wrong value|extra row write|cancellation'):
            check_paths('post_signal', modified)

    def test_transient_store_on_cancel(self):
        pos = self.sq.index('mov w0, #1')
        modified = self.sq[:pos] + ['str x3, [x0]'] + self.sq[pos:]
        with self.assertRaisesRegex(ValueError, 'cancellation'):
            check_paths('post_signal', modified)

    def test_early_release_or_non_atomic_store(self):
        for body, name in [(self.cq, 'post_completion'), (self.sq, 'post_signal')]:
            code = body.copy()
            release = next(i for i, ins in enumerate(body) if ins.startswith('stlr'))
            first = next(i for i, ins in enumerate(body) if ins.startswith('stp'))
            code[release], code[first] = code[first], code[release]
            with self.assertRaisesRegex(ValueError, 'early'):
                check_paths(name, code)
            code = body.copy()
            code[release] = code[release].replace('stlr', 'str')
            with self.assertRaisesRegex(ValueError, 'release store'):
                check_paths(name, code)

    def test_wrong_ticket_and_wrong_value(self):
        for before, after, reason in [
            ('stlr w2, [x1]', 'stlr w9, [x1]', 'ticket'),
            ('mov w9, #28', 'mov w9, #1', 'wrong value'),
            ('stp x4, x5, [x8, #16]', 'stp x5, x4, [x8, #16]', 'wrong value'),
            ('mov w0, #1', 'mov w0, #0', 'status'),
        ]:
            modified = self.sq.copy()
            modified[modified.index(before)] = after
            with self.subTest(after=after), self.assertRaisesRegex(ValueError, reason):
                check_paths('post_signal', modified)

    def test_stack_spill_and_return(self):
        for before, after, reason in [
            ('str x5, [sp]', 'str x5, [sp, #48]', 'outside stack'),
            ('str x5, [sp]', 'str x5, [sp, #8]', 'overlapping spills'),
            ('add sp, sp, #48', 'add sp, sp, #16', 'stack adjustment'),
        ]:
            modified = self.debug.copy()
            modified[modified.index(before)] = after
            with self.subTest(after=after), self.assertRaisesRegex(ValueError, reason):
                check_paths('post_signal', modified)

    def test_reject_unknown_branch_and_extra_code(self):
        for text, reason in [('b #0', 'cycle'), ('b #1024', 'branch'), ('nop', 'unreviewed')]:
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, reason):
                check_paths('post_signal', [text] + self.sq)
        with self.assertRaisesRegex(ValueError, 'unexamined'):
            check_paths('post_signal', self.sq + ['ret'])

    def test_cq_source_must_be_disjoint_and_complete(self):
        code = self.cq.copy()
        code[0] = 'ldp x8, x9, [x0]'
        with self.assertRaisesRegex(ValueError, 'row access'):
            check_paths('post_completion', code)
        code = self.cq.copy()
        code[1] = 'ldp x10, x11, [x3, #24]'
        with self.assertRaisesRegex(ValueError, 'completion read'):
            check_paths('post_completion', code)


class NotifyPublicationTests(unittest.TestCase):
    def test_joined_notify_machine_paths(self):
        for opt in range(4):
            with self.subTest(opt=opt):
                self.assertEqual(check_paths('post_notify', code('notify','post_notify',opt)),
                                 80 if opt == 0 else 0)

    def test_wait_must_clear_mask(self):
        program = code('notify','post_notify',2)
        program[program.index('mov x5, xzr')] = 'mov x5, x5'
        with self.assertRaisesRegex(ValueError, 'wrong value in word 3'):
            check_paths('post_notify',program)

    def test_bad_mode_must_cancel(self):
        program = code('notify','post_notify',2)
        program[program.index('mov w0, #2')] = 'mov w0, #0'
        with self.assertRaisesRegex(ValueError, 'incorrect return status'):
            check_paths('post_notify',program)


class ReceiptPublicationTests(unittest.TestCase):
    def test_sixteen_equality_patterns(self):
        for opt in range(4):
            with self.subTest(opt=opt):
                self.assertEqual(check_paths('accept_cqe', code('completion','accept_cqe',opt)),
                                 48 if opt == 0 else 0)

    def test_no_head_release_on_mismatch(self):
        program = code('completion','accept_cqe',2)
        program[program.index('mov w0, #1')] = 'stlr w2, [x1]'
        with self.assertRaisesRegex(ValueError, 'invalid consumption'):
            check_paths('accept_cqe', program)

    def test_wrong_expected_word_and_wrong_head(self):
        original = code('completion','accept_cqe',2)
        for before, after in [('cmp x8, x4','cmp x8, x5'),
                              ('stlr w2, [x1]','str w2, [x1]'),
                              ('ldr x8, [x0]','str x8, [x0]')]:
            modified = original.copy()
            modified[modified.index(before)] = after
            with self.subTest(after=after), self.assertRaises(ValueError):
                check_paths('accept_cqe', modified)
