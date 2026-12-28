"""Rejection tests for the limited LLVM-to-SMT translation, independent of Z3."""
from pathlib import Path
import unittest

from verification.contracts import INPUTS, functions
from verification.proof import translate, translate_tree

ROOT = Path(__file__).resolve().parents[1]
DECODER = (ROOT / 'verification/ipc.ll').read_text(encoding='ascii')
ENCODER = functions('wire/msg_info.aid', False)['ipc_encode']
SPACE = functions('queue.aid', False)['sq_space']


def space(ir):
    return translate_tree(ir, 'sq_space', ('head', 'tail', 'entries'), 32, snapshot=True)


class ProofTranslation(unittest.TestCase):
    def test_strict_decoder(self):
        self.assertIn('bvlshr', translate(DECODER))
        for before, after in [
            ('lshr i64', 'shl i64'), ('add i64', 'add nuw i64'),
            ('%p0, 16', '%p1, 16'), ('%p0, 16', '%p0, 64'),
            ('%p0, 16', '%p0, %p0'), ('%v2 =', '%v1 ='),
            ('label %b2', 'label %b1'), ('ret i64 0', 'unreachable'),
            ('entry:', 'entry:\n  call void @other()'),
        ]:
            with self.subTest(before=before, after=after), self.assertRaises(ValueError):
                translate(DECODER.replace(before, after, 1))

    def test_packing_requires_constant_in_range_shifts(self):
        for bad in ('64', '%p1', '18446744073709551616'):
            ir = ENCODER.replace('shl i64 %p2, 16', 'shl i64 %p2, ' + bad)
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, 'shift'):
                translate_tree(ir, 'ipc_encode', INPUTS, 64)

    def test_pointer_is_only_a_load_source(self):
        for old, new in [
            ('ptr %p0 acquire', 'ptr %p1 acquire'),
            ('ptr %p0 acquire', 'ptr %p0 monotonic'),
            ('sub i32 %p1, %v6', 'sub i32 %p1, %p0'),
            ('%v6 = load atomic i32, ptr %p0 acquire, align 4', '%v6 = add i32 0, 0'),
            ('%v7 = sub', '%v88 = load atomic i32, ptr %p0 acquire, align 4\n  %v7 = sub'),
        ]:
            with self.subTest(new=new), self.assertRaises(ValueError):
                space(SPACE.replace(old, new))

    def test_difference_and_borrow_are_separate_sorts(self):
        formula = space(SPACE)
        self.assertIn('(bvult entries v7)', formula)
        self.assertIn('(bvsub entries v7)', formula)
        for old, new in [
            ('%v8, 1', '%v8, 0'), ('%v8, 0', '%v8, 1'), ('%v8, 1', '%v7, 1'),
            ('usub.with.overflow', 'ssub.with.overflow'),
            ('ret i32 0', 'ret i32 4294967296'),
        ]:
            with self.subTest(new=new), self.assertRaises(ValueError):
                space(SPACE.replace(old, new, 1))

    def test_no_access_to_sibling_definitions(self):
        with self.assertRaisesRegex(ValueError, 'invalid i64'):
            translate(DECODER.replace('ret i64 0', 'ret i64 %v13'))
        with self.assertRaisesRegex(ValueError, 'unreachable'):
            translate(DECODER.replace('\n}', '\nb99:\n ret i64 0\n}'))

    def test_no_silent_assumption_about_other_widths(self):
        with self.assertRaisesRegex(ValueError, 'width'):
            translate_tree(SPACE, 'sq_space', ('head', 'tail', 'entries'), 64, snapshot=True)
        with self.assertRaisesRegex(ValueError, 'envelope'):
            translate_tree(ENCODER, 'ipc_encode', INPUTS[:-1], 64)
