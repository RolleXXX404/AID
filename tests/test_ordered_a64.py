"""Negative controls for the checker of concrete AArch64 traces."""

from pathlib import Path
import unittest

from aidllvm import emit
from check import compile_source
from verification.ordered_a64 import paths, solve
from verification.proof import z3_api
from verification.publication import instructions

ROOT = Path(__file__).resolve().parents[1]


class MachineTraceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = (ROOT / 'examples/contracts/fanout.aid').read_text(encoding='ascii')
        obj = emit(compile_source(source).ir, 'aarch64', 'obj', 2)
        cls.code = instructions(obj, 'fanout')
        cls.solver = z3_api()

    def edit(self, before, after):
        code = self.code.copy()
        code[code.index(before)] = after
        return code

    def test_require_exact_instruction_semantics_and_abi_inputs(self):
        for before, after in [
            ('ret', 'nop'),
            ('ldr x8, [sp, #8]', 'ldr x8, [sp, #16]'),
            ('ldr w8, [sp]', 'ldr x8, [sp]'),
            ('str x8, [x3]', 'str x8, [x0]'),
            ('stlr w8, [x7]', 'str w8, [x7]'),
            ('stlr w8, [x7]', 'stlr x8, [x7]'),
            ('stlr w8, [x7]', 'stlr w8, [x6]'),
            ('mov w0, #20', 'b.ne #0'),
        ]:
            with self.subTest(after=after), self.assertRaises(ValueError):
                paths('fanout', self.edit(before, after))

    def test_check_values_status_actions_and_early_writes(self):
        self.assertEqual(solve(self.solver, 'fanout', self.code), ('unsat', 3))
        for before, after in [
            ('stlr w8, [x7]', 'mov w8, #0'),
            ('mov w0, #21', 'mov w0, #20'),
            ('stp w11, w9, [x3, #8]', 'stp w9, w11, [x3, #8]'),
            ('str x8, [x6]', 'str x8, [x3]'),
        ]:
            with self.subTest(after=after):
                result, _ = solve(self.solver, 'fanout', self.edit(before, after))
                self.assertEqual(result, 'sat')
        # Add an early release without erasing the required status definition.
        bad = self.code.copy()
        bad.insert(bad.index('mov w0, #22') + 1, 'stlr w5, [x4]')
        self.assertEqual(solve(self.solver, 'fanout', bad)[0], 'sat')
