"""Independent CFG controls for the optional external C binding. No Clang required."""

from dataclasses import replace
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

from check import compile_source
from mutation_model import Inconclusive
from verification.handoff import Branch, Rejected
from verification.handoff.adapter import bind_adapter, exit_codes, prepare
from verification.handoff.adapter_ir import compare
from verification.handoff.plan import analyze, read_plan

LAB = Path(__file__).resolve().parents[1] / 'verification/lab'
SOURCE = (LAB / 'Handoff.aid').read_text('ascii')
TEXT = (LAB / 'Handoff.json').read_text('ascii')
C = (LAB / 'Handoff.c').read_bytes()
EXITS = {'done': 0, 'reject': 1}

# Different names and layout from the compiler. This tests the shape checker
# on its own. Only Clang can provide a module to the production entry.
IR = """target triple = "aarch64-unknown-none-elf"
define dso_local i32 @handoff(ptr noundef %source, ptr noundef %pool) #0 {
entry:
  %v = load i32, ptr %source, align 4
  %a = getelementptr inbounds i32, ptr %pool, i64 1
  %r = call i32 @fill(ptr noundef %a, i32 noundef %v) #2
  %good = icmp eq i32 %r, 0
  br i1 %good, label %run, label %out
run:
  %b = getelementptr inbounds i32, ptr %pool, i64 2
  %t = call i32 @take(ptr noundef %b) #2
  %bad = icmp ne i32 %t, 0
  br i1 %bad, label %out, label %success
success:
  br label %out
out:
  %s = phi i32 [ 0, %success ], [ 1, %entry ], [ 1, %run ]
  ret i32 %s
}
declare dso_local i32 @fill(ptr noundef, i32 noundef) #1
declare dso_local i32 @take(ptr noundef) #1
"""


class AdapterTests(TestCase):
    @classmethod
    def setUpClass(cls):
        module = compile_source(SOURCE)
        cls.plan, cls.contract, _, _ = read_plan(SOURCE, module, TEXT)
        cls.units = {name: (SOURCE, module) for name in module.exports}

    def check_ir(self, ir):
        return compare(ir, self.plan, 'aarch64', {'fill': 32, 'take': 32}, EXITS)

    def rejected(self, changes):
        for old, new in changes:
            self.assertEqual(IR.count(old), 1)
            with self.subTest(change=new), self.assertRaises((Rejected, Inconclusive)):
                self.check_ir(IR.replace(old, new))

    def test_both_polarities_and_return_phi_by_predecessor(self):
        proof = self.check_ir(IR)
        self.assertEqual(proof, self.check_ir(IR.replace('%source', '%one').replace('%pool', '%two')))
        self.assertEqual((proof['blocks'], proof['status_edges']), (4, 4))
        self.assertEqual(proof['calls']['prepare']['ok'], 'run')
        self.assertEqual(proof['calls']['read']['fail'], 'out')
        self.assertEqual(
            proof, self.check_ir(IR.replace('[ 1, %entry ], [ 1, %run ]', '[ 1, %run ], [ 1, %entry ]'))
        )

    def test_full_cfg_including_unexercised_failure(self):
        self.rejected(
            [
                ('icmp eq', 'icmp ne'),
                ('icmp ne', 'icmp eq'),
                ('%bad, label %out', '%good, label %out'),
                ('%t, 0', '%r, 0'),
                ('%r, 0', '%r, 1'),
                ('label %run, label %out', 'label %out, label %run'),
                ('[ 1, %run ]', '[ 0, %run ]'),
                ('br label %out', 'br label %success'),
                ('br label %out', 'br label %entry'),
                ('out:', 'detached:\n  ret i32 1\nout:'),
                ('ret i32 %s', 'ret i32 0'),
            ]
        )

    def test_byte_offsets_reads_and_unplanned_calls(self):
        self.rejected(
            [
                ('ptr %pool, i64 2', 'ptr %pool, i64 1'),
                ('ptr %pool, i64 1', 'ptr %pool, i64 -1'),
                ('ptr %pool, i64 2', 'ptr %source, i64 2'),
                ('inbounds i32, ptr %pool, i64 2', 'inbounds i64, ptr %pool, i64 2'),
                ('load i32, ptr %source', 'load i32, ptr %pool'),
                ('load i32', 'load atomic i32'),
                ('align 4', 'align 8'),
                ('%v = load', '%extra = load i32, ptr %source, align 4\n  %v = load'),
                ('%b = getelementptr', 'store i32 255, ptr %pool, align 4\n  %b = getelementptr'),
                ('%t = call', '%old = call i32 @take(ptr noundef %b) #2\n  %t = call'),
                ('i32 noundef %v', 'i32 noundef 255'),
                ('ptr noundef %b)', 'ptr noundef %a)'),
            ]
        )

    def test_abi_and_target(self):
        self.rejected(
            [
                ('aarch64-', 'x86_64-'),
                ('ptr noundef %source, ptr noundef %pool', 'ptr noundef %pool, ptr noundef %source'),
                ('i32 @handoff', 'i64 @handoff'),
                ('declare dso_local i32 @fill', 'declare dso_local signext i32 @fill'),
                ('call i32 @fill', 'call signext i32 @fill'),
                ('entry:', 'entry:\n  call void @other()'),
            ]
        )

    def test_scope_and_budget_do_not_fall_back_to_the_plan(self):
        a, b, *ends = self.plan.steps
        changed = replace(
            self.plan, steps=(replace(a, ok='other'), Branch('other', 'read', 'read'), b, *ends)
        )
        with self.assertRaises(Inconclusive):
            bind_adapter(changed, self.contract, self.units, EXITS, C)
        with self.assertRaises(Inconclusive):
            prepare(self.plan, self.units, EXITS, b' ' * 65537)
        with patch('verification.handoff.adapter.shutil.which', return_value=None):
            with self.assertRaisesRegex(Inconclusive, 'clang'):
                analyze(SOURCE, TEXT, adapter=C, exits=EXITS)
            report = analyze(SOURCE, TEXT)
            self.assertEqual(report['version'], 1)
            self.assertNotIn('adapter', report)

    def test_codes_and_source_profile(self):
        self.assertEqual(exit_codes(['done=0', 'reject=1']), EXITS)
        for item in ('done=1', 'x=-1', 'x=4294967296', 'x=01', 'x', '=2'):
            with self.assertRaises(Rejected):
                exit_codes(['done=0', item])
        for codes in (
            {},
            {'done': 0},
            {**EXITS, 'error': 2},
            {**EXITS, 'reject': 0},
            {**EXITS, 'done': False},
        ):
            with self.assertRaises(Rejected):
                prepare(self.plan, self.units, codes, C)
        for code in (
            b'#define X 0\n' + C,
            C + b'#include "header.h"\n',
            C.replace(b'*pool', b'*other'),
            C.replace(b'*source', b'*pool'),
            C.replace(b'return 0;', b'pool[0] = 0; return 0;'),
        ):
            with self.assertRaises(Rejected):
                prepare(self.plan, self.units, EXITS, code)
