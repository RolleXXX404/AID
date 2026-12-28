"""Admission, effect boundaries and independent CFG checks for capacity guards."""
from dataclasses import replace
from pathlib import Path
import unittest
from unittest.mock import patch

from check import compile_source
from flow import Graph, Ref, render
from flowcheck import InvalidGraph, verify_graph, verify_guard_fusion
from model import run
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
F = '''proc f(n:u32, other:u32)->u32 uses[] {
    guard n >= 1 else {return 19;}
    guard n <= 256 else {return 19;}
    guard (n & (n - 1)) == 0 else {return 19;}
    return n - 1;
}'''


class GuardTests(unittest.TestCase):
    def test_graph_contraction_and_reference(self):
        for target in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
            for width in (32, 64):
                src = F.replace('u32', f'u{width}')
                a = compile_source(src, target, fuse_guards=False)
                b = compile_source(src, target)
                self.assertEqual(len(a.graphs['f'].blocks), 7)
                self.assertEqual(len(b.graphs['f'].blocks), 3)
                self.assertEqual(a.graphs['f'].blocks[5:], b.graphs['f'].blocks[1:])
                self.assertIn('bounded_pow2', render(b.procs['f'], b.graphs['f']))
                self.assertEqual(a.ir.count('br i1'), 3)
                self.assertEqual(b.ir.count('br i1'), 1)
                self.assertEqual(' align 16 {' in b.ir, target == 'aarch64' and width == 32)
                self.assertNotIn(' align 16 {', a.ir)
                self.assertNotIn('nuw', b.ir)
                self.assertNotIn('nsw', b.ir)
                self.assertIn(f'and i{width} %v1, {(1 << width) - 256}', b.ir)

    def test_all_supported_limits(self):
        for width in (32, 64):
            for bit in range(width):
                k = 1 << bit
                src = F.replace('256', str(k)).replace('u32', f'u{width}')
                m = compile_source(src)
                self.assertEqual(m.ir.count('br i1'), 1)
                for n in {0, 1, k-1, k, k+1, 1 << (width-1), (1 << width)-1}:
                    expected = n-1 if n.bit_count() == 1 and n <= k else 19
                    self.assertEqual(run(m, 'f', [n, 2])['result'], expected)

    def test_unmatched_and_effectful_guards_are_preserved(self):
        for src in (
            F.replace('256', '255'), F.replace('256', '0'),
            F.replace('return 19;', 'return 1;', 1),
            F.replace('return 19;', 'return other;'),
            F.replace('n &', 'other &'), F.replace('n - 1))', 'other -% 1))'),
            F.replace('n <=', 'other <='), F.replace('>= 1', '> 0'),
            F.replace('== 0', '!= 0'), F.replace('n - 1))', 'n -% 1))'),
            F.replace('guard n >=', 'let a=1; guard n >='),
            F.replace('other:u32', 's:signal<u32>').replace('uses[]', 'uses[acquire(s)]')
             .replace('return 19;', 'let x=acquire(s);return 19;', 1),
        ):
            with self.subTest(src=src):
                self.assertEqual(compile_source(src).ir, compile_source(src, fuse_guards=False).ir)

    def test_linear_exits_cannot_be_folded(self):
        for kind, effect, op in (('slot', 'publish', 'cancel'), ('receipt', 'consume', 'retain')):
            src = (F.replace('other:u32', f'q:{kind}<u32,1>').replace('uses[]', f'uses[{effect}(q) on 0]')
                   .replace('return 19;', f'{op} q->19;').replace('return n - 1;', f'{op} q->1;'))
            self.assertEqual(compile_source(src).ir, compile_source(src, fuse_guards=False).ir)

    def test_cannot_optimize_an_invalid_source(self):
        with patch('check.optimize_prefix', side_effect=AssertionError):
            for enabled in (False, True):
                with self.assertRaises(AidError) as problem:
                    compile_source(F.replace('n - 1;', 'n - 2;'), fuse_guards=enabled)
                self.assertEqual(problem.exception.code, 'E16')

    def test_trailing_acquire_is_still_conditional(self):
        src = (ROOT / 'examples/queue.aid').read_text(encoding='utf-8')
        for enabled in (False, True):
            m = compile_source(src, fuse_guards=enabled)
            for name in ('sq_space', 'cq_space'):
                for n in (0, 1, 2, 3, 5, 8, 255, 256, 257, 512, 0xffff_ffff):
                    out = run(m, name, [0xffff_ffff, 0, n])
                    events = [['acquire', 'head']] if n in (1, 2, 8, 256) else []
                    self.assertEqual(out['events'], events)


class GuardValidationTests(unittest.TestCase):
    def setUp(self):
        self.before = compile_source(F, fuse_guards=False).graphs['f']
        m = compile_source(F)
        self.proc, self.after = m.procs['f'], m.graphs['f']
        self.entry, self.bad, self.good = self.after.blocks
        self.test, = self.entry.instructions

    def change(self, args):
        entry = replace(self.entry, instructions=(replace(self.test, args=args),))
        return Graph((entry, self.bad, self.good))

    def test_invalid_fused_type_or_bound(self):
        for bound in (Ref(0, 32), Ref(3, 32), Ref(1 << 32, 32), Ref(2, 64), Ref('p1', 32)):
            with self.subTest(bound=bound), self.assertRaises(InvalidGraph):
                verify_graph(self.proc, self.change((self.test.args[0], bound)), 'aarch64')

    def test_typed_but_changed_limit_is_rejected(self):
        candidate = self.change((Ref('p0', 32), Ref(128, 32)))
        verify_graph(self.proc, candidate, 'aarch64')
        with self.assertRaisesRegex(InvalidGraph, 'operands'):
            verify_guard_fusion(self.proc, self.before, candidate, 'aarch64')
        with patch('check.optimize_prefix', return_value=candidate), self.assertRaises(InvalidGraph):
            compile_source(F)

    def test_typed_but_changed_failure_or_continuation_is_rejected(self):
        for pos in (1, 2):
            blocks = list(self.after.blocks)
            blocks[pos] = replace(blocks[pos], end=replace(blocks[pos].end, result=Ref(42, 32)))
            candidate = Graph(tuple(blocks))
            verify_graph(self.proc, candidate, 'aarch64')
            with self.assertRaisesRegex(InvalidGraph, 'continuation'):
                verify_guard_fusion(self.proc, self.before, candidate, 'aarch64')
