"""Guard fusion must match the verified predicate and the exact failure path."""

from dataclasses import replace
from unittest import TestCase
from unittest.mock import patch

from check import compile_source
from flow import Ref
from flowcheck import InvalidGraph, verify_guard_fusion, verify_graph
from loopir import POLICIES
from model import run
from syntax import AidError
from test_fusion import F

PAIR = F[: F.index('guard n >=')] + 'guard n in 1..=256 else {return 19;}\n    ' + F[F.index('guard (') :]


def controls():
    return (
        PAIR.replace('256', '255'),
        PAIR.replace('1..=', '2..='),
        PAIR.replace('1..=', '1..'),
        PAIR.replace('return 19;', 'return 0;', 1),
        PAIR.replace('return 19;', 'return other;'),
        PAIR.replace('n &', 'other &'),
        PAIR.replace('n - 1))', 'n -% 1))'),
        PAIR.replace('== 0', '!= 0'),
        PAIR.replace('u32', 'i32'),
        PAIR.replace('guard n', 'let value=1; guard n'),
        PAIR.replace('guard n in', 'guard (n & other) in').replace('n - 1', 'n -% 1'),
        PAIR.replace('guard n in', 'guard n !in').replace('n - 1', 'n -% 1'),
        PAIR.replace('other:u32', 's:signal<u32>')
        .replace('uses[]', 'uses[acquire(s)]')
        .replace('return 19;', 'let x=acquire(s);return 19;', 1),
        PAIR.replace('other:u32', 'q:slot<u32,1>')
        .replace('uses[]', 'uses[publish(q) on 0]')
        .replace('return 19;', 'cancel q->19;')
        .replace('return n - 1;', 'cancel q->1;'),
        PAIR.replace('other:u32', 'q:receipt<u32,1>')
        .replace('uses[]', 'uses[consume(q) on 0]')
        .replace('return 19;', 'retain q->19;')
        .replace('return n - 1;', 'retain q->1;'),
    )


class IntervalFusion(TestCase):
    def test_exact_power_and_alias(self):
        for text in [
            PAIR,
            PAIR.replace('1..=256', '1..257'),
            'module m{pub const K:u32=256;}\n' + PAIR.replace('256', 'm::K'),
        ]:
            before = compile_source(text, fuse_guards=False)
            m = compile_source(text)
            self.assertEqual(len(before.graphs['f'].blocks), 5)
            self.assertEqual(len(m.graphs['f'].blocks), 3)
            self.assertEqual(before.graphs['f'].blocks[3:], m.graphs['f'].blocks[1:])
            self.assertEqual(before.ir.count('br i1'), 2)
            self.assertEqual(m.ir.count('br i1'), 1)
            for x in (0, 1, 2, 3, 7, 8, 255, 256, 257, 512, 2**32 - 1):
                expected = x - 1 if x.bit_count() == 1 and x <= 256 else 19
                self.assertEqual(run(m, 'f', [x, 0])['result'], expected)

    def test_unmatched_and_effectful(self):
        for text in controls():
            with self.subTest(text=text):
                self.assertEqual(compile_source(text).ir, compile_source(text, fuse_guards=False).ir)
        with patch('check.optimize_prefix', side_effect=AssertionError):
            for src in (PAIR.replace('1..=', '0..='), PAIR.replace('return n - 1;', 'return n - 2;')):
                with self.assertRaisesRegex(AidError, 'E16'):
                    compile_source(src)

    def test_exact_operands_and_edge_structure(self):
        # Test equivalence even with a continuation that needs no narrowing.
        source = PAIR.replace('return n - 1;', 'return n;')
        raw = compile_source(source, fuse_guards=False).graphs['f']
        m = compile_source(source)
        proc, after = m.procs['f'], m.graphs['f']
        entry = after.blocks[0]
        (test,) = entry.instructions
        for args in ((Ref('p1', 32), test.args[1]), (test.args[0], Ref(128, 32))):
            edited = replace(entry, instructions=(replace(test, args=args),))
            graph = replace(after, blocks=(edited, *after.blocks[1:]))
            verify_graph(proc, graph, m.target)
            with self.assertRaisesRegex(InvalidGraph, 'operands'):
                verify_guard_fusion(proc, raw, graph, m.target)
            with patch('check.optimize_prefix', return_value=graph), self.assertRaises(InvalidGraph):
                compile_source(source)
            if args[0].key == 'p1':
                original = compile_source(PAIR)
                unsafe = replace(graph, blocks=(edited, *original.graphs['f'].blocks[1:]))
                with self.assertRaisesRegex(InvalidGraph, 'outside 32 bits'):
                    verify_graph(original.procs['f'], unsafe, original.target)
        bad_first = compile_source(source.replace('1..=', '2..='), fuse_guards=False).graphs['f']
        with self.assertRaisesRegex(InvalidGraph, 'operands'):
            verify_guard_fusion(proc, bad_first, after, m.target)
        other = source.replace('return 19;', 'return 1;', 1)
        other_exit = compile_source(other, fuse_guards=False).graphs['f']
        with self.assertRaisesRegex(InvalidGraph, 'refusals'):
            verify_guard_fusion(proc, other_exit, after, m.target)
        for i in (1, 2):
            blocks = list(after.blocks)
            blocks[i] = replace(blocks[i], end=replace(blocks[i].end, result=Ref(7, 32)))
            with self.assertRaisesRegex(InvalidGraph, 'continuation'):
                verify_guard_fusion(proc, raw, replace(after, blocks=tuple(blocks)), m.target)

    def test_contract_guards_and_retained_loops(self):
        src = (
            PAIR.replace('256', '16')
            .replace('uses[]', 'uses[] ensures[result<=19]')
            .replace('return n - 1;', 'let mut k:u32=0; for i in 0..n limit 16 {k+=1;} return k;')
        )
        m = compile_source(src)
        for mode in POLICIES:
            other = compile_source(src, loops=mode)
            self.assertEqual(other.ir, m.llvm_ir(loops=mode))
            self.assertIn('and i32 %v1, 4294967280', other.ir)
        for flag in (False, True):
            with self.assertRaisesRegex(AidError, 'E72'):
                compile_source(src.replace('result<=19', 'result<19'), fuse_guards=flag)
