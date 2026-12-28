"""Inject graph errors after successful source checking and before code generation."""
from dataclasses import replace
from unittest.mock import patch
import unittest

from check import compile_source
from flow import Graph, Ref
from flowcheck import InvalidGraph, verify_graph

SLOT = '''proc f(q:slot<u32,2>, x:u32)->u32 uses[publish(q) on 0] {
    stage q[1]=x;
    guard x < 8 else {cancel q->1;}
    stage q[0]=x+1;
    publish q->0;
}'''


def verify(module, *blocks):
    verify_graph(module.procs['f'], Graph(blocks), module.target)


class FlowTests(unittest.TestCase):
    def setUp(self):
        self.module = compile_source(SLOT)
        self.entry, self.bad, self.ok = self.module.graphs['f'].blocks

    def test_check_does_not_render_ir(self):
        with patch('check.emit_ir', side_effect=AssertionError):
            module = compile_source(SLOT)
        self.assertIn('store atomic i32', module.ir)

    def test_reverify_before_lowering(self):
        self.module.graphs['f'] = Graph((self.entry, self.bad))
        with self.assertRaisesRegex(InvalidGraph, 'missing successor'):
            _ = self.module.ir

    def test_lost_field(self):
        partial = replace(self.ok, instructions=self.ok.instructions[:-1])
        with self.assertRaisesRegex(InvalidGraph, 'incomplete publication'):
            verify(self.module, self.entry, self.bad, partial)

    def test_repeated_field(self):
        duplicate = replace(self.ok, instructions=self.ok.instructions + self.ok.instructions[-1:])
        with self.assertRaisesRegex(InvalidGraph, 'duplicate staged'):
            verify(self.module, self.entry, self.bad, duplicate)

    def test_cancel_code(self):
        end = replace(self.bad.end, result=Ref(0, 32))
        with self.assertRaisesRegex(InvalidGraph, 'ambiguous cancellation'):
            verify(self.module, self.entry, replace(self.bad, end=end), self.ok)

    def test_publish_code(self):
        end = replace(self.ok.end, result=Ref(1, 32))
        with self.assertRaisesRegex(InvalidGraph, 'incorrect publication code'):
            verify(self.module, self.entry, self.bad, replace(self.ok, end=end))

    def test_live_slot_return(self):
        end = replace(self.bad.end, op='return', slot=None)
        with self.assertRaisesRegex(InvalidGraph, 'missing slot'):
            verify(self.module, self.entry, replace(self.bad, end=end), self.ok)

    def test_cycle_or_join(self):
        for label in ('entry', 'b1'):
            branch = replace(self.entry.end, no=label)
            with self.assertRaisesRegex(InvalidGraph, 'join or cycle'):
                verify(self.module, replace(self.entry, end=branch), self.bad, self.ok)

    def test_orphan_or_duplicate_block(self):
        with self.assertRaisesRegex(InvalidGraph, 'duplicate, unreachable'):
            verify(self.module, self.entry, self.bad, self.ok, self.ok)
        with self.assertRaisesRegex(InvalidGraph, 'out-of-order'):
            verify(self.module, self.ok, self.entry, self.bad)

    def test_checked_value_not_on_failure_edge(self):
        mod = compile_source('''proc f(x:u32)->u32 uses[] {
            let y=add_checked(x,1) else {return 1;} return y;
        }''')
        head, bad, ok = mod.graphs['f'].blocks
        invalid = replace(bad, end=replace(bad.end, result=head.end.result))
        with self.assertRaisesRegex(InvalidGraph, 'undefined'):
            verify(mod, head, invalid, ok)

    def test_unproven_arithmetic_after_swapped_edges(self):
        branch = replace(self.entry.end, yes='b2', no='b1')
        with self.assertRaisesRegex(InvalidGraph, 'outside 32 bits'):
            verify(self.module, replace(self.entry, end=branch), self.bad, self.ok)

    def test_index_guard_recomputed(self):
        mod = compile_source('''proc f(a:view<u32,8>, i:u32)->u32 uses[read(a)] {
            guard 8 > i else {return 0;} return a[i];
        }''')
        head, bad, ok = mod.graphs['f'].blocks
        comparison = replace(head.instructions[0], op='>=')
        with self.assertRaisesRegex(InvalidGraph, 'unproven index'):
            verify(mod, replace(head, instructions=(comparison,)), bad, ok)

    def test_shift_range_recomputed(self):
        mod = compile_source('proc f(n:u64)->u64 uses[]{return 1 << bits(n,0,6);}')
        block, = mod.graphs['f'].blocks
        bits, shift = block.instructions
        with self.assertRaisesRegex(InvalidGraph, 'unproven shift'):
            verify(mod, replace(block, instructions=(replace(bits, spans=((0, 7),)), shift)))

    def test_pack_width_and_overlap(self):
        mod = compile_source('''wire W:u32 {a:0..8; b:8..32;}
            proc f()->u32 uses[]{return W.pack(a=255,b=0);}''')
        block, = mod.graphs['f'].blocks
        pack, = block.instructions
        for spans in (((0, 7), (8, 24)), ((0, 8), (7, 24))):
            with self.assertRaisesRegex(InvalidGraph, 'overlap or field overflow'):
                verify(mod, replace(block, instructions=(replace(pack, spans=spans),)))

    def test_missing_effect_and_wasm(self):
        mod = compile_source('proc f(s:signal<u32>)->u32 uses[acquire(s)]{return acquire(s);}')
        graph, proc = mod.graphs['f'], mod.procs['f']
        with self.assertRaisesRegex(InvalidGraph, 'declared effect'):
            verify_graph(replace(proc, effects=[]), graph, 'aarch64')
        with self.assertRaisesRegex(InvalidGraph, 'wasm32'):
            verify_graph(proc, graph, 'wasm32')

    def test_no_definition_twice(self):
        inst = self.ok.instructions[0]
        changed = replace(self.ok, instructions=(inst,) + self.ok.instructions)
        with self.assertRaisesRegex(InvalidGraph, 'duplicate or invalid scalar'):
            verify(self.module, self.entry, self.bad, changed)
