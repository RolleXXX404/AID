"""Inject graph errors after successful source checking and before code generation."""
from dataclasses import replace
from unittest.mock import patch
import unittest

from check import compile_source
from flow import Graph, LoanRef, Ref
from flowcheck import InvalidGraph, verify_graph
from flowshape import check_domain
from lower import emit_ir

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

    def test_numeric_equality_cannot_forge_a_typed_identity(self):
        stage, comparison = self.entry.instructions
        self.assertEqual(Ref('p1', 32), Ref('p1', 32.0))
        self.assertEqual(comparison.result, replace(comparison.result, width=True))
        for bad in (
            replace(stage, value=Ref('p1', 32.0)),
            replace(stage, index=True),
            replace(stage, via=''),
            replace(stage, token=replace(stage.token, line=False)),
        ):
            with self.subTest(stage=bad), self.assertRaises(InvalidGraph):
                verify(self.module, replace(self.entry, instructions=(bad, comparison)), self.bad, self.ok)
        for bad in (
            replace(comparison, result=replace(comparison.result, width=True)),
            replace(comparison, args=(Ref('p1', 32.0), Ref(8, 32))),
            replace(comparison, args=(Ref('p1', 32), Ref(True, 32))),
            replace(comparison, args=(LoanRef(stage.token, 'q'), Ref(8, 32))),
            replace(comparison, args=list(comparison.args)),
            replace(comparison, args=(None,)),
        ):
            with self.subTest(comparison=bad), self.assertRaises(InvalidGraph):
                verify(self.module, replace(self.entry, instructions=(stage, bad)), self.bad, self.ok)

    def test_invalid_layout_cannot_reach_the_emitter(self):
        source = 'struct R{x:u32;y:u64;} proc f(r:R,s:signal<u32>,x:u32)->u32 uses[]{return x;}'
        module = compile_source(source)
        p = module.procs['f']
        record, signal, scalar = [ty for _, ty in p.params]
        r = record.record
        first, second = r.fields
        for index, bad in (
            (0, replace(record, size=2.0)),
            (0, replace(record, record=replace(r, padding=(4.0,)))),
            (0, replace(record, record=replace(r, fields=(replace(first, offset=False), second)))),
            (1, replace(signal, size=2)),
            (2, replace(scalar, size=64)),
            (2, replace(scalar, width=32.0)),
        ):
            params = list(p.params)
            params[index] = (params[index][0], bad)
            with self.subTest(ty=bad), self.assertRaises(InvalidGraph):
                emit_ir({'f': replace(p, params=params)}, module.graphs, module.target)

    def test_invalid_graph_structure_fails_with_a_verifier_error(self):
        for bad in (
            replace(self.entry, label=[]),
            replace(self.entry, instructions=iter(self.entry.instructions)),
            replace(self.entry, end=replace(self.entry.end, condition=None)),
            replace(self.entry, end=replace(self.bad.end, actions=(('cancel',),))),
        ):
            with self.subTest(block=bad), self.assertRaises(InvalidGraph):
                verify(self.module, bad, self.bad, self.ok)
        # A generator can be exhausted by the first check, changing the next pass.
        with self.assertRaises(InvalidGraph):
            verify_graph(self.module.procs['f'], Graph(iter(self.module.graphs['f'].blocks)), 'aarch64')

    def test_whole_module_checked_before_first_emission(self):
        m = compile_source('proc f()->u32 uses[]{return 0;} proc g()->u32 uses[]{return 1;}')
        f, g = m.graphs.values()
        for procs, graphs in (
            ({}, {}),
            (m.procs, {'f': f}),
            (m.procs, {'f': f, 'g': g, 'h': f}),
            (m.procs, {'f': f, 'g': Graph(())}),
            ({**m.procs, 'g': m.procs['f']}, m.graphs),
        ):
            with self.subTest(graphs=list(graphs)), patch('lower.Emitter') as emitter:
                with self.assertRaises(InvalidGraph):
                    emit_ir(procs, graphs, m.target)
                emitter.assert_not_called()
        # Source declaration order controls availability of callees.
        self.assertEqual(emit_ir(m.procs, {'g': g, 'f': f}, m.target), m.ir)

    def test_domain_validation_is_local_and_preserves_full_reference_identity(self):
        source = (
            'value class Lane(val index:u32) in 0..4;'
            'proc f(x:u32,a:Lane)->u32 uses[]{guard x is Lane else return 9;return x.index;}'
        )
        with patch('flowshape.check_domain', wraps=check_domain) as checked:
            m = compile_source(source)
            self.assertEqual(checked.call_count, 1)
            _ = m.ir
            self.assertEqual(checked.call_count, 2)
        lane = m.domains['Lane']
        facts = {Ref('p0', 32): 'raw', Ref('p0', 32, lane): 'nominal', Ref('p0', 64): 'wide'}
        self.assertEqual(len(facts), 3)
        self.assertEqual(facts[Ref('p0', 32, lane)], 'nominal')
        head, bad, ok = m.graphs['f'].blocks
        test, = head.instructions
        unbox, = ok.instructions
        other = replace(lane, high=7)
        # Both the membership check and use agree with each other, but not
        # with the declaration on parameter a.
        forged = replace(unbox, args=(Ref('p0', 32, other),))
        with self.assertRaisesRegex(InvalidGraph, 'conflicting definitions'):
            verify(m, replace(head, instructions=(replace(test, tested=other),)), bad,
                   replace(ok, instructions=(forged,)))
        with self.assertRaisesRegex(InvalidGraph, 'domain width'):
            verify(m, head, bad, replace(ok, instructions=(replace(unbox, args=(Ref('p0', 64, lane),)),)))

    def test_valid_refs_do_not_format_diagnostics_on_the_fast_path(self):
        with patch.object(Ref, '__repr__', side_effect=AssertionError('unexpected formatting')):
            self.assertIn('store atomic i32', self.module.ir)
