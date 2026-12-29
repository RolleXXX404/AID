"""Source, model, graph and pre-LLVM invariants for non-terminal branches."""
from dataclasses import replace
from pathlib import Path
import unittest
from unittest.mock import patch

from check import compile_source
from flow import Graph, Jump, Phi, Ref, render
from flowcheck import InvalidGraph, verify_graph
from model import run
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
HEADER = 'proc f(q:slot<u32,2>, x:u32)->u32 uses[publish(q) on 0]{'
DIAMOND = HEADER + '''
    if x == 0 {stage q[0]=1;} else {stage q[0]=2;}
    stage q[1]=x;
    publish q -> 0;
}'''
SLOT = dict(row=[90, 91], tail=0xffff_ffff, next=0)


class JoinTests(unittest.TestCase):
    def reject(self, source, code):
        with self.assertRaises(AidError) as err:
            compile_source(source)
        self.assertEqual(err.exception.code, code)
        return err.exception

    def test_diamond_and_release(self):
        module = compile_source(DIAMOND)
        self.assertEqual(module.ir.count('phi i32'), 1)
        self.assertEqual(module.ir.count('store atomic'), 1)
        self.assertEqual(module.ir.count('  store i32'), 2)
        self.assertIn('phi q[0]', render(module.procs['f'], module.graphs['f']))
        for x, word in ((0, 1), (10, 2)):
            snap = run(module, 'f', [SLOT, x])
            self.assertEqual(snap['slots']['q'], dict(row=[word, x], tail=0, next=0))
            self.assertEqual(snap['events'], [['write','q',0], ['write','q',1], ['release','q',0]])

    def test_slot_identity_and_mask_must_agree_even_before_cancel(self):
        err = self.reject(HEADER + 'if x==0 {stage q[0]=0;} else {stage q[1]=1;} cancel q->1;}', 'E37')
        self.assertIn('true branch [0]', err.message)
        self.assertIn('false branch [1]', err.message)
        self.assertEqual(len(err.notes), 2)
        self.reject(HEADER + 'if x==0 {} else {stage q[1]=1;} publish q->0;}', 'E37')

    def test_duplicate_after_join_and_incomplete_publish(self):
        self.reject(DIAMOND.replace('q[1]=x', 'q[0]=x'), 'E35')
        self.reject(DIAMOND.replace('stage q[1]=x;', ''), 'E32')
        self.reject(DIAMOND.replace('publish q -> 0;', 'return 0;'), 'E30')
        self.reject(DIAMOND.replace('publish q -> 0;', 'cancel q -> x;'), 'E33')

    def test_early_publish_and_cancel_do_not_rejoin(self):
        src = HEADER + '''
          if x==0 { stage q[0]=7; stage q[1]=8; publish q->0; }
          else { if x==1 {cancel q->2;} else {stage q[0]=x;} }
          stage q[1]=x-1; publish q->0; }'''
        m = compile_source(src)
        for x, status, words in ((0, 0, [7, 8]), (1, 2, SLOT['row']), (2, 0, [2, 1])):
            out = run(m, 'f', [SLOT, x])
            self.assertEqual(out['result'], status)
            self.assertEqual(out['slots']['q']['row'], words)
            self.assertEqual(sum(event[0] == 'release' for event in out['events']), int(status == 0))

    def test_both_terminal_reject_following_code(self):
        self.reject(HEADER + 'if x==0 {cancel q->1;}else{cancel q->2;}cancel q->3;}', 'E34')

    def test_ranges_join_by_hull_and_keep_the_only_live_edge(self):
        f = 'proc f(a:view<u32,8>, i:u32)->u32 uses[read(a)] {'
        m = compile_source(f + 'if i<8 {} else {return 80;}return a[i];}')
        self.assertEqual(run(m, 'f', [list(range(8)), 7])['result'], 7)
        self.assertEqual(run(m, 'f', [list(range(8)), 8])['result'], 80)
        m = compile_source(f + 'if i<4 {} else {guard i<8 else {return 9;}} return a[i];}')
        self.assertEqual(run(m, 'f', [list(range(8)), 6])['result'], 6)
        err = self.reject(f + 'if i<4 {} else {guard i<=8 else {return 9;}} return a[i];}', 'E24')
        self.assertTrue(any('joins 0..3 and 4..8' in note.message for note in err.notes))

    def test_branch_local_names_expire(self):
        f = 'proc f(x:u32)->u32 uses[]{ if x==0 {let a=1;} else {let a=2;} '
        self.reject(f + 'return a;}', 'E13')
        m = compile_source(f + 'let a=7;return x;}')
        self.assertEqual(run(m, 'f', [4])['result'], 4)

    def test_checked_success_has_its_own_predecessor(self):
        src = HEADER + '''
            if x==0 {stage q[0]=55;} else {
                let v=mul_checked(x,2) else {cancel q->1;} stage q[0]=v;
            }
            stage q[1]=x; publish q->0;}'''
        m = compile_source(src)
        self.assertIn('phi i32 [ 55, %b1 ], [ %v4, %b5 ]', m.ir)
        self.assertEqual(run(m,'f',[SLOT, 6])['slots']['q']['row'], [12,6])
        self.assertEqual(run(m,'f',[SLOT, 1<<31])['events'], [['cancel','q']])

    def test_no_guard_or_checked_failure_fallthrough(self):
        self.reject(HEADER + 'guard x<5 else {if x==7 {} else {}} cancel q->1;}', 'E36')
        self.reject(HEADER + 'let y=add_checked(x,1) else {stage q[0]=1;} cancel q->1;}', 'E36')

    def test_sequential_joins_do_not_duplicate_reads_or_lose_fields(self):
        src = '''proc f(q:slot<u32,2>,a:signal<u32>,b:signal<u32>,x:u32)
            ->u32 uses[publish(q) on 0, acquire(a),acquire(b)]{
            if x==0 {stage q[0]=acquire(a);} else {stage q[0]=acquire(b);}
            if x==1 {stage q[1]=10;} else {stage q[1]=20;}
            guard x < 3 else {cancel q->1;}
            publish q->0;}'''
        m = compile_source(src)
        self.assertEqual(m.ir.count('phi i32'), 2)
        for x, first, second, signal in [(0, 4, 20, 'a'), (1, 5, 10, 'b'), (2, 5, 20, 'b')]:
            out = run(m, 'f', [SLOT, 4, 5, x])
            self.assertEqual(out['slots']['q']['row'], [first, second])
            self.assertEqual(out['events'][0], ['acquire',signal])
            self.assertEqual(len(out['events']), 4)
        out = run(m, 'f', [SLOT, 4, 5, 3])
        self.assertEqual(out['events'], [['acquire','b'],['cancel','q']])
        self.assertEqual(out['slots']['q'], SLOT)

    def test_nested_diamonds_keep_lexical_state(self):
        src = HEADER + '''
            stage q[1]=x;
            if x<10 {
                if x<5 {stage q[0]=x+1;}else{stage q[0]=x-1;}
            } else {
                let y=x-10;
                if y==0 {stage q[0]=8;}else{stage q[0]=y;}
            }
            publish q->0;}'''
        m = compile_source(src)
        self.assertEqual(m.ir.count('phi i32'), 3)
        for x, word in [(1,2), (6,5), (10,8), (17,7)]:
            out = run(m, 'f', [SLOT,x])
            self.assertEqual(out['slots']['q']['row'], [word,x])

    def test_notify_example(self):
        m = compile_source((ROOT/'examples/notify.aid').read_text())
        self.assertEqual(m.ir.count('phi i64'), 2)
        self.assertEqual(m.ir.count('store atomic'), 1)
        q = dict(row=[11]*8, tail=23, next=24)
        for handle, mode, code in [(12,0,0), (12,1,0), (1<<32,0,1), (12,2,2)]:
            out = run(m,'post_notify',[q,44,handle,123,mode])
            self.assertEqual(out['result'], code)
            if code:
                self.assertEqual(out['slots']['q'], q)
                self.assertEqual(out['events'], [['cancel','q']])
            else:
                row = [28+mode,44,handle,123 if mode == 0 else 0,0,0,0,0]
                self.assertEqual(out['slots']['q'], dict(row=row,tail=24,next=24))


class GraphJoinTests(unittest.TestCase):
    def setUp(self):
        self.m = compile_source(DIAMOND)
        self.entry, self.a, self.b, self.join = self.m.graphs['f'].blocks
        self.phi, self.stage = self.join.instructions
        self.assertIsInstance(self.phi, Phi)
        self.assertIsInstance(self.a.end, Jump)

    def reject(self, graph):
        with self.assertRaises(InvalidGraph):
            verify_graph(self.m.procs['f'], graph, self.m.target)
        with patch('flowcheck.last_scalar_uses', return_value=None), self.assertRaises(InvalidGraph):
            verify_graph(self.m.procs['f'], graph, self.m.target)

    def test_malformed_phi(self):
        l, r = self.phi.incoming
        for change in (
                dict(slot='other'), dict(index=1), dict(result=Ref('t40',64)),
                dict(incoming=(l,)), dict(incoming=(l,l)), dict(incoming=(l,('b77',r[1]))),
                dict(incoming=((l[0],r[1]),(r[0],l[1]))),
                dict(incoming=(l,(r[0],Ref(0,32))))):
            with self.subTest(change=change):
                j = replace(self.join, instructions=(replace(self.phi,**change), self.stage))
                self.reject(Graph((self.entry,self.a,self.b,j)))

    def test_missing_repeated_or_misplaced_phi(self):
        for inst in [(self.stage,), (self.phi,self.phi,self.stage), (self.stage,self.phi)]:
            self.reject(Graph((self.entry,self.a,self.b,replace(self.join,instructions=inst))))

    def test_field_masks_and_jumps_recomputed(self):
        for bad in (replace(self.b,instructions=()), replace(self.b,end=Jump(self.phi.token,'entry')),
                    replace(self.b,end=Jump(self.phi.token,'b1'))):
            self.reject(Graph((self.entry,self.a,bad,self.join)))

    def test_branch_local_scalar_cannot_escape_through_rewritten_graph(self):
        src = DIAMOND.replace('stage q[0]=1;', 'let v:u32=1; stage q[0]=v;')
        self.m = compile_source(src)
        e,a,b,j = self.m.graphs['f'].blocks
        phi, last = j.instructions
        changed = replace(last, value=a.instructions[0].result)
        self.reject(Graph((e,a,b,replace(j,instructions=(phi,changed)))))

    def test_shift_range_not_taken_from_one_arm(self):
        src = 'proc f(x:u32)->u32 uses[]{if x<8 {}else{guard x<32 else{return 0;}}return 1<<x;}'
        self.m = compile_source(src)
        blocks = list(self.m.graphs['f'].blocks)
        guard = next(i for i, b in enumerate(blocks) if b.end.token.s == 'guard')
        block = blocks[guard]
        blocks[guard] = replace(block,instructions=(replace(block.instructions[0],op='<='),))
        self.reject(Graph(tuple(blocks)))
