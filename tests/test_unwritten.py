"""A source-level write cannot disappear from a contract when the value is restored."""

from dataclasses import replace
from pathlib import Path
import unittest

from check import compile_source, compile_with_proofs
from flow import Graph, Ref, Store
from flowcheck import verify_graph
from model import run
from mutation_model import arguments, confirm_violation
from postcheck import group_claims
from syntax import AidError

EXAMPLE = Path(__file__).resolve().parents[1] / 'examples/systems/unwritten.aid'
HEAD = 'proc f(x:u32,a:edit view<u32,2>)->u32 uses[write(a)] '
UNCHANGED = 'ensures[unwritten(a)]'
READ = HEAD.replace('write(a)', 'read(a),write(a)')


def cases():
    yield HEAD + UNCHANGED + '{return x;}', 'OK'
    yield HEAD.replace('write(a)', '') + UNCHANGED + '{return x;}', 'OK'
    yield HEAD + UNCHANGED + '{if x!=x{a[0]=x;}return x;}', 'OK'
    yield HEAD + UNCHANGED + '{if x==0{a[1]=x;}return x;}', 'E72'
    yield HEAD + 'ensures[!unwritten(a)]{if x==1{a[1]=x;}return x;}', 'E72'
    yield HEAD + 'ensures[!unwritten(a)]{if x==1{a[1]=x;}else{a[0]=x;}return x;}', 'OK'
    yield READ + UNCHANGED + '{a[1]=a[1];return x;}', 'E72'
    yield READ + 'ensures[unwritten(a) && unwritten(a)]{let v=a[0];return v;}', 'OK'
    yield HEAD + 'ensures[unwritten(a) && a[0]==0]{return x;}', 'E21'
    yield HEAD + 'ensures[unwritten(x)]{return x;}', 'E70'
    yield HEAD + 'ensures[unwritten(missing)]{return x;}', 'E70'
    yield HEAD + 'ensures[unwritten(a[0])]{return x;}', 'E02'
    yield HEAD + 'ensures[unwritten(a)]{a[1]=x;return x;}', 'E72'
    yield HEAD + 'ensures[x>0 => unwritten(a)]{if x==0{a[1]=x;}return x;}', 'OK'
    for mode in ('loan ', ''):
        yield HEAD.replace('edit ', mode).replace('write(a)', 'read(a)') + UNCHANGED + '{return x;}', 'E70'
    yield 'fn g(a:loan view<u32,2>)->u32 requires[unwritten(a)]=0;', 'E75'
    yield 'proc f(a:signal<u32>)->u32 uses[acquire(a)]ensures[unwritten(a)]{return acquire(a);}', 'E70'
    yield 'proc f(a:slot<u32,1>)->u32 uses[publish(a) on 0]ensures[unwritten(a)]{cancel a->1;}', 'E70'
    yield 'fn unwritten(x:u32)->u32=x;proc f(n:u32)->u32 uses[]{return unwritten(n);}', 'OK'
    yield READ + 'ensures[all unwritten in 0..2 { a[unwritten]==old(a[unwritten]) }]{return x;}', 'OK'
    yield (
        'proc f(a:edit view<u32,4>)->u32 uses[write(a)]ensures[unwritten(a)]{for i in 0..4 {a[i]=i;}return 0;}',
        'E72',
    )
    yield (
        'proc f(a:edit view<u32,4>)->u32 uses[write(a)]ensures[unwritten(a)]{for i in 0..0 {a[i]=i;}return 0;}',
        'OK',
    )
    probe = 'proc f(a:edit view<u32,1>, b:edit view<u32,1>)->u32 uses[write(b)]'
    yield probe + 'ensures[unwritten(a)&&!unwritten(b)]{b[0]=0;return 0;}', 'OK'
    yield probe + 'ensures[unwritten(a)&&unwritten(b)]{b[0]=0;return 0;}', 'E72'
    owned = 'record Box{v:u32;}proc f(a:own Box)->u32 uses[write(a)]'
    body = '{let b=move a;edit b as c{c.v=19;}drop b;return 1;}'
    yield owned + 'ensures[unwritten(a)]' + body, 'E72'
    yield owned + 'ensures[!unwritten(a)]' + body, 'OK'
    yield owned + 'ensures[unwritten(a)]{let b=move a;drop b;return 1;}', 'OK'
    example = EXAMPLE.read_text('ascii')
    yield example.replace('return 1;', '{row[1]=11;return 1;}', 1), 'E72'
    yield example.replace('row[0] = word;', ''), 'E72'


class NoStoreTests(unittest.TestCase):
    def test_graph_store_is_counted_even_if_source_did_not_contain_it(self):
        m = compile_source(HEAD + UNCHANGED + '{return x;}')
        (block,) = m.graphs['f'].blocks
        store = Store(block.end.token, 'a', 1, Ref('p0', 32), 'a')
        modified = Graph((replace(block, instructions=(store,)),))
        with self.assertRaises(AidError) as caught:
            verify_graph(m.procs['f'], modified, m.target)
        self.assertEqual(caught.exception.code, 'E72')

    def test_decisions(self):
        for text, want in cases():
            with self.subTest(source=text):
                try:
                    compile_source(text)
                except AidError as ex:
                    self.assertEqual(ex.code, want, str(ex))
                else:
                    self.assertEqual(want, 'OK')

    def test_restore_and_replay(self):
        body = '{let v=a[0];a[0]=x;a[0]=v;return 0;}'
        old = 'ensures[a[0]==old(a[0])]'
        bare = compile_source(READ + body)
        self.assertEqual(compile_source(READ + old + body).ir, bare.ir)
        for group in (1, 8):
            text = READ + 'ensures[a[0]==old(a[0]),unwritten(a)]' + body
            with self.subTest(group=group), group_claims(group), self.assertRaises(AidError) as caught:
                compile_source(text)
            err = caught.exception
            self.assertEqual(err.code, 'E72')
            args = arguments(bare.procs['f'], err.counterexample['inputs'], {})
            res = run(bare, 'f', args)
            self.assertEqual(
                [e for e in res['events'] if e[0] == 'store'], [['store', 'a', 0], ['store', 'a', 0]]
            )
            self.assertEqual(res['objects']['a'], args[1])
            self.assertEqual(confirm_violation(text, bare, 'f', err, args)['logic'], 'QF_BV')

    def test_retry_exhausted_and_early_return(self):
        text = EXAMPLE.read_text('ascii')
        raw = text[: text.index('ensures')] + '{' + text.split('] {', 1)[1]
        for mode in ('auto', 'expand', 'keep'):
            with self.subTest(mode=mode):
                m, proofs = compile_with_proofs(text, loops=mode)
                self.assertEqual(m.ir, compile_source(raw, loops=mode).ir)
                self.assertEqual(len(proofs), 1)
                for history, status in (([0, 0, 0, 0], 1), ([0, 5], 0), ([2], 0), ([0, 0, 0, 9], 0)):
                    response = run(m, 'accept', [{'reads': history}, [5, 7]])
                    writes = [e for e in response['events'] if e[0] == 'store']
                    self.assertEqual(response['result'], status)
                    self.assertEqual(len(writes), 1 - status)
                    self.assertEqual(response['objects']['row'], [history[-1] or 5, 7])
