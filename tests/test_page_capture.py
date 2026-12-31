"""A saved scalar at the induction header must keep its exact SSA identity."""

from dataclasses import replace
from pathlib import Path
import unittest

from bufferproof import Prefix, walk_footprints
from check import compile_source, compile_with_proofs
from flow import Compute, Ref, Store, Walk
from flowcheck import InvalidGraph, verify_graph
from model import run
from postcheck import group_claims
from syntax import AidError

EXAMPLE = Path(__file__).resolve().parents[1] / 'examples/systems/page_capture.aid'
PAGE = EXAMPLE.read_text(encoding='ascii')
BASE = 'let base = page * 8;'
ACTION = 'let at = base + i; a[at] = 9;'
SAVED = """proc update(a:edit buffer<u32,32>,page:u32,choice:u32)->u32
uses [read(a),write(a)]
ensures [a[0]==old(a[0]),a[31]==old(a[31])] {
    guard page > 0 else return 1;
    guard page < 3 else return 1;
    let base = page * 8;
    for i in 0..8 invariant [i<=8] {
        let at = base + i; a[at] = 9;
    }
    return 0;
}"""
TOUCH = """internal proc touch(a:edit buffer<u32,32>)->u32 uses[write(a)]{
    a[0]=12;return 0;
}
"""


def cases():
    yield SAVED, 'OK'
    yield SAVED.replace('base + i', 'i + base'), 'OK'
    yield SAVED.replace(BASE, 'let base = (page << 3);'), 'OK'
    yield (
        SAVED.replace(
            BASE, 'let base = choice; guard base > 0 else return 1; guard base <= 23 else return 1;'
        ),
        'OK',
    )
    yield (
        SAVED.replace(
            BASE, 'let base = a[1]; guard base > 0 else return 1; guard base <= 23 else return 1;'
        ),
        'OK',
    )
    yield SAVED.replace(BASE, 'let base = mul_checked(page,8) else return 1;'), 'OK'
    yield SAVED.replace(BASE, 'let mut x = page * 8; let base = x; x = 0;'), 'OK'
    yield SAVED.replace(ACTION, 'if choice==0 {' + ACTION + '} else {' + ACTION + '}'), 'OK'
    yield SAVED.replace(ACTION, 'let at = base + i; for j in 0..2 invariant [j<=2] {a[at]=j;}'), 'OK'
    yield SAVED.replace(ACTION, 'let at = base + i; if i==3 { return 1; } a[at]=i;'), 'OK'
    yield SAVED.replace('page > 0', 'page >= 0'), 'E72'
    yield SAVED.replace('page < 3', 'page <= 3'), 'E72'
    yield SAVED.replace('page < 3', 'page <= 4'), 'E24'
    yield SAVED.replace('let base', 'let mut base').replace(ACTION, 'base=0;' + ACTION), 'E72'
    yield SAVED.replace(ACTION, 'let at=base +% i; guard at<32 else return 1; a[at]=7;'), 'E72'
    yield SAVED.replace(ACTION, ACTION + 'if i==5 { a[0]=7; }'), 'E72'
    yield SAVED.replace(ACTION, ACTION + 'let s=slice_mut(a,31,1);s[0]=0;drop s;'), 'E72'
    yield TOUCH + SAVED.replace(ACTION, ACTION + 'let rc=touch(&mut a);'), 'E72'
    yield SAVED.replace(ACTION, 'if choice==0 {' + ACTION + '} else { let at=i; a[at]=5; }'), 'E72'
    yield SAVED.replace(ACTION, 'let at=base+i;a[at]=2;for j in 0..2 invariant[j<=2]{a[j]=5;}'), 'E72'
    yield SAVED.replace(ACTION, 'let at=base+i;a[at]=7;let t=i+1;a[t]=8;'), 'E72'
    yield PAGE.replace('let k = base + i;', 'let k = i;'), 'E88'
    yield PAGE.replace('pages[k] = src[i];', 'pages[k] = src[0];'), 'E88'
    yield PAGE.replace('let page = tick & 15;', 'let page = tick & 14;'), 'E72'
    yield PAGE.replace('let page = tick & 15;', 'let page = tick & 31;'), 'E76'
    # Rebinding inside the loop must not pick up a sibling's saved value.
    yield SAVED.replace(BASE, '').replace(ACTION, 'let base = i >> 1; ' + ACTION), 'E72'
    yield (
        SAVED.replace(BASE, '').replace(ACTION, 'let base:u32 = when { i==0 -> 0; else -> 8; }; ' + ACTION),
        'E72',
    )
    yield (
        SAVED.replace(BASE, 'let base=page * 8; let more:u32=1;')
        .replace(ACTION, 'if choice==0 {' + ACTION + '} else { let at=i+more; a[at]=3; }')
        .replace('a[0]==old(a[0])', 'a[1]==old(a[1])'),
        'E72',
    )
    yield (
        SAVED.replace(BASE, 'let base = page * 8;').replace(
            ACTION, 'if choice==0 {' + ACTION + '} else {let at=0; a[at]=7;}'
        ),
        'E72',
    )
    yield SAVED.replace('let base = page * 8;', 'let alias=page*8; let base=alias;'), 'OK'
    # The origin may come from an earlier read of the very same array.
    yield SAVED.replace(BASE, 'let base = a[1] & 15; guard base > 0 else return 1;'), 'OK'
    yield (
        SAVED.replace(BASE, 'let base = a[1] & 15; guard base > 0 else return 1;').replace(
            'a[0]==old(a[0])', 'a[1]==old(a[1])'
        ),
        'E72',
    )


class PageCaptureTests(unittest.TestCase):
    def test_decisions(self):
        for i, (text, want) in enumerate(cases()):
            with self.subTest(case=i):
                try:
                    compile_source(text)
                except AidError as ex:
                    self.assertEqual(ex.code, want, str(ex))
                else:
                    self.assertEqual(want, 'OK')

    def test_footprint_depends_on_actual_captured_ssa_word(self):
        module = compile_source(SAVED)
        proc, graph = module.procs['update'], module.graphs['update']
        (head,) = [x for b in graph.blocks for x in b.instructions if isinstance(x, Walk)]
        base = dict(head.captures)['base']
        self.assertEqual(list(walk_footprints(proc, graph).values()), [{'a': Prefix(base.key)}])

        def altered(transform):
            return replace(
                graph,
                blocks=tuple(
                    replace(b, instructions=tuple(transform(x) for x in b.instructions))
                    for b in graph.blocks
                ),
            )

        without = altered(
            lambda x: replace(
                head, captures=tuple((name, ref) for name, ref in head.captures if name != 'base')
            )
            if x is head
            else x
        )
        self.assertEqual(list(walk_footprints(proc, without).values()), [{'a': None}])
        for damaged in [
            without,
            altered(
                lambda x: replace(x, args=(head.result, head.result))
                if isinstance(x, Compute) and x.op == '+'
                else x
            ),
            altered(
                lambda x: replace(x, args=(Ref(0, 32), head.result))
                if isinstance(x, Compute) and x.op == '+'
                else x
            ),
            altered(lambda x: replace(x, op='+%') if isinstance(x, Compute) and x.op == '+' else x),
            altered(lambda x: replace(x, row=Ref(31, 32)) if isinstance(x, Store) else x),
            altered(
                lambda x: replace(x, args=(Ref(0, 32),))
                if isinstance(x, Compute) and x.op == 'bind' and x.result == base
                else x
            ),
        ]:
            with self.assertRaises((InvalidGraph, AidError)):
                verify_graph(proc, damaged, module.target)

    def test_origin_does_not_follow_later_memory_or_scalar_writes(self):
        body = SAVED.replace(BASE, 'let base = a[1] & 15; guard base > 0 else return 1;')
        m = compile_source(body)
        for word in (1, 3, 7, 9, 15, 0xFFFF_FFF1):
            values = [77] * 32
            values[1] = word
            expected = values.copy()
            base = word & 15
            expected[base : base + 8] = [9] * 8
            result = run(m, 'update', [values, 1, 1])
            self.assertEqual(result['objects']['a'], expected)
        src = SAVED.replace(BASE, 'let mut prev=page * 8; let base=prev;').replace(
            ACTION, 'prev=0;' + ACTION
        )
        p = compile_source(src)
        self.assertEqual(run(p, 'update', [[1] * 32, 1, 0])['objects']['a'], [1] * 8 + [9] * 8 + [1] * 16)

    def test_page_boundary_zero_count_and_wraparound(self):
        for group in (1, 8):
            with group_claims(group):
                m, proofs = compile_with_proofs(PAGE)
            self.assertEqual(
                [(p.conditions, p.invariant_checks, p.call_checks) for p in proofs], [(8, 4, 0), (7, 0, 2)]
            )
            self.assertTrue(all('(forall ' not in p.query and '(Array ' not in p.query for p in proofs))
        src = [k + 1 for k in range(384)]
        pages = [k + 10000 for k in range(6144)]
        for tick, n in [
            (0, 0),
            (0, 1),
            (3, 81),
            (15, 384),
            (16, 383),
            (17, 385),
            (2**32 - 1, 384),
            (0, 2**32 - 1),
        ]:
            out = run(m, 'capture', [src, pages, tick, n])
            expected = pages.copy()
            self.assertEqual(out['result'], int(n > 384))
            if n <= 384:
                start = (tick % 16) * 384
                expected[start : start + n] = src[:n]
            if n == 0 or n > 384:
                self.assertEqual(out['events'], [])
            self.assertEqual(out['objects']['pages'], expected)

    def test_changes_in_other_parts_of_the_row_are_visible(self):
        for group in (1, 8):
            for edit in ('if page>0 {pages[0]=1;}', 'if page<15 {pages[6143]=1;}'):
                source = PAGE.replace('pages[k] = src[i];', 'pages[k] = src[i];' + edit)
                with group_claims(group), self.assertRaises(AidError) as err:
                    compile_source(source)
                self.assertEqual(err.exception.code, 'E72')
                self.assertEqual(err.exception.counterexample['condition'], 4)
            for edit in ('pages[0]=1;', 'pages[6143]=1;'):
                with group_claims(group), self.assertRaises(AidError) as err:
                    compile_source(PAGE.replace('pages[k] = src[i];', 'pages[k] = src[i];' + edit))
                self.assertEqual(err.exception.code, 'E88')
                self.assertEqual(err.exception.counterexample['condition'], 2)
