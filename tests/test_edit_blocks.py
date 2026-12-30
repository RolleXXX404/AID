"""Static row/field stores and modular effects on arrays of records."""

from dataclasses import replace
from pathlib import Path
import math
import unittest

from abi import describe, interface
from check import compile_source, compile_with_proofs
from flow import Graph, render
from flowcheck import InvalidGraph, verify_graph
from model import run
from postcheck import group_claims
from proof_reports import independent
from syntax import AidError
from verification.edit_blocks import SHIFT

EXAMPLES = Path(__file__).resolve().parents[1] / 'examples'
PREFIX = (EXAMPLES / 'systems/edit_blocks.aid').read_text('ascii')
CONJ = (EXAMPLES / 'arithmetic/conjugate.aid').read_text('ascii')
HEADER = 'record Pair{lo:u32; hi:u64;} '
WRITE = HEADER + 'proc f(dst:edit view<Pair,3>)->u32 uses[read(dst),write(dst)]'
LOAN = (
    HEADER
    + """
fn last(a:loan view<Pair,3>)->u64 uses[read(a)]
    requires[a[2].hi<10] ensures[result==a[2].hi] = a[2].hi;
proc set(dst:edit view<Pair,3>)->u64 uses[read(dst),write(dst)] ensures[result==9]{
    dst[2].hi=9;
    return last(&dst);
}"""
)
MODULE = """module data {pub record Item { hit:u32; }
    pub internal proc tag(x:edit view<Item,2>)->u32 uses[read(x),write(x)]
        ensures[x[1].hit<4, x[0].hit==old(x[0].hit)] {
        x[1].hit=3;
        return 0;
    }
}
use data::Item;
proc f(a:edit view<Item,2>,row:loan view<u32,4>)->u32
uses[read(a),write(a),read(row)] ensures[a[0].hit==old(a[0].hit)] {
    let v=data::tag(&mut a);
    return row[a[1].hit];
}"""
ALIASES = (
    WRITE
    + """ ensures[dst[1].hi==33,result==33] {
    edit dst as x { x[1].hi=33; }
    loan dst as a { let v:u64=a[1].hi; }
    return 33;
}"""
)


def cases():
    for s in (CONJ, CONJ.replace('f32', 'f64'), PREFIX + SHIFT, LOAN, MODULE, ALIASES):
        yield s, 'OK'
    # Removing the proof should leave the exact signature from the user example.
    yield (
        (
            CONJ.split('    ensures')[0].replace('read(dst), ', '')
            + '{\n    for i'
            + CONJ.rsplit('    for i', 1)[1]
        ),
        'OK',
    )
    yield CONJ.replace('= -src[i].im;', '= src[i].im;'), 'E72'
    yield CONJ.replace('dst[i].re = src[i].re;', 'dst[i].im = src[i].re;'), 'E72'
    yield CONJ.replace('for i in 0..64', 'for i in 0..63'), 'E72'
    yield CONJ.replace('dst: edit', 'dst: loan'), 'E98'
    yield PREFIX.replace('active <= N else', 'active <= 7 else'), 'E76'
    yield PREFIX.replace('value +%= 1', 'value +%= 2'), 'E72'
    yield PREFIX.replace('active <= N]', 'active <= 7]'), 'E83'
    yield PREFIX.replace('i in 0..active', 'i in 0..6'), 'E72'
    yield PREFIX.replace('dst[i].value +%=', 'dst[i].value +='), 'E16'
    yield PREFIX.replace('dst[i].value +%=', 'dst[i+1].value +%='), 'E24'
    yield PREFIX.replace('dst[i].value +%=', 'dst[i-1].value +%='), 'E16'
    yield LOAN.replace('dst[2].hi=9', 'dst[1].hi=9'), 'E76'
    yield LOAN.replace('dst[2].hi=9', 'dst[2].hi=10'), 'E76'
    yield MODULE.replace('x[1].hit<4', 'x[1].hit<5'), 'E24'
    yield MODULE.replace('x[1].hit<4', 'x[0].hit<4'), 'E72'
    yield MODULE.replace('a[1].hit];', 'a[0].hit];'), 'E24'
    yield MODULE.replace('let v=data::tag', 'a[0].hit=7;let v=data::tag'), 'E72'
    yield ALIASES.replace('edit dst', 'loan dst'), 'E95'
    yield ALIASES.replace('x[1].hi=33', 'dst[1].hi=33'), 'E95'
    yield WRITE + '{dst.hi=1;return 0;}', 'E51'
    yield WRITE + '{dst[1]=1;return 0;}', 'E51'
    yield WRITE + '{dst[0].missing=1;return 0;}', 'E51'
    yield WRITE + '{dst[1].hi=dst[0].lo;return 0;}', 'E12'
    yield WRITE + '{let n=1;dst[n].hi=1;return 0;}', 'E02'
    yield WRITE + '{dst[1].lo=4294967296;return 0;}', 'E10'
    yield WRITE.replace('edit', 'own') + '{drop dst;return 0;}', 'E94'
    yield WRITE.replace(',write(dst)', '') + '{return 0;}', 'E94'
    yield WRITE.replace('read(dst),', '') + '{dst[1].lo +%= 1;return 0;}', 'E21'
    yield WRITE + 'ensures[dst[1].hi==old(dst[1].hi),!unwritten(dst)]{dst[1].hi=dst[1].hi;return 0;}', 'OK'
    yield WRITE + 'ensures[unwritten(dst)]{dst[1].hi=dst[1].hi;return 0;}', 'E72'
    yield WRITE + '{store dst[1].lo=3;return dst[1].lo;}', 'OK'
    for size in (1, 2, 6, 16, 63, 64):
        proc = WRITE.replace('Pair,3', f'Pair,{size}')
        yield proc + f'{{dst[{size - 1}].hi=1;return 0;}}', 'OK'
        yield proc + f'{{dst[{size}].lo=1;return 0;}}', 'E24'
        yield proc + f'{{for i in 0..{size} {{ dst[i].lo=1;dst[i].hi=2; }}return 0;}}', 'OK'
        yield proc + f'{{for i in 0..{size} {{ dst[i+1].lo=1; }}return 0;}}', 'E24'
    for index in (2**32 - 1, 2**32, 2**64 - 1):
        yield WRITE + f'{{dst[{index}].lo=1;return 0;}}', 'E24'
    for width in (32, 64):
        fields = ''.join(f'x{i}:u{width};' for i in range(64))
        header = (
            'record Wide{'
            + fields
            + '}proc update(block:edit view<Wide,64>)->u32 uses[read(block),write(block)]'
        )
        body = ' ensures[block[63].x63==17,block[63].x62==old(block[63].x62)]{block[63].x63=17;return 0;}'
        yield header + body, 'OK'
        yield header + body.replace('x63=17', 'x62=17'), 'E72'
        yield header + body.replace('63].x63=17', '64].x63=17'), 'E24'


class EditBlocks(unittest.TestCase):
    def test_decisions(self):
        for i, (src, status) in enumerate(cases()):
            with self.subTest(case=i):
                try:
                    compile_source(src)
                except AidError as ex:
                    self.assertEqual(ex.code, status, ex)
                else:
                    self.assertEqual(status, 'OK', src)

    def test_offsets_alignment_and_abi(self):
        module = compile_source(PREFIX, loops='keep')
        abi = describe(module)
        self.assertEqual(abi['version'], 5)
        dst = abi['procedures'][0]['arguments'][0]
        self.assertEqual(
            (dst['count'], dst['bytes'], dst['alignment'], dst['writable']), (6, 192, 16, True)
        )
        self.assertIn('Aid_Element *p0', interface(module, 'c'))
        self.assertIn('*mut Aid_Element', interface(module, 'rust'))
        self.assertIn('getelementptr [32 x i8], ptr %p0, i32 %lb', module.ir)
        self.assertIn('store dst[5].value', render(module.procs['update'], module.graphs['update']))

    def test_dynamic_prefix_and_unchanged_input(self):
        data = [dict(id=i, value=2**64 - i - 1) for i in range(6)]
        module = compile_source(PREFIX)
        for n in [*range(8), 2**32 - 1]:
            actual = run(module, 'increment', [data, n], store_values=True)
            active = n if n <= 6 else 0
            self.assertEqual(actual['result'], int(n > 6))
            self.assertEqual(len(actual['events']), active * 2)
            for i, before in enumerate(data):
                self.assertEqual(before, dict(id=i, value=2**64 - i - 1))
                want = (before['value'] + int(i < active)) % (2**64)
                self.assertEqual(actual['objects']['dst'][i], dict(id=i, value=want))
                if i < active:
                    self.assertEqual(actual['events'][i * 2 + 1], ['store', 'dst', i, 'value', want])

    def test_row_aliases_and_negation(self):
        module = compile_source(CONJ)
        src = [{'re': i, 'im': float(i)} for i in range(64)]
        out = [{'re': 7, 'im': 7} for _ in range(64)]
        for inputs in ([src, src], [src, [out[0]] * 64], [src, [*out[:63], src[0]]]):
            with self.assertRaisesRegex(ValueError, 'aliases'):
                run(module, 'transform', inputs)
        result = run(module, 'transform', [src, out])
        self.assertEqual(len(result['events']), 256)
        self.assertEqual(result['objects']['dst'][-1], {'re': 63.0, 'im': -63.0})
        self.assertEqual(math.copysign(1, result['objects']['dst'][0]['im']), -1)
        self.assertEqual(out, [{'re': 7, 'im': 7} for _ in range(64)])

    def test_wrong_word_detected_in_the_last_row(self):
        with group_claims(8), self.assertRaises(AidError) as err:
            compile_with_proofs(CONJ.replace('for i in 0..64', 'for i in 0..63'))
        self.assertEqual(err.exception.code, 'E72')
        self.assertEqual(err.exception.counterexample['family'], dict(binder='i', index=63))

    def test_independent_graph_rejects_bad_offsets_and_types(self):
        m = compile_source(WRITE + '{dst[2].hi=12;return 0;}')
        (block,) = m.graphs['f'].blocks
        (store,) = block.instructions
        self.assertEqual(store.index, 5)
        for k in (-1, 4, 6, 2**32, True):
            broken = replace(block, instructions=(replace(store, index=k),))
            with self.assertRaises(InvalidGraph):
                verify_graph(m.procs['f'], Graph((broken,)), m.target)

    def test_observer_preserves_field_even_when_values_are_local(self):
        src = (
            HEADER
            + 'proc p(a:edit view<Pair,40>,secret:u32)->u32 uses[write(a)]{if secret==0 {a[39].lo=1;}else{a[39].hi=1;}return 0;}'
        )
        self.assertEqual(independent(src, secret=['secret'], local=['a'])['status'], 'different')
        same = src.replace('hi=1', 'lo=2')
        self.assertEqual(independent(same, secret=['secret'], local=['a'])['status'], 'independent')
        self.assertEqual(independent(same, secret=['secret'])['status'], 'different')
