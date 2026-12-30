"""Checked subranges, typed disjointness and memory through calls."""

from dataclasses import replace
from pathlib import Path
import unittest

from check import compile_source, compile_with_proofs
from flow import Slice, Graph, Ref
from flowcheck import InvalidGraph, verify_graph
from model import run
from proof_reports import independent
from syntax import AidError

EXAMPLES = Path(__file__).resolve().parents[1] / 'examples'
COPY = (EXAMPLES / 'systems/slices.aid').read_text('ascii')
STENCIL = (EXAMPLES / 'arithmetic/stencil.aid').read_text('ascii')
HEADER = 'proc f(data:edit view<u32,6>,i:u32)->u32 uses[read(data),write(data)] '
NESTED = (
    HEADER
    + """ensures [i==1=>data[3]==5,i>2=>unwritten(data),data[0]==old(data[0])] {
    let a=slice_mut(data,i,4) else return 1;
    let b=slice_mut(a,1,3);
    b[1]=5;
    return b[1];
}"""
)
ONCE = """proc f(row:loan view<u32,6>,s:signal<u64>)->u32 uses[read(row),acquire(s)]
ensures [reads(s)==1, observed(s,0)>4=>result==99, all k in 0..5 { observed(s,0)==k=>result==row[k+1] }] {
    let a=slice(row,acquire(s),2) else return 99;
    return a[1];
}"""
BLOCK = """struct V layout(size=32,align=16){x:u32 at 4;y:u64 at 16;}
proc update(row:edit view<V,6>,i:u64)->u64 uses[read(row),write(row)]
ensures [i>4=>result==0&&unwritten(row), i<=4=>result==9, all j in 0..5 {
    i==j=>row[j+1].y==9 && row[j+1].x==old(row[j+1].x) }] {
    let a=slice_mut(row,i,2) else return 0;
    a[1].y=9;
    return a[1].y;
}"""
LOOP = (
    HEADER
    + """ensures[all n in 0..6 {data[n]==old(data[n])+%1}]{
    for j in 0..3 {
        let s=slice_mut(data,j*2,2);
        s[0] +%= 1;
        s[1] +%= 1;
    }
    return 0;
}"""
)
CALL = """internal proc fix(v:edit view<u32,2>)->u32 uses[read(v),write(v)]
requires [v[0]<10] ensures[v[0]==old(v[0])+1,v[1]==old(v[1]),result==0]{v[0]+=1;return 0;}
proc f(d:edit view<u32,5>)->u32 uses[read(d),write(d)] ensures[d[2]==8,d[3]==old(d[3])] {
    d[2]=7;
    let b=slice_mut(d,2,2);
    return fix(&mut b);
}"""
FP = """proc fraction(input:loan view<double,4>,start:u64)->double uses[fp, read(input)] {
    let x=slice(input,start,2) else return 0.0;
    return x[0];
}"""


def cases():
    for src in (ONCE, NESTED, BLOCK, LOOP, CALL, FP, STENCIL, STENCIL.replace('f32', 'f64')):
        yield src, 'OK'
    for k in (0, 1, 3, 4, 5, 6, 2**32 - 1, 2**32, 2**64 - 1):
        for op in ('slice', 'slice_mut'):
            for checked in (False, True):
                body = f'let v={op}(data,{k},2)' + (' else return 1;' if checked else ';')
                yield HEADER + '{' + body + 'return v[1];}', 'OK' if checked or k <= 4 else 'E24'
    for change, replacement, code in (
        ('slice_mut(dst, position, 2)', 'slice_mut(dst, position, 1)', 'E77'),
        ('slice(src, offset, 2)', 'slice(src, offset, 3)', 'E77'),
        ('slice(src, offset, 2)', 'slice_mut(src, offset, 2)', 'E95'),
        ('slice_mut(dst, position, 2)', 'slice(dst, position, 2)', 'E77'),
        ('let block = slice(src, offset, 2) else return 1;', 'let block = slice(src, offset, 2);', 'E24'),
        ('slice_mut(data, 2, 2)', 'slice_mut(data, 1, 2)', 'E95'),
        ('copy_pair(block, target)', 'copy_pair(&block, &mut target)', 'OK'),
        ('copy_pair(block, target)', 'copy_pair(block, &target)', 'E77'),
        ('position > 3', 'position >= 3', 'E72'),
        ('output[i] = input[i];', 'output[i] = 0;', 'E72'),
    ):
        yield COPY.replace(change, replacement), code
    yield ONCE.replace('reads(s)==1', 'reads(s)==2'), 'E72'
    yield NESTED.replace('a,1,3', 'a,2,3'), 'E24'
    yield NESTED.replace('a,1,3', 'a,1,5'), 'E04'
    yield NESTED.replace('b[1]=5;', 'a[1]=5;'), 'E95'
    yield NESTED.replace('b[1]=5;', 'drop a;'), 'E95'
    yield NESTED.replace('b[1]=5;', 'drop b;'), 'E94'
    yield BLOCK.replace('i==j=>row[j+1].y==9', 'i==j=>row[j].y==9'), 'E72'
    yield BLOCK.replace('a[1].y=9', 'a[2].y=9'), 'E24'
    yield LOOP.replace('j*2,2', 'j*3,2'), 'E24'
    yield CALL.replace('d[2]=7', 'd[1]=7'), 'E76'
    yield CALL.replace('v[0]<10', 'v[0]<7'), 'E76'
    yield CALL.replace('d[2]==8', 'd[2]==7'), 'E72'
    yield CALL.replace('d[2]=7;', 'd[2]=7;d[3]=0;'), 'E72'
    for body, code in (
        ('let x=slice(data,0,6);return x[5];', 'OK'),
        ('let x=slice(data,0,6);return x[6];', 'E24'),
        ('let x=slice(data,0,0);return 1;', 'E04'),
        ('let x=slice(data,0,7);return 1;', 'E04'),
        ('let x=slice(data,0,i);return 1;', 'E04'),
        ('let x=slice(data,0,-1);return 1;', 'E04'),
        ('let x=slice(data,0,2);x[1]=1;return 0;', 'E98'),
        ('let x=slice(data,0,2);data[4]=1;return 0;', 'E95'),
        ('let x=slice_mut(data,1,2);return data[4];', 'E95'),
        ('let x=slice_mut(data,1,2);x[0]=1;drop x;return data[1];', 'OK'),
        ('let x=slice_mut(data,1,2);drop x;drop x;return 0;', 'E94'),
        ('let x=slice_mut(data,i,2) else {return x[0];} return 0;', 'E94'),
        ('if i==0 {let x=slice(data,0,3);}return x[0];', 'E94'),
        ('for j in 0..3 {let x=slice(data,j,2);}return x[0];', 'E94'),
        ('let x=slice(data,0,2);let x=slice(data,1,2);return 0;', 'E11'),
        ('let data=slice(data,0,2);return 0;', 'E11'),
        ('let mut x=slice(data,0,2);return 0;', 'E94'),
        ('let x=slice(i,0,2);return 0;', 'E94'),
        ('let x=slice(data,0);return 0;', 'E77'),
        ('let x=slice(data,i==0,2) else return 1;return 0;', 'E55'),
        ('let x=slice(data,i+2,2) else return 1;return 0;', 'E16'),
        ('guard i<=4 else return 1;let x=slice(data,i,2);return x[1];', 'OK'),
        ('guard i<=5 else return 1;let x=slice(data,i,2);return x[1];', 'E24'),
        ('let x=slice(data,i,2) else {let a=1;} return 0;', 'E36'),
        ('let x=slice(data,2,2);let y=slice(data,1,3);return y[2];', 'OK'),
        ('let x=slice_mut(data,0,3);let y=slice_mut(data,3,3);x[0]=y[2];return 0;', 'OK'),
        ('let x=slice_mut(data,1,3);let y=slice_mut(data,3,3);x[0]=y[2];return 0;', 'E95'),
        (
            'guard i<=1 else return 1;let x=slice(data,i,2);let y=slice_mut(data,3,3);y[2]=x[0];return 0;',
            'OK',
        ),
        (
            'guard i<=2 else return 1;let x=slice(data,i,2);let y=slice_mut(data,3,3);y[2]=x[0];return 0;',
            'E95',
        ),
        ('let x=slice(data,0,3);if i==0 {drop x;} return 0;', 'E97'),
        (
            'guard data[0]<6 else return 0;let x=slice_mut(data,0,2);x[0]=7;drop x;return data[data[0]];',
            'E24',
        ),
    ):
        yield HEADER + '{' + body + '}', code
    yield HEADER.replace('edit', 'own') + '{let s=slice_mut(data,0,2);drop data;return 0;}', 'E95'
    yield HEADER.replace('edit', 'own') + '{let s=slice_mut(data,0,2);drop s;drop data;return 0;}', 'OK'
    yield (
        HEADER.replace('edit', 'own')
        + '{let b=move data;let s=slice_mut(b,1,2);s[0]=1;drop s;drop b;return 0;}',
        'OK',
    )
    yield HEADER.replace('read(data),', '') + '{let b=slice(data,0,2);return 0;}', 'E21'
    yield HEADER.replace(',write(data)', '') + '{let b=slice_mut(data,0,2);return 0;}', 'E21'
    yield 'fn slice(n:u32)->u32=n;proc old(a:u32)->u32 uses[]{let x=slice(a);return x;}', 'OK'


class SliceTests(unittest.TestCase):
    def test_decisions(self):
        for i, (src, status) in enumerate(cases()):
            with self.subTest(case=i):
                try:
                    compile_source(src)
                except AidError as ex:
                    self.assertEqual(ex.code, status, ex)
                else:
                    self.assertEqual(status, 'OK', src)

    def test_boundaries_and_new_state(self):
        m, proofs = compile_with_proofs(COPY)
        self.assertEqual([p.procedure for p in proofs], ['copy_pair', 'copy_at', 'duplicate_pair'])
        source = [10, 20, 30, 40, 50]
        for offset in (0, 1, 2, 3, 4, 5, 2**32 - 1, 2**32, 2**64 - 1):
            for pos in (0, 1, 2, 3, 4, 5, 2**32 - 1):
                out = [12, 13, 14, 15, 16]
                reply = run(m, 'copy_at', [source, offset, out, pos], store_values=True)
                target = out.copy()
                status = 1 if offset > 3 else 2 if pos > 3 else 0
                expected = []
                if status == 0:
                    target[pos : pos + 2] = source[offset : offset + 2]
                    for i in range(2):
                        expected.extend(
                            [['read', 'src', offset + i], ['store', 'dst', pos + i, source[offset + i]]]
                        )
                self.assertEqual(reply['events'], expected)
                self.assertEqual(reply['result'], status)
                self.assertEqual(reply['objects'], {'dst': target})
                self.assertEqual(out, [12, 13, 14, 15, 16])
        self.assertEqual(run(m, 'duplicate_pair', [[10, 11, 12, 13]])['objects']['data'], [10, 11, 10, 11])
        self.assertEqual(m.ir.count('icmp ule '), 2)
        self.assertNotIn('alloca', m.ir)
        self.assertNotIn('memcpy', m.ir)

    def test_snapshot_is_a_position_not_a_recomputed_expression(self):
        m = compile_source(ONCE)
        for offset in range(7):
            reply = run(m, 'f', [[5, 4, 3, 2, 1, 0], {'reads': [offset]}])
            expected = [['acquire', 's']] + ([['read', 'row', offset + 1]] if offset <= 4 else [])
            self.assertEqual(reply['events'], expected)
            self.assertEqual(reply['result'], 4 - offset if offset <= 4 else 99)
        self.assertEqual(m.ir.count('load atomic'), 1)
        m = compile_source(HEADER + '{let mut n:u32=1;let s=slice(data,n,2);n=4;return s[0];}')
        self.assertEqual(run(m, 'f', [[2, 4, 6, 8, 10, 12], 0])['result'], 4)

    def test_record_slices_and_lexical_lifetime(self):
        m = compile_source(BLOCK)
        cells = [dict(x=k, y=12) for k in range(6)]
        for n in (0, 1, 2, 3, 4, 5, 2**64 - 1):
            out = run(m, 'update', [cells, n], store_values=True)
            want = [dict(x=k, y=9 if k == n + 1 else 12) for k in range(6)]
            self.assertEqual(out['objects']['row'], want)
            if n <= 4:
                self.assertEqual(out['events'][0], ['store', 'row', n + 1, 'y', 9])
            else:
                self.assertEqual(out['events'], [])
        self.assertIn('getelementptr [32 x i8], ptr %p0, i64 %p1', m.ir)
        for mode in ('expand', 'keep', '2'):
            loop = compile_source(LOOP, loops=mode)
            self.assertEqual(run(loop, 'f', [[9] * 6, 0])['objects']['data'], [10] * 6)
            self.assertIn('getelementptr', loop.ir)

    def test_wrong_requirement_reports_the_selected_row(self):
        with self.assertRaises(AidError) as err:
            compile_source(CALL.replace('d[2]=7', 'd[2]=10'))
        self.assertEqual(err.exception.code, 'E76')
        self.assertEqual(err.exception.counterexample['arguments']['v[0]'], '10')

    def test_observer_uses_the_absolute_address(self):
        text = HEADER + '{let b=slice_mut(data,i&1,2);b[0]=0;return 0;}'
        self.assertEqual(independent(text, secret=['i'], local=['data'])['status'], 'different')
        self.assertEqual(
            independent(text.replace('i&1', '1'), secret=['i'], local=['data'])['status'], 'independent'
        )

    def test_slice_guards_require_actual_dominating_bound(self):
        m = compile_source(NESTED)
        proc = m.procs['f']
        graph = m.graphs['f']
        entry = graph.blocks[0]
        changed = replace(entry.end, no=entry.end.yes, yes=entry.end.no)
        with self.assertRaises(InvalidGraph):
            verify_graph(proc, Graph((replace(entry, end=changed), *graph.blocks[1:])), m.target)
        for i, b in enumerate(graph.blocks):
            for j, inst in enumerate(b.instructions):
                if not isinstance(inst, Slice):
                    continue
                for fake in (
                    replace(inst, offset=Ref(2**32 - 1, 32)),
                    replace(inst, source='wrong'),
                    replace(inst, name='absent'),
                    replace(inst, offset=Ref(0, 1)),
                    replace(inst, token=replace(inst.token, s='slice')),
                ):
                    new = replace(b, instructions=(*b.instructions[:j], fake, *b.instructions[j + 1 :]))
                    with self.assertRaises(InvalidGraph):
                        verify_graph(
                            proc, Graph((*graph.blocks[:i], new, *graph.blocks[i + 1 :])), m.target
                        )
