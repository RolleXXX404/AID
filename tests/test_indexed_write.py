"""Checked scalar indices for stores into buffers and their record fields."""

from dataclasses import replace
from pathlib import Path
import unittest

from check import compile_source, compile_with_proofs
from flow import Store, Ref, render
from flowcheck import verify_graph, InvalidGraph
from model import run
from syntax import AidError

TEXT = (Path(__file__).resolve().parents[1] / 'examples/systems/indexed_write.aid').read_text('ascii')
RECORD, PIXEL = TEXT.split('proc replace_pixel')
PIXEL = 'proc replace_pixel' + PIXEL
EVENT = """proc sample(s:signal<u32>,d:edit buffer<u32,256>)->u32
    uses[acquire(s),read(d),write(d)] ensures[
        observed(s,0)>=256=>reads(s)==1&&unwritten(d),
        observed(s,0)<256=>reads(s)==2&&d[observed(s,0)]==observed(s,1)
    ] {
    let k=acquire(s);
    guard k<256 else return 1;
    d[k]=acquire(s);
    return 0;
}"""
STORE = """proc write_one(dst:edit buffer<u32,65>,n:u64)->u32 uses[write(dst)]{
    guard n<65 else return 0;
    dst[n]=19;
    return 1;
}"""
RELOAD = """internal proc poke(b:edit buffer<u32,4>,k:u32)->u32 uses[read(b),write(b)]
    requires[k<4] ensures[b[k]==19,result==0] {b[k]=19;return 0;}
proc reread(a:edit buffer<u32,4>,i:u32)->u32 uses[read(a),write(a)]
    ensures[i<4=>result==19+%old(a[i])] {
    guard i<4 else return 0;
    let before=a[i];
    let rc=poke(&mut a,i);
    return before+%a[i];
}"""
SIBLINGS = """proc choose(a:edit buffer<u32,4>,i:u32,n:u32)->u32 uses[read(a),write(a)] {
    guard i<4 else return 0;
    if n==0 {a[i]=2;} else {a[i]=3;}
    return a[i];
}"""
CALL = """internal proc write_one(d:edit buffer<u32,65>,k:u64,v:u32)->u32
    uses[read(d),write(d)] requires[k<65]
    ensures[result==0, d[k]==v,!unwritten(d)]{d[k]=v;return 0;}
proc change(a:edit buffer<u32,65>,x:u64)->u32 uses[read(a),write(a)]
    ensures[x<65=>a[x]==19,x>=65=>unwritten(a)]{
    guard x<65 else return 1;
    return write_one(&mut a,x,19);
}"""


def cases():
    for src in (TEXT, EVENT, STORE, CALL, RELOAD, SIBLINGS):
        yield src, 'OK'
    for k in (1, 2, 63, 64, 65, 257, 36864, 536870911):
        for ty in ('u32', 'u64'):
            src = STORE.replace('65', str(k)).replace('u64', ty)
            yield src, 'OK'
            yield src.replace('n<', 'n<='), 'E24'
    for old, new, code in [
        ('guard n<65 else return 0;', '', 'E24'),
        ('n:u64', 'n:i64', 'E55'),
        ('write(dst)', 'read(dst)', 'E98'),
        ('edit buffer', 'loan buffer', 'E98'),
        ('dst[n]=19', 'dst[n]+%=19', 'E21'),
        ('dst[n]=19', 'dst[n]=4294967296', 'E10'),
        ('dst[n]=19', 'dst[n+1]=19', 'E02'),
        ('dst[n]=19', 'let pos:u32=0;dst[pos]=19', 'OK'),
        ('dst[n]=19', 'let f=n<1;dst[f]=19', 'E24'),
        ('dst[n]=19', 'let seg=slice_mut(dst,0,1);dst[n]=19', 'E95'),
        ('dst[n]=19', 'let seg=slice_mut(dst,0,1);drop seg;dst[n]=19', 'OK'),
        ('dst[n]=19;', 'edit dst as work{work[n]=19;}', 'OK'),
        ('dst[n]=19', 'let mut i:u64=n;i=65;dst[i]=19', 'E24'),
        ('dst[n]=19', 'let mut i:u64=n;i=23;dst[i]=19', 'OK'),
    ]:
        yield STORE.replace(old, new), code
    yield PIXEL.replace('image[point] = pixel;', 'image[0] = pixel;'), 'E72'
    yield PIXEL.replace('image[point] = pixel;', 'image[point] = previous;'), 'E72'
    yield RECORD.replace('value +%=', 'value +='), 'E16'
    yield RECORD.replace('value +%=', 'value -%='), 'E72'
    yield RECORD.replace('value +%= delta;', 'value +%= delta;data[at_index].tag=19;'), 'E72'
    yield RECORD.replace('data[at_index].value +%=', 'data[probe].value +%='), 'E24'
    yield RECORD.replace('data[at_index].value +%=', 'data[at_index].bad +%='), 'E51'
    yield CALL.replace('d[k]=v;', 'd[0]=v;'), 'E72'
    yield CALL.replace('guard x<65 else return 1;', ''), 'E76'
    yield EVENT.replace('d[k]=acquire(s);', 'd[k]=k;'), 'E72'
    yield EVENT.replace('d[k]=acquire(s);', 'd[acquire(s)]=k;'), 'E03'
    yield (
        """proc f(d:edit buffer<f32,12>,i:u32)->u32 uses[fp,read(d),write(d)]
        ensures[i<12=>d[i]==1.0] {guard i<12 else return 1;d[i]=1.0;return 0;}""",
        'OK',
    )


class IndexedWriteTests(unittest.TestCase):
    def test_programs(self):
        for src, want in cases():
            with self.subTest(source=src[:75], expected=want):
                try:
                    compile_source(src)
                except AidError as ex:
                    self.assertEqual(ex.code, want, (str(ex), src))
                else:
                    self.assertEqual(want, 'OK', src)

    def test_wide_record_address_and_traces(self):
        mod, proofs = compile_with_proofs(TEXT)
        self.assertEqual([p.conditions for p in proofs], [5, 2])
        self.assertEqual(mod.ir.count('getelementptr [32 x i8], ptr %p0, i64 %p1'), 1)
        self.assertEqual(mod.ir.count('getelementptr i8, ptr %v2, i32 16'), 1)
        self.assertEqual(mod.ir.count('getelementptr i32, ptr %p0, i32 %p1'), 1)
        self.assertNotIn('trunc i64', mod.ir)
        flow = render(mod.procs['increment'], mod.graphs['increment'])
        self.assertIn('store data[at_index:u64].value', flow)
        data = [dict(tag=i + 100, value=i + 2) for i in range(257)]
        for k in [0, 1, 63, 64, 255, 256, 257, 2**32, 2**64 - 1]:
            end = run(mod, 'increment', [data, k, 2**64 - 1, 0], store_values=True)
            self.assertEqual(end['result'], int(k >= 257))
            expected = [r.copy() for r in data]
            if k < 257:
                expected[k]['value'] -= 1
            self.assertEqual(end['objects']['data'], expected)
            self.assertEqual(
                end['events'],
                [['read', 'data', k, 'value'], ['store', 'data', k, 'value', k + 1]] if k < 257 else [],
            )

    def test_ownership_and_evaluation_order(self):
        m = compile_source(EVENT)
        inputs = [0] * 256
        for obs in [[256], [255, 17]]:
            trace = run(m, 'sample', [{'reads': obs}, inputs])
            self.assertEqual(
                [e[0] for e in trace['events']],
                ['acquire'] if len(obs) == 1 else ['acquire', 'acquire', 'store'],
            )
            self.assertEqual(trace['objects']['d'][255], obs[-1] if len(obs) == 2 else 0)

    def test_no_forged_row_column_or_extent(self):
        m = compile_source(RECORD)
        g = m.graphs['increment']
        (block,) = [b for b in g.blocks if any(isinstance(i, Store) for i in b.instructions)]
        (op,) = [i for i in block.instructions if isinstance(i, Store)]
        for bad in (
            replace(op, row=Ref('p3', 64)),
            replace(op, row=Ref(257, 64)),
            replace(op, row=Ref('p1', 32)),
            replace(op, row=Ref(0, 1)),
            replace(op, row=Ref(False, 64)),
            replace(op, index=3),
        ):
            replacement = replace(
                block, instructions=tuple(bad if i is op else i for i in block.instructions)
            )
            with self.assertRaises(InvalidGraph):
                verify_graph(
                    m.procs['increment'],
                    replace(g, blocks=tuple(replacement if b is block else b for b in g.blocks)),
                    m.target,
                )

    def test_only_the_dominating_address_is_shared(self):
        module = compile_source(RELOAD)
        raw = module.ir.split('@reread(')[1]
        self.assertEqual(raw.count('getelementptr i32'), 1)
        self.assertEqual(raw.count('load i32'), 2)
        result = run(module, 'reread', [[4, 5, 6, 7], 2])
        self.assertEqual(result['result'], 25)
        self.assertEqual(result['events'], [['read', 'a', 2], ['store', 'a', 2], ['read', 'a', 2]])
        other = compile_source(SIBLINGS)
        self.assertEqual(other.ir.count('getelementptr i32'), 3)
        for flag, expected in [(0, 2), (1, 3)]:
            answer = run(other, 'choose', [[0] * 4, 3, flag])
            self.assertEqual(answer['result'], expected)
            self.assertEqual(answer['objects']['a'], [0, 0, 0, expected])
