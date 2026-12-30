"""Sparse histories, call-frame memory and global selection across pages."""

from dataclasses import replace
import json
from pathlib import Path
import unittest

from abi import describe, interface
from abi_peer import compare
from check import compile_source, compile_with_proofs
from flowcheck import verify_graph, InvalidGraph
from model import run
from mutation_model import arguments, confirm_violation, Inconclusive
from postcheck import group_claims
from proof_reports import independent
from syntax import AidError

EXAMPLES = Path(__file__).resolve().parents[1] / 'examples'
PIXELS = (EXAMPLES / 'systems/buffers.aid').read_text('ascii')
PAGE = (EXAMPLES / 'arithmetic/spectrum.aid').read_text('ascii')
WRONG_PAGE = PAGE.replace(
    'let first = (bin >> 6) << 6;', 'let first:u32 = when {bin==511 -> 384;else -> (bin >> 6) << 6;};'
)
READ = """proc sample(a:loan buffer<u32,36864>,i:u64)->u32 uses[read(a)]
ensures [i>=36864 => result==0, i<36864 => result==a[i]] {
    guard i<36864 else return 0;
    return a[i];
}"""
WHOLE = """internal proc write_at(a:edit buffer<u32,36864>,idx:u64)->u32
uses[read(a),write(a)] requires[idx<36864]
ensures [result==0,a[idx]==7,!unwritten(a)] {
 let part=slice_mut(a,idx,1);
 part[0]=7;
 return 0;
}
proc f(buf:edit buffer<u32,36864>,i:u64)->u32 uses[read(buf),write(buf)]
ensures [i>=36864=>result==1 && unwritten(buf), i<36864=>result==0&&buf[i]==7&&!unwritten(buf)]{
 guard i<36864 else return 1;
 return write_at(&mut buf,i);
}"""
REQUIRE = """fn grab(a:loan buffer<u32,36864>,idx:u32)->u32 uses[read(a)]
requires[idx<36864,a[idx]<10] ensures[result==a[idx]] = a[idx];
proc f(buf:edit buffer<u32,36864>,i:u32)->u32 uses[read(buf),write(buf)]
ensures [i>=36864=>result==1 && unwritten(buf), i<36864=>result==7]{
 guard i<36864 else return 1;
 let w=slice_mut(buf,i,1);
 w[0]=7;
 drop w;
 return grab(&buf,i);
}"""
BRANCH = """proc pick(a:edit buffer<u64,1024>,index:u32,k:u32)->u64
uses [read(a),write(a)]
ensures[index>=1024=>result==0&&unwritten(a),
    index<1024=>result==a[index]&&!unwritten(a),
    index<1024&&k==0=>a[index]==9, index<1024&&k!=0=>a[index]==12] {
 let out=slice_mut(a,index,1) else return 0;
 if k==0 {out[0]=9;} else {out[0]=12;}
 return out[0];
}"""
EPOCHS = """internal proc op(a:edit buffer<u32,8192>,x:u32)->u32 uses[read(a),write(a)]
ensures [result==x, x==0=>unwritten(a), x!=0=>a[4096]==x && !unwritten(a)] {
    if x==0 {return 0;}
    a[4096]=x;return x;
}
proc act(a:edit buffer<u32,8192>,x:u32)->u32 uses[read(a),write(a)]
ensures [result==3, a[4096]==3, !unwritten(a)] {
    let v=op(&mut a,x);
    let z=op(&mut a,3);
    let nop=op(&mut a,0);
    return a[4096];
}"""
CHAIN = """proc sample(d:edit buffer<u32,4096>,i:u64)->u32 uses[read(d),write(d)]
ensures[i<=4032=>result==d[i+63]&&result==11, i>4032=>unwritten(d)] {
    let a=slice_mut(d,i,64) else return 0;
    let b=slice_mut(a,56,8);
    b[7]=11;
    drop b;
    return a[63];
}"""
AGREE = """proc equal(a:loan buffer<u32,131072>,x:u64,y:u64)->u32 uses[read(a)]
ensures[x==y && x<131072 => result==0]{
    guard x<131072 else return 1;
    guard y<131072 else return 2;
    return a[x] ^ a[y];
}"""


SPAN = """internal proc adjust(x:edit view<u32,32>,enabled:u32)->u32 uses[write(x)]
ensures[enabled==0=>unwritten(x), enabled!=0=>!unwritten(x), result==0] {
    if enabled!=0 { x[0]=42; }
    return 0;
}
proc p(data:edit buffer<u32,65536>,i:u64,n:u32,k:u64)->u32 uses[read(data),write(data)]
ensures[
    i>65504=>result==1&&unwritten(data),
    i<=65504=>result==0,
    n==0=>unwritten(data),
    i<=65504 && k<65536 && (k<i || k>=i+32) => data[k]==old(data[k]),
    n==0 && k<65536 => data[k]==old(data[k])
] {
    let active=slice_mut(data,i,32) else return 1;
    return adjust(active,n);
}"""


def cases():
    for good in (READ, WHOLE, REQUIRE, BRANCH, EPOCHS, CHAIN, AGREE, SPAN):
        yield good, 'OK'
    yield SPAN.replace('k<i || k>=i+32', 'k<=i || k>=i+32'), 'E72'
    yield SPAN.replace('k<i || k>=i+32', 'k<i || k>=i+31'), 'E72'
    yield SPAN.replace('enabled==0=>unwritten(x),', ''), 'E72'
    yield SPAN.replace('n==0 && k<65536', 'n==1 && k<65536'), 'E72'
    for width in ('f32', 'f64'):
        yield PAGE.replace('f32', width), 'OK'
        yield WRONG_PAGE.replace('f32', width), 'E72'
        yield (
            PAGE.replace('f32', width).replace(
                'out.re = page[slot_index].re', 'out.re = page[slot_index].im'
            ),
            'E72',
        )
    for n in (1, 64, 65, 192, 512, 36864, 65536, 131072, 2**20, 2**29 - 1):
        variant = READ.replace('36864', str(n))
        yield variant, 'OK'
        yield variant.replace('i<' + str(n) + ' else', 'i<=' + str(n) + ' else'), 'E24'
    for n in (0, 2**29, 2**32 - 1, 2**32, 2**64 - 1):
        yield READ.replace('36864', str(n)), 'E04'
    for old, new, status in [
        ('buffer', 'view', 'E04'),
        ('loan ', '', 'E94'),
        ('i<36864 => ', '', 'E72'),
        ('a[i]]', 'a[36864]]', 'E24'),
        ('a[i]]', 'a[i==0]]', 'E71'),
        ('a[i]]', 'a[0]]', 'E72'),
        ('i>=36864 => result==0', 'i>=36864 || result==a[i]', 'OK'),
    ]:
        yield READ.replace(old, new), status
    yield PIXELS.replace('cell[0] == value,', ''), 'E72'
    yield PIXELS.replace('image[probe] == old(image[probe])', 'image[probe] == 0'), 'E72'
    yield PIXELS.replace('probe != index', 'probe == index'), 'E72'
    yield PIXELS.replace('drop selected;', ''), 'E95'
    yield WHOLE.replace('a[idx]==7,', ''), 'E72'
    yield WHOLE.replace('write_at(&mut buf,i)', 'write_at(&mut buf,36864)'), 'E76'
    yield WHOLE.replace('a[idx]==7,', 'a[0]==7,'), 'E72'
    yield WHOLE.replace('buf[i]==7', 'buf[i]==7&&buf[1]==old(buf[1])'), 'E72'
    yield REQUIRE.replace('w[0]=7', 'w[0]=19'), 'E76'
    yield REQUIRE.replace('return grab(&buf,i);', 'return grab(&buf,0);'), 'E76'
    yield BRANCH.replace('out[0]=12', 'out[0]=9'), 'E72'
    yield EPOCHS.replace('x==0=>unwritten(a),', ''), 'E72'
    yield EPOCHS.replace('let z=op(&mut a,3);', 'let z=op(&mut a,0);'), 'E72'
    yield CHAIN.replace('b[7]=11', 'b[6]=11'), 'E72'
    yield CHAIN.replace('i<=4032', 'i<4096'), 'E72'
    yield AGREE.replace('x==y', 'x!=y'), 'E72'
    yield 'record R{x:u32;}proc f(a:loan buffer<R>)->u32 uses[]{return 0;}', 'E04'
    yield 'proc f(data:loan buffer<u64,268435456>)->u64 uses[read(data)]{return data[0];}', 'E04'
    yield 'proc f(data:own buffer<u32,128>)->u32 uses[]{drop data;return 0;}', 'OK'
    yield 'proc f(data:own buffer<u32,128>)->u32 uses[]{return 0;}', 'E96'
    yield (
        'fn first(t:loan view<u32,32>)->u32 uses[read(t)]=t[0];proc f(b:loan buffer<u32,32>)->u32 uses[read(b)]{return first(&b);}',
        'E77',
    )
    for n, status in ((524287, 'OK'), (524288, 'E04')):
        yield (
            (
                'struct Page layout(size=4096,align=64){tail:u32 at 4092;}'
                f'proc read_tail(p:loan buffer<Page,{n}>)->u32 uses[read(p)] {{return p[0].tail;}}'
            ),
            status,
        )


class BufferTests(unittest.TestCase):
    def test_decisions(self):
        for i, (src, status) in enumerate(cases()):
            with self.subTest(case=i):
                try:
                    compile_source(src)
                except AidError as ex:
                    self.assertEqual(ex.code, status, ex)
                else:
                    self.assertEqual(status, 'OK', src)

    def test_no_dense_memory_or_quantifiers(self):
        sizes = []
        for n in (64, 36864, 65536, 2**20, 2**29 - 1):
            m, proofs = compile_with_proofs(READ.replace('36864', str(n)))
            query = proofs[0].query
            self.assertNotIn('forall', query)
            self.assertNotIn('Array', query)
            self.assertIn('QF_BV', query)
            self.assertLessEqual(query.count('declare-const buf'), 2)
            sizes.append(len(query))
            self.assertIn('getelementptr i32', m.ir)
        self.assertLess(max(sizes) - min(sizes), 128)

    def test_buffer_abi_and_physical_extent(self):
        m = compile_source(PIXELS)
        abi = describe(m)
        self.assertEqual(abi['version'], 6)
        image = abi['procedures'][0]['arguments'][0]
        self.assertEqual((image['bytes'], image['count'], image['writable']), (147456, 36864, True))
        self.assertEqual(abi['procedures'][0]['parameters'][0]['kind'], 'buffer')
        compare(compile_source(PIXELS, 'wasm32'), interface(m))
        abi['version'] = 5
        with self.assertRaises(ValueError):
            compare(m, json.dumps(abi))
        proc = m.procs['replace_then_read']
        (name, ty), *other = proc.params
        with self.assertRaises(InvalidGraph):
            verify_graph(
                replace(proc, params=((name, replace(ty, size=2**29)), *other)),
                m.graphs['replace_then_read'],
                m.target,
            )

    def test_replay_wrong_page_in_both_precisions(self):
        for width in ('f32', 'f64'):
            mutant = WRONG_PAGE.replace('f32', width)
            with group_claims(8), self.assertRaises(AidError) as err:
                compile_source(mutant)
            failure = err.exception
            self.assertEqual(failure.code, 'E72')
            inputs = failure.counterexample['inputs']
            self.assertEqual(inputs['bin'], '511')
            self.assertIn('spectrum[447].re', inputs)
            self.assertIn('spectrum[511].re', inputs)
            first, second = mutant.split('    ensures [')
            changed = compile_source(first + '    {' + second.split('] {', 1)[1])
            data = [dict(re=i, im=-i) for i in range(512)]
            for module, n in ((compile_source(PAGE.replace('f32', width)), 511), (changed, 447)):
                result = run(module, 'fetch_bin', [data, 511, dict(re=0, im=0)])
                self.assertEqual(result['objects']['out'], dict(re=n, im=-n))
                self.assertEqual(result['events'][0], ['read', 'spectrum', n, 're'])
            args = arguments(changed.procs['fetch_bin'], inputs, {})
            self.assertEqual(
                confirm_violation(mutant, changed, 'fetch_bin', failure, args)['logic'], 'QF_FPBV'
            )
            args[0][447]['re'] = args[0][511]['re']
            with self.assertRaises(Inconclusive):
                confirm_violation(mutant, changed, 'fetch_bin', failure, args)

    def test_definitions_and_missing_guarantees(self):
        with self.assertRaises(AidError) as err:
            compile_source(READ.replace('i<36864 => ', ''))
        self.assertEqual(err.exception.counterexample['cause'], 'undefined')
        with self.assertRaises(AidError) as err:
            compile_source(WHOLE.replace('a[idx]==7,', ''))
        self.assertTrue(err.exception.counterexample['modular'])
        with self.assertRaises(AidError) as err:
            compile_source(REQUIRE.replace('w[0]=7', 'w[0]=19'))
        witness = err.exception.counterexample
        self.assertEqual(witness['arguments'][f'a[{witness["inputs"]["i"]}]'], '19')

    def test_probe_aliases_written_index(self):
        data = list(range(36864))
        module = compile_source(PIXELS)
        for i, j in [(0, 0), (1, 4), (36863, 36863), (0, 36863), (36864, 42), (42, 2**64 - 1)]:
            answer = run(module, 'replace_then_read', [data, i, 77, j])
            if i >= 36864 or j >= 36864:
                self.assertEqual(answer['result'], 0)
                self.assertFalse(answer['events'])
            else:
                self.assertEqual(answer['result'], 77 if i == j else j)
                self.assertEqual(
                    answer['events'],
                    [
                        ['store', 'image', i],
                        ['drop', 'selected'],
                        ['read', 'image', j],
                    ],
                )
            self.assertEqual(data[0], 0)

    def test_no_dense_fallback_in_independent_mode(self):
        self.assertEqual(independent(READ, secret=['i'])['status'], 'UNKNOWN')

    def test_summary_without_contents_forgets_only_its_destination(self):
        _, summaries = compile_with_proofs(SPAN)
        p = summaries[-1]
        self.assertNotIn('c1_out', p.query)
        self.assertLess(len(p.query), 8000)
        with self.assertRaises(AidError) as err:
            compile_source(SPAN.replace('k>=i+32', 'k>=i+31'))
        self.assertEqual(err.exception.code, 'E72')
        witness = err.exception.counterexample
        self.assertTrue(witness['modular'])
        self.assertEqual(int(witness['inputs']['k']), int(witness['inputs']['i']) + 31)

    def test_structural_budget_never_accepts_an_incomplete_formula(self):
        stores = ''.join(f'let v{i}=data[{i}];' for i in range(730))
        src = (
            'proc f(data:loan buffer<u32,8192>)->u32 uses[read(data)] ensures[result==0]{'
            + stores
            + 'return 0;}'
        )
        with self.assertRaises(AidError) as err:
            compile_source(src)
        self.assertEqual(err.exception.code, 'E81')
