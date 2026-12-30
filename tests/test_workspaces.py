"""Grouped memory has one ABI argument, disjoint cells and no additional authority."""

from copy import deepcopy
from dataclasses import replace
import json
from pathlib import Path
import unittest

from abi import describe, interface
from abi_peer import compare
from check import compile_source, compile_with_proofs
from flow import Compute
from flowcheck import verify_graph, InvalidGraph
from model import run
from mutation_model import arguments
from mutation_sites import Body
from postcheck import group_claims
from semantic_verify import analyze, replay
from syntax import AidError

WORK = (Path(__file__).resolve().parents[1] / 'examples/systems/workspace.aid').read_text('ascii')
W = 'workspace W {src: loan buffer<u32,4>; dst: buffer<u32,4>;}'
PICK = (
    W
    + """
proc pick(w: edit W)->u32 uses[read(w),write(w)]
    ensures [result==w.src[1],w.dst[2]==w.src[1]] {
    w.dst[2]=w . src[1];
    return w.dst[2];
}"""
)
COPY = """internal proc copy(a:loan buffer<u32,4>, b:edit buffer<u32,4>)->u32
    uses[read(a),read(b),write(b)] ensures[result==0,b[0]==a[0]] {
    b[0]=a[0];return 0;
}"""
FROM_GROUP = (
    W
    + COPY
    + """
proc apply(w:edit W)->u32 uses[read(w.src),read(w.dst),write(w.dst)]
    ensures[result==0,w.dst[0]==w.src[0]] {
    return copy(&w.src,&mut w.dst);
}"""
)
TWICE = (
    W
    + """
internal proc bump(w:edit W)->u32 uses[read(w),write(w)]
    ensures[w.dst[0]==old(w.dst[0])+%1,result==0] {
    w.dst[0]+%=1; return 0;
}
internal proc twice(w:edit W)->u32 uses[read(w),write(w)]
    ensures[w.dst[0]==old(w.dst[0])+%2,result==0] {
    let a=bump(&mut w);
    return bump(&mut w);
}
proc apply(v:edit W)->u32 uses[read(v),write(v)]
    ensures[v.dst[0]==old(v.dst[0])+%2,result==0] {return twice(&mut v);}"""
)
DUAL = (
    W
    + """
fn peek(w:loan W)->u32 uses[read(w)]
    ensures[result==w.dst[1]] = w.dst[1];
proc issue(n:u32,left:loan W, right:edit W,wide:u64)->u32
    uses[read(left),read(right),write(right)]
    ensures[result==left.dst[1],right.dst[0]==n] {
    right.dst[0]=n;
    return peek(&left);
}"""
)
SLICE = (
    W
    + """
proc window(w:edit W,n:u32)->u32 uses[read(w),write(w)]
    ensures [result!=0=>unwritten(w), result==0=>w.dst[n]==w.src[n]]{
    let a=slice(w.src,n,1) else return 1;
    let b=slice_mut(w.dst,n,1) else return 1;
    b[0]=a[0];return 0;
}"""
)
DEF = """workspace Work{x:buffer<u32,3>;y:buffer<u32,3>;}
proc clear(w:edit Work)->u32 uses[read(w),write(w)] ensures[!unwritten(w)]{
    w.x[1]=0;return 0;
}"""
FP = """use f32 as Real;
record Complex{re:Real;im:Real;}
workspace Stage{data:buffer<Complex,8>; scratch:buffer<Real,8>;}
proc negate(w:edit Stage)->u32 uses[fp,read(w),write(w)] {
    for k in 0..8 {
        w.scratch[k]=w.data[k].im;
        w.data[k].im=-w.scratch[k];
    }
    return 0;
}"""
MOD = 'module table {pub ' + W + ' pub proc peek(v:loan W)->u32 uses[read(v)]{return v.src[0];}}'
FIXED = """struct Word layout(size=32,align=16){value:u32 at 4; id:u64 at 16;}
workspace W { pre: loan buffer<u32,1>; cells: buffer<Word,2>; tail:buffer<u32,1>; }
proc store_last(w:edit W)->u32 uses[read(w),write(w)] ensures[
    w.cells[1].value==w.pre[0], unwritten(w.tail), w.cells[1].id==old(w.cells[1].id)
]{w.cells[1].value=w.pre[0];return 0;}"""
CHUNKS = (
    W
    + """
proc fill(w:edit W)->u32 uses[read(w),write(w)] {
    for pair in chunks_mut(w.dst,2) { pair[0]=w.src[1]; pair[1]=7; }
    return 0;
}"""
)
FIELDS = (
    W
    + """
proc f(w:edit W)->u32 uses[read(w),write(w)]{
    loan w.src as a {edit w.dst as b {b[0]=a[3];}}
    return w.dst[0];
}"""
)
INVALID_CALL = (
    W
    + COPY
    + """
proc bad(w:edit W)->u32 uses[read(w),write(w)]{
    let part=slice_mut(w.dst,0,1);
    return copy(&w.src,&mut w.dst);
}"""
)


def aligned(n):
    return f"""struct Aligned layout(size={n}, align={n}) {{value:u32 at 0;}}
    workspace Table {{ a:buffer<u32,1>; b:buffer<Aligned,3>; c:buffer<u32,2>; }}
    proc run(w:edit Table)->u32 uses[read(w),write(w)] {{
        w.b[2].value=w.a[0]; w.c[1]=7;
        return w.b[2].value;
    }}"""


def cases():
    for alignment in (4, 8, 16, 32, 64):
        yield aligned(alignment), 'OK'
    for text in [
        WORK,
        FIXED,
        CHUNKS,
        FIELDS,
        PICK,
        FROM_GROUP,
        TWICE,
        DUAL,
        SLICE,
        DEF,
        FP,
        FP.replace('f32', 'f64'),
        MOD,
        'proc workspace(workspace:u32)->u32 uses[]{return workspace;}',
        'workspace W {a: buffer<u32,536870911>;}proc size(w:loan W)->u32 uses[read(w)]{return w.a[0];}',
        'workspace W {x:buffer<u32,1>;}proc f(w:edit W)->u32 uses[write(w)]{w.x[0]=3;return 0;}',
        MOD + ' use table::W as Alias; proc first(w:loan Alias)->u32 uses[read(w)]{return w.dst[0];}',
    ]:
        yield text, 'OK'
    for mode in ('', 'own '):
        yield PICK.replace('w: edit W', 'w: ' + mode + 'W'), 'E94'
    for before, after, code in [
        ('src: loan buffer<u32,4>; dst: buffer<u32,4>;', '', 'E04'),
        ('dst: buffer', 'src: buffer', 'E11'),
        ('src: loan', '_: loan', 'E11'),
        ('dst: buffer<u32,4>', 'dst: buffer<u32,0>', 'E04'),
        ('dst: buffer<u32,4>', 'dst: buffer<u32,536870911>', 'E04'),
        ('dst: buffer<u32,4>', 'dst: view<u32,4>', 'E04'),
        ('dst: buffer<u32,4>', 'dst: W', 'E04'),
        ('dst: buffer<u32,4>', 'dst: signal<u32>', 'E04'),
        ('dst: buffer<u32,4>', 'dst: own buffer<u32,4>', 'E04'),
        ('dst: buffer', 'dst: loan buffer', 'E94'),
        ('w: edit W', 'w: loan W', 'E94'),
        ('write(w)', 'write(w.src)', 'E98'),
        ('read(w)', 'read(w),read(w.dst)', 'E23'),
        ('w.dst[2]=w', 'w.src[2]=w', 'E98'),
        ('w . src[1]', 'w . missing[1]', 'E51'),
        ('w . src[1]', 'w.src[4]', 'E24'),
        ('w . src[1]', 'w.src[2]', 'E72'),
        ('read(w),', '', 'E21'),
        ('w.dst[2]=w', 'let w=2; w.dst[2]=w', 'E11'),
        ('w.dst[2]=w', 'let x=slice_mut(w.src,0,1);w.dst[2]=w', 'E95'),
    ]:
        yield PICK.replace(before, after), code
    yield DEF.replace('w.x[1]=0;', ''), 'E72'
    yield DEF.replace('w.x[1]', 'w.x:1]'), 'E02'
    yield DEF.replace('w.x[1]', 'w.x+1]'), 'E02'
    yield DEF.replace('!unwritten(w)', 'unwritten(w)'), 'E72'
    yield FROM_GROUP.replace('copy(&w.src,&mut w.dst)', 'copy(&w.dst,&mut w.dst)'), 'E95'
    yield INVALID_CALL, 'E95'
    yield WORK.replace('delta <= 7 else', 'delta <= 8 else'), 'E76'
    yield TWICE.replace('return twice(&mut v)', 'return twice(&v)'), 'E77'
    yield TWICE.replace('return twice(&mut v)', 'return twice(&v.src,&mut v.dst)'), 'E77'
    yield (
        TWICE.replace(W, W + W.replace('workspace W', 'workspace V')).replace('v:edit W', 'v:edit V'),
        'E77',
    )
    yield TWICE.replace('return twice(&mut v);', 'drop v.dst; return twice(&mut v);'), 'E96'
    yield TWICE.replace('return twice(&mut v);', 'let s=slice_mut(v.dst,0,1);return twice(&mut v);'), 'E95'
    yield TWICE.replace('return twice(&mut v);', 'return twice(&mut v.dst);'), 'E77'
    yield TWICE.replace('old(v.dst[0])+%2', 'old(v.dst[0])+%3'), 'E72'
    yield DUAL.replace('peek(&left)', 'peek(&mut left)'), 'E77'
    yield DUAL.replace('peek(&left)', 'peek(&right)'), 'E72'
    yield MOD.replace('pub workspace', 'workspace'), 'E86'
    yield (
        MOD.replace('pub workspace', 'workspace').replace(
            'pub proc peek(v:loan W)->u32 uses[read(v)]{return v.src[0];}', ''
        )
        + ' use table::W;',
        'E86',
    )
    yield (
        'module inner{record R{v:u32;} pub workspace Public{x:buffer<R,4>;} pub proc f()->u32 uses[]{return 0;}}',
        'E86',
    )
    yield CHUNKS.replace('pair[1]=7;', 'w.dst[1]=7;'), 'E95'
    yield FIELDS.replace('b[0]=a[3]', 'w.dst[0]=a[3]'), 'E95'
    yield FIXED.replace('return 0;', 'w.tail[0]=0;return 0;'), 'E72'
    yield FP.replace('uses[fp,', 'uses['), 'E18'
    yield 'workspace W {a:buffer<u64,1>; b:buffer<u32,536870909>;}proc f()->u32 uses[]{return 0;}', 'E04'
    for count in (1, 2, 63, 64, 65):
        fields = ''.join(f'x{i}:buffer<u32,1>;' for i in range(count))
        yield (
            'workspace W{' + fields + '}proc read_one(w:loan W)->u32 uses[read(w)]{return w.x0[0];}',
            ('OK' if count <= 64 else 'E04'),
        )


def data():
    return dict(
        src=list(range(17)),
        tags=[100, 200, 300],
        rows=[dict(index=5, stamp=9) for _ in range(16)],
        dst=[0] * 16,
    )


class WorkspaceTests(unittest.TestCase):
    def test_precondition_at_the_group_call(self):
        broken = WORK.replace('delta <= 7 else', 'delta <= 8 else')
        for size in (1, 8):
            with group_claims(size), self.assertRaises(AidError) as err:
                compile_source(broken)
            self.assertEqual(err.exception.code, 'E76')
            self.assertEqual(err.exception.counterexample['inputs']['delta'], '8')

    def test_decisions(self):
        for src, want in cases():
            with self.subTest(src=src):
                try:
                    compile_source(src)
                except AidError as ex:
                    self.assertEqual(ex.code, want, str(ex))
                else:
                    self.assertEqual('OK', want)

    def test_projection_and_replay(self):
        m, proofs = compile_with_proofs(WORK, loops='keep')
        self.assertEqual(len(proofs), 2)
        for iteration, delta, result in [(0, 3, 0), (999, 7, 0), (1000, 7, 1), (999, 8, 2), (1000, 8, 1)]:
            init = [dict(iteration=iteration, marker=2), data(), delta]
            original = deepcopy(init)
            out = run(m, 'advance', init)
            self.assertEqual(out['result'], result)
            self.assertEqual(init, original)
            expected = deepcopy(original)
            if result == 0:
                expected[0].update(iteration=iteration + 1, marker=100)
                expected[1]['rows'] = [dict(index=i, stamp=200) for i in range(16)]
                expected[1]['dst'] = [i + delta + 1 for i in range(16)]
            else:
                self.assertFalse(any(e[0] == 'store' for e in out['events']))
            self.assertEqual(out['objects'], dict(state=expected[0], work=expected[1]))
        self.assertIn('define i32 @advance(ptr %p0, ptr %p1, i32 %p5)', m.ir)
        self.assertEqual(m.ir.count('getelementptr i8, ptr %p1, i32 352'), 1)
        self.assertNotIn('alloca', m.ir)
        with self.assertRaises(ValueError):
            run(m, 'advance', [init[0], dict(), 1])
        with self.assertRaises(ValueError):
            run(m, 'advance', [init[0], *init[1].values(), 1])

    def test_distinct_ownership_and_whole_borrow(self):
        raw = dict(src=[1, 2, 3, 4], dst=[0, 1, 2, 3])
        self.assertEqual(run(compile_source(TWICE), 'apply', [raw])['objects']['v']['dst'][0], 2)
        alias = deepcopy(raw)
        alias['dst'] = alias['src']
        with self.assertRaisesRegex(ValueError, 'aliases'):
            run(compile_source(TWICE), 'apply', [alias])
        with self.assertRaisesRegex(ValueError, 'aliases'):
            run(compile_source(DUAL), 'issue', [1, raw, raw, 2])
        for n in (0, 3, 4):
            got = run(compile_source(SLICE), 'window', [raw, n])
            self.assertEqual(got['result'], int(n >= 4))
            if n < 4:
                self.assertEqual(got['objects']['w']['dst'][n], raw['src'][n])

    def test_abi_is_nominal_and_preserves_old_versions(self):
        module = compile_source(WORK)
        report = describe(module)
        self.assertEqual(report['version'], 7)
        (layout,) = report['workspaces']
        self.assertEqual((layout['bytes'], layout['alignment']), (416, 8))
        self.assertEqual([x['offset'] for x in layout['fields']], [0, 72, 96, 352])
        (proc,) = report['procedures']
        self.assertEqual([a['source'] for a in proc['arguments']], ['state', 'work', 'delta'])
        compare(module, interface(compile_source(WORK, 'wasm32')))
        for corrupt in ('offset', 'count', 'access'):
            wrong = deepcopy(report)
            wrong['workspaces'][0]['fields'][1][corrupt] = False
            with self.assertRaisesRegex(ValueError, 'mismatch'):
                compare(module, json.dumps(wrong))
        self.assertEqual(
            describe(compile_source('proc f(a:loan buffer<u32,1>)->u32 uses[]{return 0;}'))['version'], 6
        )

    def test_padding_and_build_provenance(self):
        for n in (4, 8, 16, 32, 64):
            block = compile_source(aligned(n))
            self.assertIn(f'%p1 = getelementptr i8, ptr %p0, i32 {n}', block.ir)
            self.assertIn(f'%p2 = getelementptr i8, ptr %p0, i32 {4 * n}', block.ir)
            self.assertEqual(describe(block)['workspaces'][0]['alignment'], n)
            self.assertIn('load i32,', block.ir)
        m = compile_source(FIXED)
        (layout,) = describe(m)['workspaces']
        self.assertEqual((layout['bytes'], layout['alignment']), (96, 16))
        self.assertEqual([x['offset'] for x in layout['fields']], [0, 16, 80])
        self.assertIn('offsetof(Aid_W, tail) == 80', interface(m, 'c'))
        self.assertIn('offset_of!(Aid_W, tail) == 80', interface(m, 'rust'))
        m.workspaces.clear()
        with self.assertRaisesRegex(ValueError, 'workspaces'):
            m.for_build(FIXED.encode())
        unused = compile_source('workspace W{a:buffer<u64,1>;}proc f()->u32 uses[]{return 0;}')
        compare(unused, interface(unused))

    def test_local_aliases_and_chunk_segments(self):
        value = dict(src=[1, 2, 3, 4], dst=[0] * 4)
        for text, expected in [(FIELDS, [4, 0, 0, 0]), (CHUNKS, [2, 7, 2, 7])]:
            m = compile_source(text, loops='keep')
            self.assertEqual(run(m, next(iter(m.exports)), [value])['objects']['w']['dst'], expected)
            self.assertNotIn('alloca', m.ir)

    def test_graph_rechecks_layout_and_borrow_origins(self):
        m = compile_source(DEF)
        proc = m.procs['clear']
        (group,) = proc.workspaces
        layout = group.layout
        first, second = layout.fields
        for bad in (
            replace(group, mode='loan'),
            replace(group, first=1),
            replace(group, first=False),
            replace(group, layout=replace(layout, fields=(first, replace(second, offset=0)))),
            replace(group, layout=replace(layout, fields=(first, replace(second, offset=12.0)))),
            replace(group, layout=replace(layout, alignment=8)),
            replace(group, layout=replace(layout, size=20)),
        ):
            with self.assertRaises(InvalidGraph):
                verify_graph(replace(proc, workspaces=(bad,)), m.graphs['clear'], m.target)
        dual = compile_source(DUAL)
        peek = verify_graph(dual.procs['peek'], dual.graphs['peek'], dual.target)
        graph = dual.graphs['issue']

        def forge(inst):
            if not isinstance(inst, Compute) or inst.op != 'call':
                return inst
            a, b = inst.args
            return replace(
                inst, args=(a, replace(b, token=replace(b.token, s='right.dst'), resource='right.dst'))
            )

        blocks = tuple(replace(b, instructions=tuple(map(forge, b.instructions))) for b in graph.blocks)
        with self.assertRaisesRegex(InvalidGraph, 'mixed origins'):
            verify_graph(dual.procs['issue'], replace(graph, blocks=blocks), dual.target, {'peek': peek})

    def test_mutation_counterexample_keeps_aggregate_shape(self):
        m = compile_source(PICK)
        args = arguments(m.procs['pick'], {'w.src[1]': 5}, {})
        self.assertEqual(args, [dict(src=[0, 5, 0, 0], dst=[0] * 4)])
        body = Body(PICK, m, 'pick')
        self.assertTrue(any('w.dst[2]=w.dst[1]' in body.apply(c) for c in body.generate(['source'])))
        report = analyze(PICK, operators=['index'])
        self.assertGreater(report['counts']['contract_rejected'], 0)
        for case in report['mutations']:
            if case['classification'] == 'contract_rejected':
                self.assertTrue(replay(report, case['id'])['verified'])
