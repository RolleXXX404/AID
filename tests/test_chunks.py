"""Counted traversal, modular call checks, write footprints and early exits."""

from dataclasses import replace
from pathlib import Path
import unittest

from abi import describe
from bundle import generate
from check import compile_source, compile_with_proofs
from flow import Jump, Walk, Repeat, Ref
from flowcheck import InvalidGraph, verify_graph
from model import run
from mutation_model import Inconclusive, ReplayObligations
from postcheck import group_claims
from syntax import AidError

EXAMPLES = Path(__file__).resolve().parents[1] / 'examples'
IMAGE = (EXAMPLES / 'arithmetic/chunks.aid').read_text('ascii')
PAGES = (EXAMPLES / 'systems/chunks.aid').read_text('ascii')
STEPS = """fn accept(k:u32)->u32 requires [k < 576] ensures [result==0] = 0;
proc scan(data:loan buffer<u32,36864>)->u32 uses[read(data)]
    ensures[result==0] {
    for k, part in chunks(data,64) {
        let rc = accept(k);
        guard rc == 0 else return 1;
    }
    return 0;
}"""
INTERRUPT = """proc paint(data:edit buffer<u32,12>, stop:u32, probe:u64)->u32 uses[read(data),write(data)]
    ensures[result<3 && probe>=8 && probe<12 => data[probe]==old(data[probe]),
            result==0=>unwritten(data),
            result==3=>data[11]==7 && !unwritten(data)] {
    for k, part in chunks_mut(data,4) {
        guard k!=stop else return k;
        part[3]=7;
    }
    return 3;
}"""
SUM = """proc count(a:loan buffer<u32,16>)->u32 uses[read(a)]{
    let mut x:u32=0;
    for k, part in chunks(a,2) { x=x+%part[0]; }
    return x;
}"""
NESTED = """proc count(a:loan buffer<u32,16>)->u32 uses[read(a)]{
    let mut x:u32=0;
    for i, row in chunks(a,4) {
        for j, col in chunks(a,8) { x = (x*%9) +% row[j] +% col[i]; }
    }
    return x;
}"""
MIXED = """proc count(a:edit buffer<u32,12>)->u32 uses[read(a),write(a)]{
    let mut x:u32=0;
    for i in 0..4 {
        for k, b in chunks_mut(a,3) {
            b[0] = x;
            x = x +% b[1] +% k +% i;
        }
    }
    return x;
}"""
BORROW = """proc mutate(a:edit buffer<u32,64>, b:edit view<u32,1>)->u32 uses[read(a),write(a),read(b),write(b)]
    ensures[b[0]==old(b[0]),unwritten(b)] {
    for k, block in chunks_mut(a,8) { block[7]=b[0]+%k; }
    return 0;
}"""
INTERNAL = """internal proc put(t:edit view<u32,4>, x:u32)->u32 uses[write(t)]
    ensures[result==0,!unwritten(t)] {
        t[3]=x;
        return 0;
    }
"""
RECORD = """record Pair{ tag:u32; value:u64; }
proc tag(a:edit buffer<Pair,48>,stop:u32)->u32 uses[read(a),write(a)]
    ensures[result==0=>a[47].tag==15,result!=0=>a[47].tag==old(a[47].tag)] {
    for n, b in chunks_mut(a,3) {
        guard n!=stop else return 1;
        b[2].tag=n;
    }
    return 0;
}"""


def levels(n):
    inner = ''.join(f'for p{k} in chunks(data,1){{' for k in range(n))
    return 'proc f(data:loan buffer<u32,2>)->u32 uses[read(data)]{' + inner + '}' * n + 'return 0;}'


def cases():
    for src in [IMAGE, IMAGE.replace('f32', 'f64'), SUM, NESTED, MIXED, STEPS, INTERRUPT, BORROW, RECORD]:
        yield src, 'OK'
    for k in (0, 1, 7, 253, 511, 574, 575):
        yield STEPS.replace('k < 576', f'k != {k}'), 'E76'
        yield STEPS.replace('let rc', f'guard k!={k} else return 1; let rc'), 'E72'
    yield STEPS.replace('k < 576', 'k < 575'), 'E76'
    yield STEPS.replace('36864', '4194304').replace('k < 576', 'k < 65536'), 'OK'
    yield (
        STEPS.replace('36864', '4194304')
        .replace('k < 576', 'k < 65536')
        .replace('let rc', 'let second=accept(k);let rc'),
        'E79',
    )
    yield levels(8), 'OK'
    yield levels(9), 'E81'
    for n, code in [(4095, 'OK'), (4096, 'E81'), (65536, 'E81')]:
        yield (
            NESTED.replace('u32,16', f'u32,{n}')
            .replace('chunks(a,4)', 'chunks(a,1)')
            .replace('chunks(a,8)', 'chunks(a,1)')
            .replace('row[j]', 'row[0]')
            .replace('col[i]', 'col[0]'),
            code,
        )
    for n, code in [(1, 'OK'), (64, 'OK'), (256, 'OK'), (65536, 'OK'), (65537, 'E80')]:
        yield SUM.replace('u32,16', f'u32,{n}').replace('chunks(a,2)', 'chunks(a,1)'), code
    for old, new, code in [
        ('chunks(a,2)', 'chunks(a,0)', 'E04'),
        ('chunks(a,2)', 'chunks(a,3)', 'E80'),
        ('chunks(a,2)', 'chunks(a,17)', 'E04'),
        ('chunks(a,2)', 'chunks(a,x)', 'E04'),
        ('chunks(a,2)', 'chunks_mut(a,2)', 'E95'),
        ('chunks(a,2)', 'chunks(0,2)', 'E77'),
        ('chunks(a,2)', 'chunks(a,2,4)', 'E02'),
        ('chunks(a,2)', 'parts(a,2)', 'E80'),
        ('loan buffer', 'loan view', 'E94'),
        ('x=x+%part[0];', 'x=x+1;', 'E16'),
        ('x=x+%part[0];', 'return 0;', 'E80'),
        ('x=x+%part[0];', 'k=2;', 'E82'),
        ('x=x+%part[0];', 'part[0]=1;', 'E98'),
        ('x=x+%part[0];', 'let part=0;', 'E11'),
        ('part[0]', 'part[2]', 'E24'),
        ('return x;', 'return part[0];', 'E94'),
        ('return x;', 'return k;', 'E13'),
        ('k, part', 'x, part', 'E11'),
        ('k, part', 'k, k', 'E11'),
        ('read(a)', '', 'E21'),
    ]:
        yield SUM.replace(old, new), code
    yield 'const SIZE:u64=2;' + SUM.replace('chunks(a,2)', 'chunks(a,SIZE)'), 'OK'
    yield 'module hw {pub const WIDTH:u32=2;}' + SUM.replace('chunks(a,2)', 'chunks(a,hw::WIDTH)'), 'OK'
    yield SUM.replace('count(a:', 'count(s:signal<u32>,a:').replace('read(a)', 'read(a),acquire(s)'), 'E80'
    yield (
        SUM.replace('count(a:', 'count(other:own view<u32,1>,a:')
        .replace('read(a)', 'read(a),read(other)')
        .replace('x=x+%part[0];', 'drop other;')
        .replace('return x;', 'return 0;'),
        'E95',
    )
    yield 'proc chunks(x:u32)->u32 uses[]{let chunks_mut=x;return chunks_mut;}', 'OK'
    yield IMAGE.replace('36864', '36865'), 'E80'
    yield (
        IMAGE.replace('chunks_mut(data, 64)', 'chunks_mut(data, 32)'),
        'E77',
    )
    yield IMAGE.replace('chunks_mut', 'chunks'), 'E77'
    yield IMAGE.replace('let status', 'let value=data[0];let status'), 'E95'
    yield IMAGE.replace('let status', 'let d=slice_mut(data,0,1);let status'), 'E95'
    yield INTERRUPT.replace('part[3]=7;', 'part[3]=7;drop part;data[11]=7;'), 'E72'
    yield INTERRUPT.replace('part[3]=7;', 'part[3]=6;'), 'E72'
    yield (
        INTERRUPT.replace('part[3]=7;', 'part[3]=7;drop part;let last=slice_mut(data,11,1);last[0]=7;'),
        'E72',
    )
    yield (
        INTERNAL + INTERRUPT.replace('part[3]=7;', 'let rc=put(part,7);').replace('data[11]==7 && ', ''),
        'OK',
    )
    yield (
        INTERNAL
        + INTERRUPT.replace(
            'part[3]=7;', 'drop part;let last=slice_mut(data,8,4);let rc=put(last,7);'
        ).replace('data[11]==7 && ', ''),
        'E72',
    )
    yield BORROW.replace('block[7]=', 'b[0]=1;block[7]='), 'E72'
    yield (
        BORROW.replace('for k,', 'guard b[0]<10 else return 0;for k,').replace(
            'block[7]=b[0]+%k;', 'let x=b[0]+1;b[0]=k;'
        ),
        'E16',
    )
    yield RECORD.replace('b[2].tag=n', 'b[2].tag=14'), 'E72'


class ChunkTests(unittest.TestCase):
    def test_programs(self):
        for text, expected in cases():
            with self.subTest(src=text[:110], want=expected):
                try:
                    compile_source(text)
                except AidError as ex:
                    self.assertEqual(ex.code, expected, (str(ex), text))
                else:
                    self.assertEqual(expected, 'OK', text)

    def test_failure_after_prefix_and_wrapping_accumulator(self):
        m = compile_source(PAGES)
        original = list(range(100, 1636))
        for stop in [*range(25), 25, 2**32 - 1]:
            end = min(stop, 24) * 64
            expect = [i // 64 if i < end else x for i, x in enumerate(original)]
            trace = run(m, 'stamp', [original, stop, 1535])
            self.assertEqual(trace['result'], end // 64)
            self.assertEqual(trace['objects']['data'], expect)
            self.assertEqual(trace['events'], [['store', 'data', i] for i in range(end)])
            expect_sum = 23
            for v in expect:
                expect_sum = (expect_sum * 33 & 0xFFFFFFFF) ^ v
            answer = run(m, 'checksum', [expect, 23])
            self.assertEqual(answer['result'], expect_sum)
            self.assertEqual(answer['events'], [['read', 'data', i] for i in range(1536)])

    def test_independent_latch_checks(self):
        m = compile_source(SUM)
        p = m.procs['count']
        g = m.graphs['count']
        (head,) = [b for b in g.blocks if b.instructions and isinstance(b.instructions[0], Walk)]
        (latch,) = [b for b in g.blocks if isinstance(b.end, Repeat)]
        step = head.instructions[0]
        self.assertIs(head, latch)
        for forgery in [
            replace(step, maximum=7),
            replace(step, maximum=True),
            replace(step, predecessor='b1'),
            replace(step, result=Ref('t500', 64)),
            replace(step, count=Ref(0, 32)),
            replace(step, count=Ref(9, 32), maximum=9),
            replace(step, carried=()),
            replace(step, carried=(('x', step.carried[0][2], step.carried[0][2]),)),
        ]:
            block = replace(head, instructions=(forgery, *head.instructions[1:]))
            bad = replace(g, blocks=tuple(block if b is head else b for b in g.blocks))
            with self.assertRaises(InvalidGraph):
                verify_graph(p, bad, m.target)
        for forgery in [
            Jump(latch.end.token, latch.end.target),
            replace(latch.end, header='entry'),
            replace(latch.end, target=head.label),
            replace(latch.end, updated=()),
            replace(latch.end, updated=(Ref(0, 64),)),
        ]:
            block = replace(latch, end=forgery)
            bad = replace(g, blocks=tuple(block if b is latch else b for b in g.blocks))
            with self.assertRaises(InvalidGraph):
                verify_graph(p, bad, m.target)

    def test_one_representative_and_one_backedge(self):
        for extent in (64, 512, 36864, 4194304):
            text = IMAGE.replace('36864', str(extent))
            m, proofs = compile_with_proofs(text, loops='keep')
            p = describe(m)['procedures'][0]
            self.assertEqual(p['call_limit'], extent // 64)
            self.assertEqual(p['loops'][0]['maximum_iterations'], extent // 64)
            self.assertEqual(len(p['calls']), 1)
            self.assertEqual(proofs[-1].conditions, 2)
            self.assertLess(len(proofs[-1].query), 5000)
            self.assertEqual(m.ir.count('call i32 @aid.fn.normalize'), 1)
            self.assertEqual(m.ir.count('phi i32'), 1)
            self.assertNotIn('alloca', m.ir)
        _, report = generate(m, text.encode(), 2, False, require_loop=('process_image',))
        self.assertEqual(report['loops']['decisions'][-1]['kind'], 'chunks')
        self.assertIn('bufferproof.py', report['compiler_sha256'])

    def test_intermediate_call_is_not_masked_by_the_last_step(self):
        for group in [1, 8]:
            with self.assertRaises(AidError) as caught, group_claims(group):
                compile_source(STEPS.replace('k < 576', 'k != 17'))
            self.assertEqual(caught.exception.code, 'E76')
            self.assertEqual(caught.exception.counterexample['arguments'], {'k': '17'})
            self.assertIn('induction model', str(caught.exception))
        m = compile_source(SUM)
        with self.assertRaises(Inconclusive):
            ReplayObligations(m.procs['count'], m.graphs['count'], {})

    def test_nested_counters_and_partial_unroll(self):
        for source in (NESTED, MIXED):
            inputs = list(range(16 if source == NESTED else 12))
            for mode in ('expand', 'auto', 'keep', '2', '4'):
                module = compile_source(source, loops=mode)
                self.assertIn('phi i32', module.llvm_ir(loops=mode))
                if source == NESTED:
                    v = 0
                    for i in range(4):
                        for j in range(2):
                            v = (v * 9 + inputs[4 * i + j] + inputs[8 * j + i]) & 0xFFFFFFFF
                else:
                    v = sum(inputs[1::3]) * 4 + 48
                self.assertEqual(run(module, 'count', [inputs])['result'], v)
