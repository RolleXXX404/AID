"""A displaced prefix is only valid for a single, immutable origin proved on every store."""

from dataclasses import replace
from pathlib import Path
import unittest

from bufferproof import Prefix, walk_footprints
from check import compile_source, compile_with_proofs
from flow import Compute, Ref, Store
from flowcheck import verify_graph, InvalidGraph
from model import run
from postcheck import group_claims
from syntax import AidError

EXAMPLE = Path(__file__).resolve().parents[1] / 'examples/systems/shifted_prefix.aid'
BAND = EXAMPLE.read_text('ascii')
LET = 'let address = base + i;'
ADD = 'data[address] +%= delta;'
UNIT = LET + '\n        ' + ADD
PIN = """proc keep(a:edit buffer<u32,32>, base:u32, choose:u32)->u32
uses [read(a),write(a)] ensures [a[0]==old(a[0]),a[31]==old(a[31])] {
    guard base > 0 else return 1;
    guard base <= 23 else return 1;
    for i in 0..8 invariant [i<=8] {
        let w = base + i;
        a[w] = 9;
    }
    return 0;
}"""
ACTION = 'let w = base + i;\n        a[w] = 9;'
BRANCH = 'if choose==0 {let w=base+i;a[w]=9;} else {let w=i+base;a[w]=11;}'
OPAQUE = """internal proc poke(a:edit buffer<u32,32>)->u32 uses[write(a)] {
    a[0]=77; return 0;
}
"""
NESTED = 'let w=base+i; for h in 0..2 invariant[h<=2] {a[w]=h;}'
FIXED = 'let w=3+i; a[w]=3;'
MIXED = 'let w=base+i; a[w]=3; let next=i+1; a[next]=5;'


def cases():
    yield BAND.replace(LET, 'let address = i + base;'), 'OK'
    yield BAND.replace(UNIT, f'if delta==1 {{{UNIT}}} else {{{UNIT}}}'), 'OK'
    yield BAND.replace(ADD, 'data[address] +%= delta +% 1;'), 'E88'
    yield BAND.replace('j >= base+count', 'j >= base'), 'E72'
    yield BAND.replace('base <= 768 else', 'base <= 769 else'), 'E24'
    yield BAND.replace('guard base <= 768 else return 1;', ''), 'E16'
    yield BAND.replace(LET, 'let address = i;'), 'E88'
    yield BAND.replace(LET, 'let mut address = base + i; address = 0;'), 'E88'
    yield BAND.replace('return 0;', 'data[1023]=1;return 0;'), 'E72'
    yield PIN, 'OK'
    for body in [
        FIXED,
        BRANCH,
        NESTED,
        'let w=base+i; if choose==1 { a[w]=4; } else { a[w]=8; }',
        'if choose==1 { let w=base+i; a[w]=2; } let w=i+base; a[w]=1;',
        'let w=base+i; a[w]=4; a[w]=7;',
        'let w=base+i; a[w]=4; if i==0 {return 1;}',
    ]:
        yield PIN.replace(ACTION, body), 'OK'
    for body in [
        MIXED,
        'let mut w=base+i; w=0; a[w]=4;',
        'let mut w=base+i; a[w]=4;',
        'let w=i; a[w]=2;',
        'let w=base+i; a[w]=2; if i==2 {a[31]=11;}',
        'if choose==1 { let w=i; a[w]=2; } let w=i+base; a[w]=1;',
        'if choose==1 { let w=base+i; a[w]=2; } else {let w=i; a[w]=1;}',
        'let w=base+i; a[w]=2; for h in 0..2 invariant[h<=2]{a[h]=1;}',
        'let w=base+i; a[w]=2; let s=slice_mut(a,0,1);s[0]=1;drop s;',
    ]:
        yield PIN.replace(ACTION, body), 'E72'
    yield OPAQUE + PIN.replace(ACTION, ACTION + ' let rc=poke(&mut a);'), 'E72'
    yield PIN.replace(ACTION, 'let w = base +% i; guard w<32 else return 1; a[w]=1;'), 'E72'
    yield PIN.replace('base > 0', 'base >= 0'), 'E72'
    yield PIN.replace(ACTION, 'let w=base+i; a[w]=9; a[31]=0;'), 'E72'
    yield PIN.replace('base <= 23', 'base <= 24'), 'E72'
    yield PIN.replace('base <= 23', 'base <= 25'), 'E24'
    for expr in ('base+i', 'i+24', 'bias+i'):
        constant = 'const bias:u32=24;' if 'bias' in expr else ''
        for j in (0, 7, 23, 24, 25, 30, 31, 32):
            probe = (
                constant
                + f"""proc preserve(a:edit buffer<u32,33>,base:u32)->u32 uses[read(a),write(a)]
                ensures[a[{j}]==old(a[{j}])] {{
                guard base==24 else return 1;
                for i in 0..8 invariant[i<=8] {{
                    let dest={expr}; a[dest]=9;
                }}
                return 0;
            }}"""
            )
            yield probe, 'E72' if 24 <= j < 32 else 'OK'
    # A binding in a nested scope must not be visible in a sibling.
    yield PIN.replace(ACTION, 'if choose==1 {let w=base+i;a[w]=2;} else {let w=0;a[w]=3;}'), 'E72'
    yield PIN.replace(ACTION, 'if choose==1 {let w:u32=0;a[w]=3;} else {let w=i+base;a[w]=2;}'), 'E72'
    yield PIN.replace(ACTION, 'let w=base+i; if choose==1 {a[w]=2;} if choose==2 {a[w]=3;}'), 'OK'
    yield PIN.replace(ACTION, 'let w=base+i; a[w]=3; let z=i+base; a[z]=9;'), 'OK'


class ShiftedPrefixTests(unittest.TestCase):
    def test_decisions(self):
        for text, expected in cases():
            with self.subTest(text=text):
                try:
                    compile_source(text)
                except AidError as ex:
                    self.assertEqual(ex.code, expected, str(ex))
                else:
                    self.assertEqual('OK', expected)

    def test_boundary_and_unchanged_neighbours(self):
        for group in (1, 8):
            with group_claims(group):
                m, (proof,) = compile_with_proofs(BAND, loops='keep')
            self.assertEqual(proof.conditions, 9)
            proc, graph = m.procs['bias_span'], m.graphs['bias_span']
            self.assertEqual(list(walk_footprints(proc, graph).values()), [{'data': Prefix('p1')}])
            data = [0xFFFF_FFFF - j for j in range(1024)]
            for base, n in [
                (0, 1),
                (0, 256),
                (768, 256),
                (767, 255),
                (768, 0),
                (769, 0),
                (1, 257),
                (0xFFFF_FFFF, 1),
                (1, 0xFFFF_FFFF),
            ]:
                out = run(m, 'bias_span', [data, base, n, 300])
                ok = base <= 768 and n <= 256
                self.assertEqual(out['result'], int(not ok))
                reference = [
                    (x + 300) & 0xFFFF_FFFF if ok and base <= j < base + n else x
                    for j, x in enumerate(data)
                ]
                self.assertEqual(out['objects']['data'], reference)

    def test_graph_rechecks_the_store_not_the_local_spelling(self):
        m = compile_source(PIN)
        proc, graph = m.procs['keep'], m.graphs['keep']
        (block,) = [b for b in graph.blocks if any(isinstance(i, Store) for i in b.instructions)]

        def change(selector, replacement):
            altered = replace(
                block, instructions=tuple(replacement(x) if selector(x) else x for x in block.instructions)
            )
            return replace(graph, blocks=tuple(altered if b is block else b for b in graph.blocks))

        def plus(x):
            return isinstance(x, Compute) and x.op == '+'

        for changed in (
            change(plus, lambda x: replace(x, args=(Ref(0, 32), x.args[1]))),
            change(lambda x: isinstance(x, Store), lambda x: replace(x, row=Ref(0, 32))),
            change(plus, lambda x: replace(x, op='+%')),
        ):
            with self.assertRaises((InvalidGraph, AidError)):
                verify_graph(proc, changed, m.target)

    def test_last_written_word_cannot_be_framed_out(self):
        wrong = PIN.replace('base <= 23', 'base <= 24')
        body = compile_source(wrong.replace('a[31]==old(a[31])', 'result<=1'))
        for group in (1, 8):
            with group_claims(group), self.assertRaises(AidError) as err:
                compile_source(wrong)
            ce = err.exception.counterexample
            self.assertEqual((err.exception.code, ce['condition'], ce['inputs']['base']), ('E72', 2, '24'))
        rows = run(body, 'keep', [[0] * 32, 24, 0])['objects']['a']
        self.assertEqual(rows, [0] * 24 + [9] * 8)

    def test_no_region_for_a_conflicting_exclusive_call(self):
        for body in (MIXED, ACTION + ' let rc=poke(&mut a);'):
            text = OPAQUE + PIN.replace(ACTION, body).replace(
                'a[0]==old(a[0]),a[31]==old(a[31])', 'result<=1'
            )
            m = compile_source(text)
            frames = walk_footprints(m.procs['keep'], m.graphs['keep'])
            self.assertEqual(list(frames.values()), [{'a': None}])
