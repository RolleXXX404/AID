"""Record-block loads keep both the record index and the field identity."""

from dataclasses import replace
import json
from pathlib import Path
import unittest

from abi import describe, interface
from abi_peer import compare
from check import compile_source, compile_with_proofs
from flow import Graph, Ref, render
from flowcheck import InvalidGraph, verify_graph
from model import run
from mutation_model import arguments, confirm_violation
from proof_reports import independent
from syntax import AidError
from verification.block_scale import TEXT as WIDE, WRONG as WRONG_ROW

EXAMPLE = Path(__file__).resolve().parents[1] / 'examples/systems/blocks.aid'
PAIR = 'record Pair{lo:u32;hi:u32;} '
READ = PAIR + 'proc f(a:loan view<Pair,3>,i:u32)->u32 uses[read(a)] '
BODY = '{guard i<3 else return 0;return a[i].hi;}'
BRANCH = READ + BODY
DATA = [{'lo': i, 'hi': i + 10} for i in range(3)]


def cases():
    for length in (1, 2, 6, 16, 63, 64):
        for width in (32, 64):
            start = PAIR + f'proc f(a:loan view<Pair,{length}>,i:u{width})->u32 uses[read(a)] '
            body = f'{{guard i<{length} else return 0;return a[i].lo;}}'
            yield start + body, 'OK'
            yield start + body.replace('i<', 'i<='), 'E24'
            yield start + f'{{return a[{length - 1}].hi;}}', 'OK'
            yield start + f'{{return a[{length}].hi;}}', 'E24'
    for mode in ('edit', 'own', ''):
        yield BRANCH.replace('loan', mode), 'E94'
    for length in (0, 65, 2**64 - 1):
        yield BRANCH.replace('Pair,3', f'Pair,{length}'), 'E04'
    for before, after, code in [
        ('a[i].hi', 'a.hi', 'E51'),
        ('a[i].hi', 'a[i]', 'E51'),
        ('a[i].hi', 'a[i].missing', 'E51'),
        ('a[i].hi', 'a[i==0].hi', 'E24'),
        ('a[i].hi', 'a[-1].hi', 'E55'),
        ('i:u32', 'i:int', 'E55'),
        ('read(a)', '', 'E21'),
        ('a[i].hi', 'a[0].hi + 1', 'E16'),
        ('guard i<3 else return 0;', '', 'E24'),
        ('view<Pair,3>', 'Pair', 'E51'),
        ('a:loan view<Pair,3>', 'a:loan view<Pair>', 'E51'),
        ('return a[i].hi;', 'loan a as b {return b[i].hi;}', 'OK'),
        ('return a[i].hi;', 'edit a as b {return b[i].hi;}', 'E95'),
        ('return a[i].hi;', 'return a[a[1].lo].hi;', 'E24'),
        ('return a[i].hi;', 'let x=a[1].lo; guard x<3 else return 0; return a[x].hi;', 'OK'),
    ]:
        yield BRANCH.replace(before, after), code
    yield READ + '{guard a[0].lo<3 else return 0;return a[a[0].lo].hi;}', 'OK'
    yield READ + '{guard a[0].lo<3 else return 0;return a[a[0].hi].hi;}', 'E24'
    yield READ + '{guard a[0].lo<3 else return 0;return a[a[1].lo].hi;}', 'E24'
    for prop, code in [
        ('i==1=>result==a[1].hi', 'OK'),
        ('i==1=>result==old(a[1].hi)', 'OK'),
        ('i==1=>result==a[1].lo', 'E72'),
        ('i==1=>result==a[2].hi', 'E72'),
        ('result==a[i].hi', 'E70'),
        ('result==a[3].hi', 'E24'),
        ('result==a[-1].hi', 'E24'),
        ('result==old(a[3].hi)', 'E24'),
        ('all k in 0..3 {i==k=>result==a[k].hi}', 'OK'),
    ]:
        yield READ + 'ensures[' + prop + ']' + BODY, code
    helper = 'fn get(a:loan view<Pair,3>)->u32 uses[read(a)] requires[a[2].lo<7] ensures[result==a[2].lo]=a[2].lo;'
    caller = (
        'proc f(b:loan view<Pair,3>)->u32 uses[read(b)]{guard b[2].lo<7 else return 0; return get(&b);}'
    )
    yield PAIR + helper + caller, 'OK'
    yield PAIR + helper + caller.replace('b[2].lo', 'b[0].lo'), 'E76'
    yield PAIR + helper + caller.replace('Pair,3', 'Pair,4'), 'E77'
    yield PAIR + PAIR.replace('Pair', 'Other') + helper + caller.replace('Pair,3', 'Other,3'), 'E77'
    single = 'record S{x:u32;}fn read_one(t:loan S)->u32 uses[read(t)]=t.x;'
    yield single + 'proc f(s:loan view<S,1>)->u32 uses[read(s)]{return read_one(&s);}', 'E77'
    yield (
        'record S{x:u32;}fn one(t:loan view<S,1>)->u32 uses[read(t)]=t[0].x;proc f(s:loan S)->u32 uses[read(s)]{return one(&s);}',
        'E77',
    )
    yield (
        'enum Kind:u32{A=0;B=1;}record V{k:Kind;}proc f(v:loan view<V,2>)->Kind uses[read(v)]{return v[1].k;}',
        'OK',
    )
    yield 'record V{k:int;}proc f(v:loan view<V,2>)->int uses[read(v)]{return v[1].k;}', 'OK'
    yield 'record V{k:double;}proc f(v:loan view<V,2>)->double uses[fp,read(v)]{return v[1].k;}', 'OK'
    yield 'record V{k:double;}proc f(v:loan view<V,2>)->double uses[read(v)]{return v[1].k;}', 'E18'
    yield (
        'module m{pub record V{k:u64;}pub proc f(v:loan view<V,4>)->u64 uses[read(v)]{return v[3].k;}}',
        'OK',
    )
    fields = ''.join(f'x{i}:u32;' for i in range(64))
    yield (
        'record Wide{'
        + fields
        + '}proc f(a:loan view<Wide,64>)->u32 uses[read(a)]ensures[result==a[63].x63]{return a[63].x63;}',
        'OK',
    )
    yield EXAMPLE.read_text().replace('guard active <= CAPACITY else return 1;', ''), 'E83'
    yield WIDE, 'OK'
    yield WRONG_ROW, 'E76'
    yield (
        'struct A layout(size=4096,align=64){value:u32 at 4092;}'
        'proc f(data:loan view<A,64>)->u32 uses[read(data)]{return data[63].value;}',
        'OK',
    )
    yield (
        'value class Lane(val index:u32) in 0..4;record V{lane:Lane;}'
        'proc f(v:loan view<V,2>)->u32 uses[read(v)]{return v[1].lane.index;}',
        'OK',
    )
    multi = (
        PAIR
        + """fn shared(a:loan view<Pair,3>,b:loan view<Pair,3>)->u32
        uses[read(a),read(b)] requires[a[1].lo==b[2].hi] ensures[result==a[1].lo] = a[1].lo;
        proc check(a:loan view<Pair,3>,b:loan view<Pair,3>)->u32 uses[read(a),read(b)]
        ensures[b[1].lo==a[2].hi => result==b[1].lo] {
            guard b[1].lo==a[2].hi else return 0;
            return shared(&b,&a);
        }"""
    )
    yield multi, 'OK'
    yield multi.replace('shared(&b,&a)', 'shared(&a,&b)'), 'E76'
    yield multi.replace('shared(&b,&a)', 'shared(&a,&a)'), 'E76'
    yield multi.replace('return shared(&b,&a);', 'loan b as part {return shared(&part,&a);}'), 'OK'
    yield READ + 'ensures[unwritten(a)]' + BODY, 'E70'
    yield READ + '{return a[18446744073709551615].hi;}', 'E24'
    yield READ + '{return a[4294967296].hi;}', 'E24'
    yield READ + '{let j=1;return a[j].hi;}', 'OK'


class BlockTests(unittest.TestCase):
    def test_edit_cannot_alias_any_borrowed_row(self):
        body = '->u32 uses[read(a),write(b)] ensures[result==a[0].lo] {b.lo=9;return a[0].lo;}'
        params = ['a:loan view<Pair,3>', 'b:edit Pair']
        for order in ((0, 1), (1, 0)):
            m = compile_source(PAIR + 'proc f(' + ','.join(params[i] for i in order) + ')' + body)
            for record in DATA:
                args = [DATA, record]
                with self.assertRaisesRegex(ValueError, 'aliases'):
                    run(m, 'f', [args[i] for i in order])
                args[1] = dict(record)
                self.assertEqual(run(m, 'f', [args[i] for i in order])['result'], DATA[0]['lo'])
        shared = compile_source(
            PAIR + 'proc f(a:loan view<Pair,3>,b:loan Pair)->u32 uses[read(a),read(b)]'
            '{return a[0].lo +% b.hi;}'
        )
        self.assertEqual(run(shared, 'f', [DATA, DATA[0]])['result'], DATA[0]['lo'] + DATA[0]['hi'])

    def test_loan_cannot_alias_endpoint_storage(self):
        src = (
            PAIR + 'proc f(a:loan view<Pair,1>,b:slot<Pair>)->u32 uses[read(a),publish(b) on 0]'
            '{stage b.lo=a[0].lo;stage b.hi=0;publish b->0;}'
        )
        item = dict(lo=42, hi=31)
        with self.assertRaisesRegex(ValueError, 'aliases'):
            run(compile_source(src), 'f', [[item], dict(row=item, tail=0, next=1)])

    def test_snapshot_normalization_preserves_other_inputs(self):
        m = compile_source(
            'record A{v:float;} record B{v:double;}'
            'proc f(a:loan view<A,1>,b:loan B)->double uses[fp,read(b)]{return b.v;}'
        )
        item = {'v': 1.0000000000000002}
        self.assertEqual(run(m, 'f', [[item], item])['result'], 1.0000000000000002)
        sample = compile_source(
            'proc f(s:signal<u32>,d:edit view<u32,2>)->u32 uses[acquire(s),write(d)]'
            '{let first=acquire(s);d[1]=first;return acquire(s);}'
        )
        data = [5, 7]
        result = run(sample, 'f', [{'reads': data}, data])
        self.assertEqual((result['result'], result['objects']['d'], data), (7, [5, 5], [5, 7]))

    def test_large_loan_keeps_one_exact_argument(self):
        _, proofs = compile_with_proofs(WIDE)
        q = proofs[-1].query
        self.assertEqual(q.count('(declare-const m0_'), 1)
        self.assertIn('(declare-const m0_4095 ', q)
        self.assertEqual(q.count('(define-fun arg1_'), 1)
        with self.assertRaises(AidError) as err:
            compile_source(WRONG_ROW)
        self.assertEqual(err.exception.code, 'E76')
        c = err.exception.counterexample
        self.assertEqual(c['arguments'], {'data[63].m63': c['inputs']['rows[63].m63']})
        self.assertLess(int(c['inputs']['rows[62].m63']), 10)
        self.assertGreaterEqual(int(c['inputs']['rows[63].m63']), 10)

    def test_decisions(self):
        for src, want in cases():
            with self.subTest(source=src[:210]):
                try:
                    compile_source(src)
                except AidError as ex:
                    self.assertEqual(ex.code, want, str(ex))
                else:
                    self.assertEqual(want, 'OK')

    def test_abi_and_physical_loop(self):
        text = EXAMPLE.read_text()
        m = compile_source(text, loops='keep')
        abi = describe(m)
        self.assertEqual(abi['version'], 5)
        for p in abi['procedures']:
            arg = p['arguments'][0]
            self.assertEqual(
                (arg['element'], arg['count'], arg['bytes'], arg['alignment'], arg['writable']),
                ('Sample', 6, 192, 16, False),
            )
        self.assertIn('getelementptr [32 x i8], ptr %p0, i64 %lb', m.ir)
        self.assertIn('const Aid_Sample *', interface(m, 'c'))
        self.assertIn('*const Aid_Sample', interface(m, 'rust'))
        self.assertIn('src[index:u32].reading', render(m.procs['pick'], m.graphs['pick']))
        peer = compile_source(text, 'wasm32')
        compare(peer, json.dumps(abi))
        for key in ('count', 'alignment', 'bytes'):
            damaged = describe(m)
            damaged['procedures'][0]['arguments'][0][key] += 1
            with self.assertRaises(ValueError):
                compare(peer, json.dumps(damaged))
        abi['version'] = 3
        with self.assertRaises(ValueError):
            compare(peer, json.dumps(abi))

    def test_active_prefix(self):
        src = [{'id': i, 'reading': 200 + i} for i in range(6)]
        for mode in ('expand', 'keep', 'auto', '2', '4'):
            m = compile_source(EXAMPLE.read_text(), loops=mode)
            for n in [*range(8), 2**32 - 1]:
                result = run(m, 'extract', [src, n, [91] * 6])
                count = n if n <= 6 else 0
                self.assertEqual(result['result'], int(n > 6))
                self.assertEqual(
                    result['objects']['dst'], list(range(200, 200 + count)) + [91] * (6 - count)
                )
                self.assertEqual(
                    [e for e in result['events'] if e[0] == 'read'],
                    [['read', 'src', i, 'reading'] for i in range(count)],
                )

    def test_input_shape_and_loan(self):
        m = compile_source(BRANCH)
        self.assertEqual(run(m, 'f', [DATA, 2])['result'], 12)
        for broken in (DATA[:1], DATA[1], DATA + [DATA[0]], [{}, *DATA[1:]], [[0, 1]] * 3):
            with self.assertRaises(ValueError):
                run(m, 'f', [broken, 1])
        loan = compile_source(BRANCH.replace('return a[i].hi;', 'loan a as b {return b[i].hi;}'))
        self.assertEqual(
            run(loan, 'f', [DATA, 1])['events'],
            [['loan', 'a', 'b'], ['read', 'a', 1, 'hi'], ['end', 'b']],
        )

    def test_graph_requires_row_column_and_read_right(self):
        m = compile_source(READ + '{return a[1].hi;}')
        (block,) = m.graphs['f'].blocks
        (item,) = block.instructions
        proc = m.procs['f']
        for damaged in (
            replace(item, op='member', args=(Ref(0, 32),)),
            replace(item, op='index', args=(Ref(1, 32),)),
            replace(item, args=(Ref(3, 64), Ref(0, 32))),
            replace(item, args=(Ref(1, 64), Ref(2, 32))),
            replace(item, args=(Ref(1, 64), Ref('p1', 32))),
        ):
            with self.assertRaises(InvalidGraph):
                verify_graph(proc, Graph((replace(block, instructions=(damaged,)),)), m.target)
        (name, ty), index = proc.params
        for damaged in (
            replace(ty, block=1),
            replace(ty, mode='edit'),
            replace(ty, size=65),
            replace(ty, record=None),
            replace(ty, block=False, size=2),
        ):
            with self.assertRaises(InvalidGraph):
                verify_graph(replace(proc, params=((name, damaged), index)), m.graphs['f'], m.target)

    def test_nested_counterexample_and_event_width(self):
        text = READ + 'ensures[i==1=>result==a[2].hi]' + BODY
        m = compile_source(BRANCH)
        with self.assertRaises(AidError) as err:
            compile_source(text)
        inputs = err.exception.counterexample['inputs']
        self.assertIn('a[2].hi', inputs)
        args = arguments(m.procs['f'], inputs, {})
        self.assertNotEqual(run(m, 'f', args)['result'], args[0][2]['hi'])
        self.assertEqual(confirm_violation(text, m, 'f', err.exception, args)['logic'], 'QF_BV')
        probe = (
            PAIR
            + 'proc f(a:loan view<Pair,40>,secret:u32)->u32 uses[read(a)]{if secret==0 {let x=a[0].lo;}else{let x=a[32].lo;}return 0;}'
        )
        self.assertEqual(independent(probe, secret=['secret'])['status'], 'different')
        self.assertEqual(
            independent(probe.replace('32].lo', '0].lo'), secret=['secret'])['status'], 'independent'
        )
