"""A projected record lives for one call. The backing block remains the event owner."""

from dataclasses import replace
from pathlib import Path
import unittest

from check import compile_source
from flow import Compute, Graph, LoanRef, Ref, render
from flowcheck import InvalidGraph, verify_graph
from model import run
from syntax import AidError

EXAMPLE = (Path(__file__).resolve().parents[1] / 'examples/systems/row_borrow.aid').read_text('ascii')
PAIR = 'record Pair {left:u32; right:u32;} '
PUT = 'internal proc put(t:edit Pair)->u32 uses[write(t.left)] {t.left=9;return 0;} '
COPY = """internal proc copy(a:loan Pair,b:edit Pair)->u32 uses[read(a),read(b),write(b.left)]
ensures [b.left==a.right,result==a.right] {b.left=a.right; return a.right;} """
HEADER = 'proc test(f:edit buffer<Pair,80>,i:u32)->u32 uses[read(f),write(f)] '
BODY = '{guard i<80 else return 1;return put(&mut f[i]);}'
ITEM = PAIR + PUT + HEADER + BODY
READ = """fn get(x:loan Pair)->u32 uses[read(x)] ensures[result==x.left] = x.left;
proc read_at(f:loan buffer<Pair,80>,i:u32)->u32 uses[read(f)]
ensures[i<80=>result==f[i].left] {guard i<80 else return 1;return get(&f[i]);}"""
SPLIT = (
    PAIR
    + COPY
    + HEADER
    + """ensures [i<39=>f[i+40].left==old(f[i].right)]
{guard i<39 else return 1;return copy(&f[i],&mut f[i+40]);}"""
)
NESTED = (
    PAIR
    + COPY
    + HEADER
    + """ensures[i<4=>f[i+5].left==old(f[i].right)] {
    guard i<4 else return 0;
    let rows=slice_mut(f,4,8);
    let middle=slice_mut(rows,1,6);
    return copy(&f[i],&mut middle[i]);
}"""
)
REQUIRE = (
    PAIR
    + """internal proc checked(t:edit Pair)->u32 uses[read(t),write(t.left)]
requires[t.right==8] ensures[t.left==6,result==0] {t.left=6;return 0;}
"""
    + HEADER
    + """ensures[i<80=>f[i].left==6] {
    guard i<80 else return 0;
    f[i].right=8;
    return checked(&mut f[i]);
}"""
)
PREFIX = (
    PAIR
    + PUT
    + HEADER
    + """ensures[i>=40&&i<80=>f[i].right==old(f[i].right)] {
    for k in 0..40 invariant [k<=40] {let p=put(&mut f[k]);}
    return 0;
}"""
)
OBSERVE = (
    PAIR
    + """internal proc set(t:edit Pair,x:u32)->u32 uses[read(t),write(t.left)]
ensures[result==x,t.left==x] {t.left=x;return x;}
proc test(f:edit buffer<Pair,80>,s:signal<u32>,q:signal<u32>)->u32
uses[read(f),write(f),acquire(s),acquire(q)] ensures[
    reads(s)==1 && reads(q)==1 && before(s,0,q,0),
    f[observed(s,0)&63].left==observed(q,0)
] {return set(&mut f[acquire(s)&63],acquire(q));}"""
)
DUAL = (
    PAIR
    + """internal proc flip(x:edit Pair,y:edit Pair)->u32
    uses[read(x),write(x.left),read(y),write(y.left)]
    ensures[x.left==old(y.left),y.left==old(x.left)] {
        let a=x.left; x.left=y.left; y.left=a;return 0;
    }
"""
    + HEADER
    + """ensures [f[0].left==old(f[79].left), f[79].left==old(f[0].left)]
{ return flip(&mut f[0],&mut f[79]); }"""
)
WORK = (
    PAIR
    + 'workspace Bundle {rows:buffer<Pair,80>;} '
    + PUT
    + """
proc project(w:edit Bundle,i:u32)->u32 uses[read(w),write(w)] {
    guard i<80 else return 1;
    return put(&mut w.rows[i]);
}"""
)


def cases():
    for src in (ITEM, PAIR + READ, SPLIT, NESTED, REQUIRE, PREFIX, OBSERVE, DUAL, WORK):
        yield src, 'OK'
    yield DUAL.replace('&mut f[79]', '&mut f[0]'), 'E95'
    yield DUAL.replace('&mut f[79]', '&mut f[78]'), 'E72'
    yield WORK.replace('i<80', 'i<=80'), 'E24'
    for first in (True, False):
        params = ['a:loan buffer<Pair,80>', 'b:edit Pair']
        args = ['&f', '&mut f[0]']
        if not first:
            params.reverse()
            args.reverse()
        yield (
            (
                PAIR
                + 'internal proc both('
                + ','.join(params)
                + ')->u32 uses[read(a),write(b.left)]{b.left=a[0].left;return 0;}'
                + HEADER
                + '{return both('
                + ','.join(args)
                + ');}'
            ),
            'E95',
        )
    for form in ('buffer', 'view'):
        text = EXAMPLE.replace('buffer', form).replace('80', '4')
        if form == 'view':
            # Fixed views use constant contract indices. Keep a negative
            # control for that restriction and prove the same four rows.
            yield text, 'E70'
            start = text.index('        i < 4 =>')
            end = text.index('    ] {', start)
            clauses = [
                f'i == {j} => result == old(items[{j}].value) && items[{j}].value == data && !unwritten(items), '
                f'items[{j}].tag == old(items[{j}].tag), '
                f'probe == {j} && probe != i => items[{j}].value == old(items[{j}].value)'
                for j in range(4)
            ]
            text = text[:start] + ',\n'.join(clauses) + '\n' + text[end:]
        yield text, 'OK'
        yield text.replace('write(item.value)', 'write(item)'), 'E72'
        yield text.replace('probe != i', 'probe == i'), 'E72'
        yield text.replace('data);', 'data +% 1);'), 'E72'
        yield text.replace('&mut items[i]', '&mut items[0]'), 'E72'
        yield text.replace('u64', 'u32'), 'OK'
        sliced = text.replace(
            'return set_value(&mut items[i], data);',
            'let row=slice_mut(items,i,1);return set_value(&mut row[0],data);',
        )
        yield sliced, 'OK'
        yield sliced.replace('&mut row[0]', 'row'), 'E77'
        yield sliced.replace('&mut row[0]', '&mut row[1]'), 'E24'
        yield sliced.replace('return set_value', 'drop row;return set_value'), 'E94'
    yield ITEM.replace('i<80', 'i<=80'), 'E24'
    yield ITEM.replace('i<80', 'i<79').replace('f[i]', 'f[i+1]'), 'OK'
    yield ITEM.replace('i<80', 'i<79').replace('f[i]', 'f[i+2]'), 'E24'
    yield ITEM.replace('i:u32', 'i:u64').replace('f[i]', 'f[18446744073709551615]'), 'E24'
    yield ITEM.replace('f[i]', 'f[true]'), 'E24'
    yield ITEM.replace('f[i]', 'f[-1]'), 'E55'
    yield ITEM.replace('i:u32', 'i:i32'), 'E55'
    yield ITEM.replace('i:u32', 'i:u64'), 'OK'
    yield ITEM.replace('write(f)', 'write(f),read(f)'), 'E23'
    yield ITEM.replace('edit buffer', 'loan buffer').replace(',write(f)', ''), 'E95'
    yield ITEM.replace('edit buffer', 'edit view').replace('80', '4'), 'OK'
    yield ITEM.replace('buffer<Pair,80>', 'buffer<u32,80>'), 'E77'
    yield ITEM.replace('buffer<Pair,80>', 'Pair'), 'E77'
    yield ITEM.replace('&mut f[i]', '&f[i]'), 'E77'
    yield ITEM.replace('&mut f[i]', '&mut f'), 'E77'
    yield ITEM.replace('return put', 'let alias=&mut f[i];return put'), 'E77'
    yield (
        ITEM.replace('put(t:edit Pair)', 'put(t:edit view<Pair,1>)')
        .replace('t.left', 't[0].left')
        .replace('write(t[0].left)', 'write(t)'),
        'E77',
    )
    yield ITEM.replace('internal proc', 'proc'), 'E78'
    yield ITEM.replace('return put(&mut f[i]);', 'edit f as tmp {return put(&mut tmp[i]);}'), 'OK'
    yield ITEM.replace('return put', 'loan f as tmp {return put').replace('f[i]);}', 'f[i]);}}'), 'E95'
    yield (
        PAIR + 'record Other {left:u32; right:u32;} ' + PUT + HEADER.replace('Pair', 'Other') + BODY,
        'E77',
    )
    yield NESTED.replace('i<4', 'i<5'), 'E95'
    yield NESTED.replace('i+5', 'i+4'), 'E72'
    yield SPLIT.replace('i+40', 'i+1'), 'E95'
    yield SPLIT.replace('i+40', 'i'), 'E95'
    yield SPLIT.replace('i+40', '40+i'), 'OK'
    yield REQUIRE.replace('right=8;', 'right=9;'), 'E76'
    yield PREFIX.replace('i>=40', 'i>=39').replace('.right', '.left'), 'E72'
    yield OBSERVE.replace('before(s,0,q,0)', 'before(q,0,s,0)'), 'E72'
    yield OBSERVE.replace('&63', '&127'), 'E24'
    fixed = PAIR + PUT + HEADER + '{let r=put(&mut f[2]);return f[2].left+1;}'
    yield fixed, 'E16'
    yield (
        fixed.replace('{t.left=9;', 'ensures[t.left==9] {t.left=9;').replace(
            'uses[write(t.left)]', 'uses[read(t),write(t.left)]'
        ),
        'OK',
    )
    yield fixed.replace('let r=', 'guard f[2].left<4 else return 0;let r='), 'E16'
    for selected, code in [('0', 'OK'), ('78', 'OK'), ('79', 'E16'), ('i', 'OK'), ('i+1', 'E16')]:
        frame = (
            PAIR
            + PUT
            + HEADER
            + (
                '{guard i<79 else return 1;guard f[79].left < 4 else return 1;'
                f'let code=put(&mut f[{selected}]);return f[79].left+1;}}'
            )
        )
        yield frame, code
        yield frame.replace('f[79].left', 'f[79].right'), 'OK'
        yield frame.replace('f[79].left', 'f[79].right').replace('write(t.left)', 'write(t)'), code
    for cols in ['left', 'right']:
        code = 'OK' if cols == 'right' else 'E72'
        yield PAIR + PUT + HEADER + f'ensures[i<80=>f[i].{cols}==old(f[i].{cols})] ' + BODY, code
        yield (
            PAIR
            + PUT.replace('write(t.left)', 'write(t)')
            + HEADER
            + f'ensures[i<79=>f[i+1].{cols}==old(f[i+1].{cols})] '
            + BODY,
            'OK',
        )
    yield (
        PAIR
        + PUT.replace('write(t.left)', 'write(t)')
        + HEADER
        + 'ensures[i<80=>f[i].right==old(f[i].right)] '
        + BODY,
        'E72',
    )
    yield (
        PAIR + PUT.replace('write(t.left)', 'write(t)') + HEADER + 'ensures[i<80=>unwritten(f)] ' + BODY,
        'E72',
    )


class RowBorrow(unittest.TestCase):
    def test_decisions(self):
        for src, expected in cases():
            with self.subTest(src=src):
                try:
                    compile_source(src)
                except AidError as ex:
                    self.assertEqual(expected, ex.code, str(ex))
                else:
                    self.assertEqual(expected, 'OK')

    def test_exact_row_and_no_alias_to_host(self):
        module = compile_source(EXAMPLE)
        values = [dict(tag=i, value=i + 10) for i in range(80)]
        for index in (0, 1, 79, 80, 2**64 - 1):
            expected = [v.copy() for v in values]
            actual = run(module, 'replace_at', [values, index, 0, 45], store_values=True)
            self.assertEqual(actual['result'], index + 10 if index < 80 else 0)
            events = []
            if index < 80:
                expected[index]['value'] = 45
                events = [['read', 'items', index, 'value'], ['store', 'items', index, 'value', 45]]
            self.assertEqual(actual['objects']['items'], expected)
            self.assertEqual(actual['events'], events)
        self.assertEqual(values[0]['value'], 10)
        self.assertIn(
            'set_value(&mut items[i:u64]', render(module.procs['replace_at'], module.graphs['replace_at'])
        )
        self.assertNotIn('alloca', module.ir)
        self.assertEqual(module.ir.count('getelementptr [8 x i8]'), 1)

    def test_absolute_address_and_argument_order(self):
        data = [dict(left=0, right=i + 1) for i in range(80)]
        out = run(compile_source(NESTED), 'test', [data, 2], store_values=True)
        self.assertEqual(out['objects']['f'][7], dict(left=3, right=8))
        self.assertEqual(
            out['events'],
            [['read', 'f', 2, 'right'], ['store', 'f', 7, 'left', 3], ['read', 'f', 2, 'right']],
        )
        m = compile_source(OBSERVE)
        out = run(m, 'test', [data, {'reads': [69]}, {'reads': [123]}], store_values=True)
        self.assertEqual(
            out['events'], [['acquire', 's'], ['acquire', 'q'], ['store', 'f', 5, 'left', 123]]
        )
        self.assertEqual(m.ir.count('load atomic'), 2)

    def test_requirements_see_the_selected_row_after_writes(self):
        with self.assertRaises(AidError) as err:
            compile_source(REQUIRE.replace('right=8;', 'right=9;'))
        self.assertEqual(err.exception.code, 'E76')
        self.assertEqual(err.exception.counterexample['arguments']['t.right'], '9')

    def test_multiple_arguments_and_workspace(self):
        data = [dict(left=i, right=i + 1) for i in range(80)]
        actual = run(compile_source(DUAL), 'test', [data, 0])
        self.assertEqual(actual['objects']['f'][0], dict(left=79, right=1))
        self.assertEqual(actual['objects']['f'][79], dict(left=0, right=80))
        actual = run(compile_source(WORK), 'project', [{'rows': data}, 79])
        self.assertEqual(actual['objects']['w']['rows'][79], dict(left=9, right=80))
        self.assertEqual(data[79]['left'], 79)

    def test_recheck_cfg_projection(self):
        m = compile_source(SPLIT)
        graph = m.graphs['test']
        earlier = {'copy': verify_graph(m.procs['copy'], m.graphs['copy'], m.target)}
        block = graph.blocks[-1]
        inst = block.instructions[-1]
        self.assertIsInstance(inst, Compute)
        a, b = inst.args
        self.assertIsInstance(a, LoanRef)
        for row in (None, a.row, Ref(80, 32), Ref(2**32 + 1, 64), Ref(0, 1), Ref('undefined', 32), 'i'):
            code = replace(inst, args=(a, replace(b, row=row)))
            bad = replace(block, instructions=(*block.instructions[:-1], code))
            with self.assertRaises(InvalidGraph):
                verify_graph(m.procs['test'], Graph((*graph.blocks[:-1], bad)), m.target, earlier)
