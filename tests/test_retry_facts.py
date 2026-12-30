"""Edge-local facts must survive precisely the right versions and scopes."""

from dataclasses import replace
from itertools import product
from pathlib import Path
import unittest

from check import compile_source
from flow import Branch, Compute, Graph, Ref, ScalarPhi, Store, render
from flowcheck import InvalidGraph
from model import run
from syntax import AidError

LANE = 'value class Lane(val index:u32) in 0..4;'
SAMPLE = (Path(__file__).resolve().parents[1] / 'verification/sample.aid').read_text(encoding='ascii')
INDEX = 'proc f(a:view<u32,4>,n:u32)->u32 uses[read(a)]{do limit 4 {} when n>=4 exhausted return 0;return a[n];}'
CAST = LANE + 'proc f(n:u32)->u32 uses[]{do limit 4 {} when n !is Lane exhausted return 4;return n.index;}'
POLL = (
    LANE
    + """proc f(a:view<u32,4>,s:signal<u32>)->u32 uses[read(a),acquire(s)]{
    let mut n:u32=0;
    do {n=acquire(s);} when n !is Lane limit 4 exhausted return 0;
    return a[n.index];
}"""
)
NEXT = """proc f(a:view<u32,4>,s:signal<u32>)->u32 uses[read(a),acquire(s)]{
    let mut n:u32=0;
    do {let v=a[n];n=acquire(s);} when n<4 limit 4 exhausted return a[n];
    return n-4;
}"""
CELL = (
    LANE
    + """record Header {x:u32;y:u32;}
proc f(h:edit Header,a:view<u32,4>)->u32 uses[read(h),write(h),read(a)]{
    do limit 4 {} when h.x !is Lane exhausted return 0;
    return a[h.x.index];
}"""
)
MASK = INDEX.replace('n>=4', '(n & 0xffff_fffc)!=0')
MERGE = (
    LANE
    + """proc f(x:u32,y:u32,b:u32)->u32 uses[]{
    let mut n=x;
    if b==0 {do limit 2 {} when n !is Lane exhausted return 4;}
    else {n=y;guard n is Lane else return 5;}
    return n.index;
}"""
)


def edge_cases():
    yield SAMPLE, 'OK'
    yield SAMPLE.replace('x > 6', 'x > 0xffff_fffe'), 'OK'
    yield SAMPLE.replace('x > 6', 'x > 0xffff_ffff'), 'E16'
    yield SAMPLE.replace('x + 1', 'x + 0xffff_fffa'), 'E16'
    yield SAMPLE.replace('x + 1', 'x + 0xffff_fff9'), 'OK'
    yield SAMPLE.replace('return x + 1;', 'x=acquire(s);return x + 1;'), 'E16'
    yield SAMPLE.replace('return x + 1;', 'return acquire(s) + 1;'), 'E16'
    for src in (INDEX, CAST, POLL, NEXT, CELL, MASK, MERGE):
        yield src, 'OK'
    for condition in ('4<=n', 'n>3', '3<n', 'bits(n,2,30)!=0', '0<(0xffff_fffc & n)'):
        yield INDEX.replace('n>=4', condition), 'OK'
    yield INDEX.replace('n>=4', 'n>=5'), 'E24'
    yield INDEX.replace('n>=4', 'n<4'), 'E24'
    yield INDEX.replace('exhausted return 0;', 'exhausted return n-4;'), 'OK'
    yield INDEX.replace('exhausted return 0;', 'exhausted return n-5;'), 'E16'
    yield INDEX.replace('n>=4', 'n<4').replace('return 0;return a[n];', 'return a[n];return 0;'), 'OK'
    yield INDEX.replace('limit 4', 'limit 1'), 'OK'
    yield INDEX.replace('limit 4', 'limit 256'), 'OK'
    yield INDEX.replace('return a[n]', 'return 1<<n'), 'OK'
    yield INDEX.replace('n:u32', 'n:u64'), 'OK'
    yield INDEX.replace('n>=4', 'n>=0').replace('return a[n]', 'return a[5]'), 'E24'
    yield INDEX.replace('{} when', '{return 8;} when'), 'E34'
    yield INDEX.replace('n>=4', 'n>0').replace('return a[n]', 'return n-1'), 'E16'
    yield NEXT.replace('n<4', 'n<5'), 'E24'
    yield NEXT.replace('return n-4;', 'return n-5;'), 'E16'
    yield MASK.replace('fffc', 'fff8'), 'E24'
    yield MASK.replace('n:u32', 'n:u64'), 'E24'
    yield MASK.replace('0xffff_fffc', '4').replace('a[n]', 'a[n & 7]'), 'OK'
    yield MASK.replace('0xffff_fffc', '4').replace('a[n]', 'a[n & 15]'), 'E24'
    yield MASK.replace('0xffff_fffc', '1').replace('!=0', '==0').replace('a[n]', 'n-1'), 'OK'
    yield MASK.replace('0xffff_fffc', '0xffff_ffff_ffff_fffc').replace('n:u32', 'n:u64'), 'OK'
    yield MASK.replace('0xffff_fffc', '4').replace('a[n]', 'a[7 & n]'), 'OK'
    yield MASK.replace('0xffff_fffc', '0').replace('!=0', '==0'), 'E24'
    yield CAST.replace('n !is Lane', 'n is Lane'), 'E91'
    yield (
        CAST.replace('n !is Lane', 'n is Lane').replace(
            'return 4;return n.index;', 'return n.index;return 4;'
        ),
        'OK',
    )
    yield CAST.replace('4 {}', '1 {}'), 'OK'
    yield (
        CAST.replace('value class Lane(val index:u32) in 0..4;', 'enum Lane:u32{A=0;B=5;}').replace(
            'n.index', 'code(n)'
        ),
        'OK',
    )
    yield (
        CAST.replace('value class Lane(val index:u32) in 0..4;', 'error Lane:u32{A=0;B=5;}').replace(
            'n.index', 'code(n)'
        ),
        'OK',
    )
    yield POLL.replace('return a[n.index];', 'n=7;return a[n.index];'), 'E91'
    yield POLL.replace('return a[n.index];', 'n=acquire(s);return a[n.index];'), 'E91'
    yield POLL.replace('return a[n.index];', 'if acquire(s)>0 {n=5;} return a[n.index];'), 'E91'
    yield POLL.replace('return a[n.index];', 'let snapshot=n;n=7;return a[snapshot.index];'), 'OK'
    yield POLL.replace('n !is Lane', 'acquire(s) !is Lane'), 'E91'
    yield POLL.replace('n !is Lane', 'n>=4').replace('n.index', 'n'), 'OK'
    yield POLL.replace('n !is Lane', '(n&0xffff_fffc)!=0').replace('n.index', 'n'), 'OK'
    yield POLL.replace('n !is Lane', 'n>=4').replace('n.index', 'acquire(s)'), 'E24'
    yield POLL.replace('n !is Lane', 'acquire(s)>=4').replace('n.index', 'acquire(s)'), 'E24'
    yield (
        POLL.replace('n !is Lane', 'n>=4')
        .replace('n.index', 'n')
        .replace('return a[n];', 'n=4;return a[n];'),
        'E24',
    )
    yield (
        POLL.replace('n !is Lane', 'n>=4')
        .replace('n.index', 'n')
        .replace('return a[n];', 'n=acquire(s);return a[n];'),
        'E24',
    )
    yield (
        POLL.replace('n !is Lane', 'n>=4')
        .replace('n.index', 'n')
        .replace('return a[n];', 'n+=1;return a[n];'),
        'E24',
    )
    yield (
        POLL.replace('n !is Lane', 'n>=4')
        .replace('n.index', 'n')
        .replace('return a[n];', 'if acquire(s)>0 {n=5;}return a[n];'),
        'E24',
    )
    yield MERGE.replace('guard n is Lane else return 5;', ''), 'E91'
    yield MERGE.replace('guard n is Lane else return 5;', 'return 6;'), 'OK'
    yield MERGE.replace('return n.index;', 'if b>7 {n=5;} return n.index;'), 'E91'
    yield MERGE.replace('return n.index;', 'guard b<3 else return 0;if b>7 {n=5;} return n.index;'), 'OK'
    for access, code in [
        ('h.x=8;', 'E91'),
        # A direct store changes only that field's version. Reborrowing
        # the entire record below still invalidates the previous access.
        ('h.y=1;', 'OK'),
        ('h.y=8;', 'OK'),
        ('h.x=h.y;', 'E91'),
        ('if h.y==7 {h.y=8;} else {h.y=9;}', 'OK'),
        ('if h.y==7 {h.x=8;}', 'E91'),
        ('edit h as w{}', 'E91'),
        ('edit h as w{w.y=8;}', 'E91'),
        ('edit h as w{w.x=9;}', 'E91'),
        ('loan h as r{let y=r.y;}', 'OK'),
    ]:
        yield CELL.replace('return a[', access + 'return a['), code
    yield CELL.replace('h.x.index', 'h.y.index'), 'E91'
    yield CELL.replace('return a[h.x.index];', 'let snapshot=h.x;h.x=7;return a[snapshot.index];'), 'OK'
    yield CELL.replace('h.x !is Lane', 'h.x>=4').replace('h.x.index', 'h.x'), 'OK'
    yield CELL.replace('h.x !is Lane', '(h.x&0xffff_fffc)!=0').replace('h.x.index', 'h.x'), 'OK'
    yield (
        CELL.replace('h.x !is Lane', 'h.x>=4').replace('return a[h.x.index];', 'h.x=8;return a[h.x];'),
        'E24',
    )
    array = CELL.replace('edit Header', 'edit view<u32,2>').replace('h.x', 'h[0]')
    yield array, 'OK'
    yield array.replace('h[0].index', 'h[1].index'), 'E91'
    yield array.replace('return a[', 'store h[0]=4;return a['), 'E91'
    owned = CELL.replace('edit Header', 'own Header').replace(
        'exhausted return 0;', 'exhausted {drop h;return 0;}'
    )
    yield owned.replace('return a[h.x.index];', 'let b=move h;let x=b.x.index;drop b;return x;'), 'E91'
    yield owned.replace('return a[h.x.index];', 'let b=move h;let x=h.x.index;drop b;return x;'), 'E94'
    yield owned.replace('return a[h.x.index];', 'let x=h.x.index;let b=move h;drop b;return x;'), 'OK'
    yield (
        CELL.replace('do limit', 'loan h as r {do limit')
        .replace('h.x !is Lane', 'r.x !is Lane')
        .replace('return a[h.x.index];', '} loan h as r {return a[r.x.index];}'),
        'E91',
    )
    yield (
        POLL.replace('n=acquire(s);', 'let k=acquire(s);')
        .replace('n !is Lane', 'k !is Lane')
        .replace('n.index', 'k.index'),
        'E13',
    )


class RetryEdges(unittest.TestCase):
    def test_sibling_store_after_retry_and_changed_destination(self):
        for value in (1, 8):
            source = CELL.replace('return a[', f'h.y={value};return a[')
            module = compile_source(source)
            for x in (0, 1, 2, 3, 4, 0xFFFF_FFFF):
                result = run(module, 'f', [dict(x=x, y=77), [14, 15, 16, 17]])
                self.assertEqual(result['result'], x + 14 if x < 4 else 0)
                self.assertEqual(result['objects']['h'], dict(x=x, y=value if x<4 else 77))

        # Redirect the actual store of 8 to the checked field, leaving the
        # source and the continuation unchanged. Recheck the edited CFG.
        graph = module.graphs['f']
        blocks = []
        stores = 0
        for block in graph.blocks:
            ops = []
            for op in block.instructions:
                if isinstance(op, Store):
                    self.assertEqual(op.index, 1)
                    op = replace(op, index=0)
                    stores += 1
                ops.append(op)
            blocks.append(replace(block, instructions=tuple(ops)))
        self.assertEqual(stores, 1)
        module.graphs['f'] = replace(graph, blocks=tuple(blocks))
        with self.assertRaises(InvalidGraph):
            _ = module.ir

    def test_sample_checked_addition(self):
        sample = compile_source(SAMPLE)
        ir = sample.ir
        self.assertEqual(ir.count('load atomic'), 4)
        self.assertEqual(ir.count('icmp ugt'), 4)
        self.assertEqual(ir.count('br i1'), 4)
        self.assertEqual(ir.count('add i32'), 1)
        for values in product((0, 5, 6, 7, 0xFFFF_FFFF), repeat=4):
            stop = next((i for i, x in enumerate(values) if x <= 6), None)
            count = 4 if stop is None else stop + 1
            result = run(sample, 'sample', [{'reads': list(values[:count])}])
            self.assertEqual(result['result'], 7 if stop is None else values[stop] + 1)
            self.assertEqual(result['events'], [['acquire', 's']] * count)

    def test_examples(self):
        for i, (src, code) in enumerate(edge_cases()):
            with self.subTest(case=i, program=src):
                try:
                    m = compile_source(src)
                    _ = m.ir
                except AidError as ex:
                    self.assertEqual(ex.code, code, ex)
                else:
                    self.assertEqual(code, 'OK')

    def test_normal_and_exhausted(self):
        for src in (INDEX, MASK):
            m = compile_source(src)
            for x in (0, 1, 2, 3, 4, 5, 0xFFFF_FFFF):
                expected = 11 + x if x < 4 else 0
                self.assertEqual(run(m, 'f', [[11, 12, 13, 14], x])['result'], expected)
        for src in (CAST, POLL, CELL, NEXT):
            m = compile_source(src)
            graph = m.graphs['f']
            self.assertNotIn('$retry', render(m.procs['f'], graph))
            self.assertEqual(sum(isinstance(b.end, Branch) for b in graph.blocks), 4)

    def test_independent_observations(self):
        m = compile_source(POLL)
        self.assertEqual(m.ir.count('load atomic'), 4)
        self.assertEqual(m.ir.count('phi i32'), 1)
        for readings in product((0, 3, 4, 0xFFFF_FFFF), repeat=4):
            k = next((i + 1 for i, n in enumerate(readings) if n < 4), 0)
            out = run(m, 'f', [[11, 12, 13, 14], {'reads': list(readings[: k or 4])}])
            self.assertEqual(out['result'], 11 + readings[k - 1] if k else 0)
            self.assertEqual(
                out['events'],
                [['acquire', 's']] * (k or 4) + ([['read', 'a', readings[k - 1]]] if k else []),
            )

    def test_graph_rechecks_each_test(self):
        for src, op, mutate in (
            (INDEX, '>=', lambda i: replace(i, args=(i.args[0], Ref(5, 32)))),
            (MASK, '&', lambda i: replace(i, args=(i.args[0], Ref(0xFFFF_FFF8, 32)))),
            (CAST, '!is', lambda i: replace(i, op='is')),
            (POLL, '!is', lambda i: replace(i, op='is')),
            (CELL, '!is', lambda i: replace(i, op='is')),
        ):
            for attempt in range(4):
                m = compile_source(src)
                blocks = list(m.graphs['f'].blocks)
                matches = [
                    (j, k, i)
                    for j, b in enumerate(blocks)
                    for k, i in enumerate(b.instructions)
                    if isinstance(i, Compute) and i.op == op
                ]
                j, k, i = matches[attempt]
                changed = list(blocks[j].instructions)
                changed[k] = mutate(i)
                blocks[j] = replace(blocks[j], instructions=tuple(changed))
                m.graphs['f'] = Graph(tuple(blocks))
                with self.subTest(program=src, attempt=attempt), self.assertRaises(InvalidGraph):
                    _ = m.ir

    def test_graph_rechecks_version_and_store(self):
        m = compile_source(POLL)
        blocks = list(m.graphs['f'].blocks)
        last = blocks[-1]
        phi = last.instructions[0]
        self.assertIsInstance(phi, ScalarPhi)
        first = phi.incoming[0][0]
        bad = replace(phi, incoming=((first, Ref(5, 32)), *phi.incoming[1:]))
        blocks[-1] = replace(last, instructions=(bad, *last.instructions[1:]))
        m.graphs['f'] = Graph(tuple(blocks))
        with self.assertRaises(InvalidGraph):
            _ = m.ir

        m = compile_source(CELL)
        blocks = list(m.graphs['f'].blocks)
        last = blocks[-1]
        write = Store(last.end.token, 'h', 0, Ref(8, 32), 'h')
        blocks[-1] = replace(last, instructions=(write, *last.instructions))
        m.graphs['f'] = Graph(tuple(blocks))
        with self.assertRaises(InvalidGraph):
            _ = m.ir
