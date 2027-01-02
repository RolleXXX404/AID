"""Static call accounting and explicit computational headroom."""

from dataclasses import replace
from pathlib import Path
import unittest
from unittest.mock import patch

from abi import describe, interface
from abi_peer import compare
from check import compile_source
from costs import report
from flow import render
from flowcheck import InvalidGraph, verify_graph
from model import run
from specialize import specialize
from syntax import AidError

PAINT = (Path(__file__).resolve().parents[1] / 'examples/systems/compute.aid').read_text('ascii')
LEAF = 'fn leaf(x:u32)->u32=x; '
CAP = 1_048_576
NESTED = (
    LEAF
    + """proc tile()->u32 uses[compute] {
    for i in 0..216 invariant [i<=216] {
        for j in 0..384 invariant [j<=384] {
            let a=leaf(j);
        }
    }
    return 0;
}"""
)
SMALL = (
    LEAF
    + """proc small(n:u32)->u32 uses[compute] {
    for i in 0..4 {let r=leaf(i);}
    for j in 0..0 {let ignored=leaf(j);}
    do limit 2 {let p=leaf(9);} when n==3 exhausted return 1;
    if n==0 {return leaf(2);}
    return leaf(n);
}"""
)
MODULE = 'module app {fn leaf()->u32=1;pub proc calc()->u32 uses[compute]{return leaf();}}'
RECUR = (
    'internal proc step()->u32 uses[compute] {return 1;} proc main()->u32 uses[compute] {return step();}'
)


def walk(count, profile='compute', extra=''):
    return (
        LEAF
        + f"""proc count()->u32 uses[{profile}] {{
        for i in 0..{count} invariant [i<={count}] {{let v=leaf(i);}}
        {extra}
        return 0;
    }}"""
    )


def chunks(count, profile='compute,'):
    return (
        LEAF
        + f"""proc visit(a:loan buffer<u32,{count}>)->u32 uses[{profile}read(a)] {{
        for k, row in chunks(a,1) {{ let r=leaf(k); }}
        return 0;
    }}"""
    )


def cases():
    for src in (NESTED, SMALL, MODULE, RECUR):
        yield src, 'OK'
    yield PAINT.replace('compute, ', ''), 'E79'
    yield PAINT.replace('x <= WIDTH', 'x < WIDTH'), 'E88'
    yield PAINT.replace('384;', '383;'), 'OK'
    yield PAINT.replace('216;', '217;'), 'E24'
    yield PAINT.replace('result >> 24 == 255', 'result >> 24 == 254'), 'E72'
    yield NESTED.replace('uses[compute]', 'uses[]'), 'E79'
    yield NESTED.replace('216', '1024').replace('384', '1024'), 'OK'
    yield NESTED.replace('216', '1024').replace('384', '1025'), 'E79'
    yield NESTED.replace('216', str(CAP)).replace('384', str(CAP)), 'E79'
    # 4096 * (4095 + 1) is exactly the total step cap.
    for n, code in [(4095, 'OK'), (4096, 'E81')]:
        yield NESTED.replace('216', '4096').replace('384', str(n)).replace('let a=leaf(j);', ''), code
    for n in [0, 1, 65_536, 65_537, 82_944, CAP, CAP + 1]:
        yield walk(n), 'OK' if n <= CAP else 'E80'
        yield walk(n, ''), 'OK' if n <= 65_536 else 'E80'
        if n > 0:
            yield chunks(n, 'compute,'), 'OK' if n <= CAP else 'E80'
            yield chunks(n, ''), 'OK' if n <= 65_536 else 'E80'
    yield walk(65536, '', 'let p=leaf(3);'), 'E79'
    yield walk(CAP, 'compute', 'let p=leaf(3);'), 'E79'
    yield walk(CAP - 1, 'compute', 'let p=leaf(3);'), 'OK'
    yield walk(1, 'compute,compute'), 'E23'
    yield walk(1, 'compute').replace('0..1 invariant [i<=1]', '0..257'), 'E80'
    yield RECUR.replace('main()->u32 uses[compute]', 'main()->u32 uses[]'), 'E21'
    yield 'fn g()->u32 uses[compute]=1; fn f()->u32=g();', 'E21'
    yield 'fn g()->u32 uses[compute]=1; proc f()->u32 uses[compute]{return g();}', 'OK'
    yield 'proc f(s:signal<u32>)->u32 uses[compute,acquire(s)]{return acquire(s);}', 'E18'
    yield 'proc f(q:slot<u32,1>)->u32 uses[compute,publish(q) on 0]{cancel q->1;}', 'E18'
    yield 'proc f(q:receipt<u32,1>)->u32 uses[compute,consume(q) on 0]{retain q->1;}', 'E18'
    yield 'proc f(x:f32)->f32 uses[compute,fp] {return x;}', 'OK'
    yield 'proc f(x:f32)->f32 uses[compute] {return x;}', 'E18'
    yield 'proc compute(compute:u32)->u32 uses[] {return compute;}', 'OK'
    for depth in (32, 33):
        functions = 'fn f0()->u32=0;' + ''.join(f'fn f{i}()->u32=f{i - 1}();' for i in range(1, depth))
        yield (
            functions + f'proc start()->u32 uses[compute]{{return f{depth - 1}();}}',
            'OK' if depth == 32 else 'E79',
        )


class Costs(unittest.TestCase):
    def test_decisions(self):
        for text, want in cases():
            with self.subTest(text=text):
                try:
                    compile_source(text)
                except AidError as ex:
                    self.assertEqual(ex.code, want, str(ex))
                else:
                    self.assertEqual(want, 'OK')

    def test_exact_cost_and_largest_path(self):
        with self.assertRaises(AidError) as err:
            compile_source(PAINT.replace('compute, ', ''))
        error = err.exception
        self.assertIn('83160 calls (limit 65536)', error.message)
        self.assertEqual(
            [n.message for n in error.notes],
            [
                'line contributes 216 * (1 + 384) = 83160 calls',
                'pixel contributes 216 * 384 * (1 + 0) = 82944 calls',
            ],
        )
        self.assertEqual([n.token.line for n in error.notes], [29, 20])
        namespace = (
            'module graphics {'
            + PAINT.replace('compute, ', '').replace('proc paint', 'pub proc paint')
            + '}'
        )
        with self.assertRaises(AidError) as problem:
            compile_source(namespace)
        self.assertEqual([n.token.spelling for n in problem.exception.notes], ['line', 'pixel'])
        self.assertIn('graphics::pixel', problem.exception.notes[1].message)
        m = compile_source(PAINT)
        (paint,) = report(m, 'paint')
        self.assertEqual((paint['depth'], paint['calls'], paint['steps']), (2, 83160, 83160))
        self.assertEqual(paint['limits'], dict(calls=CAP, walk=CAP, depth=32, steps=16_777_216))
        self.assertEqual(paint['sites'][1]['unit_calls'], 385)
        self.assertEqual(paint['sites'][1]['unit_steps'], 384)
        self.assertIn('uses [compute, write(img)]', render(m.procs['paint'], m.graphs['paint']))
        meta = describe(m)['procedures'][0]
        self.assertEqual((meta['execution_profile'], meta['call_limit']), ('compute', 83160))
        with self.assertRaisesRegex(ValueError, 'no matching'):
            report(m, 'missing')

    def test_boundaries_still_fail_before_attempting_a_proof(self):
        with patch('solver_bridge.solve') as issue, self.assertRaises(AidError) as err:
            compile_source(NESTED.replace('216', str(CAP)).replace('384', str(CAP)))
        self.assertEqual(err.exception.code, 'E79')
        self.assertIn('1099511627776 calls', err.exception.message)
        issue.assert_not_called()
        (tile,) = report(compile_source(NESTED), 'tile')
        self.assertEqual(tile['sites'][-1]['factors'], [216, 384])
        self.assertEqual(tile['calls'], 82_944)
        self.assertEqual(tile['steps'], 83_160)

    def test_zero_trip_and_retry_copies(self):
        m = compile_source(SMALL)
        (small,) = report(m, 'small')
        self.assertEqual(small['calls'], 8)
        self.assertEqual([row['copies'] for row in small['sites']], [4, 2, 1, 1])
        self.assertEqual(run(m, 'small', [3])['result'], 1)
        self.assertEqual(run(m, 'small', [7])['result'], 7)
        (row,) = report(compile_source(MODULE), 'app::calc')
        self.assertEqual(row['sites'][0]['callee'], 'app::leaf')

    def test_profile_requires_source_and_graph_agreement(self):
        m = compile_source(RECUR)
        callee = verify_graph(m.procs['step'], m.graphs['step'], m.target)
        for flag in (False, 1):
            with self.assertRaises(InvalidGraph):
                verify_graph(
                    replace(m.procs['main'], compute=flag), m.graphs['main'], m.target, {'step': callee}
                )
        m = compile_source(walk(CAP))
        with self.assertRaises(InvalidGraph):
            verify_graph(
                replace(m.procs['count'], compute=False),
                m.graphs['count'],
                m.target,
                {'leaf': verify_graph(m.procs['leaf'], m.graphs['leaf'], m.target)},
            )
        signal = compile_source('proc f(s:signal<u32>)->u32 uses[acquire(s)]{return acquire(s);}')
        with self.assertRaises(InvalidGraph):
            verify_graph(replace(signal.procs['f'], compute=True), signal.graphs['f'], signal.target)

    def test_specialization_abi_and_codegen(self):
        specialized = compile_source(specialize(SMALL, 'n', 8))
        self.assertTrue(next(iter(specialized.exports.values())).compute)
        for target in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
            new = compile_source(SMALL, target)
            old = compile_source(SMALL.replace('[compute]', '[]'), target)
            self.assertEqual(new.ir, old.ir)
            with self.assertRaises(ValueError):
                compare(new, interface(old))
