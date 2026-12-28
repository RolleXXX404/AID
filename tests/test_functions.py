"""Call-site obligations, function encapsulation and proof-boundary controls."""

from dataclasses import replace
from pathlib import Path
import unittest

from abi import describe, interface
from bundle import generate
from check import compile_source, compile_with_proofs, ModuleErrors
from flow import Ref
from flowcheck import InvalidGraph
from incremental import ObjectSession
from model import run
from specialize import specialize
from syntax import AidError

EXAMPLES = Path(__file__).resolve().parents[1] / 'examples/systems'
CALLS = (EXAMPLES / 'calls.aid').read_text(encoding='ascii')
MAX = 2**32 - 1
BAD = CALLS.replace('guard n <= 0xffff_fffd', 'guard n <= 0xffff_fffe')


def call_cases():
    yield CALLS, 'OK'
    yield BAD, 'E76'
    yield CALLS.replace('requires [x < LAST]', 'requires [x <= LAST]'), 'E16'
    yield CALLS.replace('x < LAST', 'x < LAST, x > LAST'), 'E75'
    yield CALLS.replace('x < LAST', 'result < LAST'), 'E75'
    yield CALLS.replace('x + 1]', 'x + 2]'), 'E72'
    yield CALLS.replace('x <= 0xffff_fffd', 'x <= 0xffff_fffe'), 'E76'
    yield CALLS.replace('result == x + 2', 'result == x + 1'), 'E72'
    yield CALLS.replace('successor(successor(x))', 'successor(x,1)'), 'E77'
    yield CALLS.replace('successor(successor(x))', 'next_pair(x)'), 'E78'
    yield CALLS.replace('successor(successor(x))', 'successor(x,)'), 'E72'
    yield CALLS.replace('successor(successor(x))', 'successor(bad)'), 'E13'
    yield CALLS.replace('n: u32', 'n: u64'), 'E12'
    yield CALLS.replace('n: u32', 'n: u32').replace('proc bump_checked', 'fn bump_checked'), 'OK'
    yield 'fn a(x:u32)->u32 = b(x);fn b(x:u32)->u32 = a(x);', 'E78'
    yield 'proc f(x:u32)->u32 uses[]{return x;}proc g()->u32 uses[]{return f(1);}', 'E78'
    yield 'proc f(x:u32)->u32 uses[] requires [x<20] {return x;}', 'E75'
    yield 'fn f(s:signal<u64>)->u64 uses[acquire(s)] = acquire(s);', 'E77'
    yield 'fn read_slot(s:slot<u32,1>)->u32 uses[publish(s) on 0] {cancel s->1;}', 'E77'
    yield 'fn f()->u32 = 1;proc g()->u32 uses[] ensures [result==f()] {return f();}', 'E70'
    yield 'fn f()->u32 = 1;proc g()->u32 uses[]{return f();}', 'OK'
    yield 'fn f(x:u32)->u32 requires [x<11]=x; proc g(x:u32)->u32 uses[]{return f(x);}', 'E76'
    yield (
        'fn f(x:u32)->u32 requires [x<11]=x; proc g(x:u32)->u32 uses[]{guard x<=10 else{return 11;}return f(x);}',
        'OK',
    )
    yield 'fn f(x:u32)->u32 requires [x<11]=x; proc g(x:u32)->u32 uses[]{return f(0);}', 'OK'
    yield 'fn f(x:u32)->u32 requires [x] = x;', 'E71'
    yield 'fn f(x:u32)->u32 requires [unknown<2]=x;', 'E70'
    yield (
        'fn f(x:u32)->u32 requires [x<10] ensures [result==x] = x; proc g(s:signal<u32>)->u32 uses[acquire(s)] {guard acquire(s)<10 else{return 0;} return f(acquire(s));}',
        'E76',
    )
    yield (
        'fn f(x:u64)->u64 requires [x<10] ensures [result==x] = x; proc g(s:signal<u64>)->u64 uses[acquire(s)] {let v=acquire(s); guard v<10 else{return 0;} return f(v);}',
        'OK',
    )
    yield 'fn f(x:u32)->u32 requires [x==0 || x>10] = x; proc g()->u32 uses[]{return f(10);}', 'E76'
    yield 'fn f(x:u32)->u32 requires [x==0 || x>10] = x; proc g()->u32 uses[]{return f(0);}', 'OK'
    yield 'fn f(x:u32)->u32 requires [x + 1 > x] = x; proc g()->u32 uses[]{return f(0xffffffff);}', 'E76'
    yield 'fn opaque(x:u32)->u32=x;proc g(x:u32)->u32 uses[] ensures [result==x]{return opaque(x);}', 'E72'
    yield (
        'enum Kind:u32{A=0;B=1;}fn f(x:Kind)->Kind ensures [result==x] = x;proc g(x:Kind)->Kind uses[] ensures [result==x]{return f(x);}',
        'OK',
    )
    yield 'enum Kind:u32{A=0;B=1;}fn f(x:Kind)->Kind = x;proc g()->Kind uses[]{return f(0);}', 'E55'
    yield 'fn f(x:u32)->u32 = x;proc g(x:u64)->u32 uses[]{return f(x);}', 'E12'
    yield 'fn f(x:u32)->u32 = x;proc g(x:u64)->u64 uses[]{return f(1);}', 'E12'
    for depth in (32, 33):
        chain = 'fn f0()->u32=1;' + ''.join(f'fn f{i}()->u32=f{i - 1}();' for i in range(1, depth))
        yield chain + f'proc g()->u32 uses[]{{return f{depth - 1}();}}', 'OK' if depth == 32 else 'E79'
    tree = 'fn f0()->u32=1;' + ''.join(f'fn f{i}()->u32=f{i - 1}() +% f{i - 1}();' for i in range(1, 17))
    yield tree, 'E79'


class CallTests(unittest.TestCase):
    def test_requirements_and_call_shapes(self):
        for i, (source, expected) in enumerate(call_cases()):
            with self.subTest(case=i):
                try:
                    compile_source(source)
                except AidError as ex:
                    self.assertEqual(ex.code, expected, ex)
                else:
                    self.assertEqual(expected, 'OK', source)

    def test_concrete_execution_and_internal_linkage(self):
        for target in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
            m = compile_source(CALLS, target)
            self.assertEqual(list(m.exports), ['bump_checked'])
            self.assertEqual(m.ir.count('define internal'), 2)
            self.assertEqual(m.ir.count('call '), 3)
            for x in (0, 1, 86, MAX - 3, MAX - 2, MAX - 1, MAX):
                self.assertEqual(run(m, 'bump_checked', [x])['result'], x + 2 if x <= MAX - 2 else x)
            with self.assertRaises(ValueError):
                run(m, 'successor', [MAX])
            d = describe(m)
            self.assertEqual(d['version'], 3)
            self.assertEqual(d['procedures'][0]['call_depth'], 2)
            self.assertEqual(d['procedures'][0]['call_limit'], 3)
            self.assertEqual(len(d['functions']), 2)
            if target != 'wasm32':
                self.assertNotIn('successor(', interface(m, 'c'))
                self.assertNotIn('fn successor', interface(m, 'rust'))

    def test_invalid_call_has_no_result(self):
        with self.assertRaises(AidError) as err:
            compile_source(BAD)
        witness = err.exception.counterexample
        self.assertEqual(witness['inputs'], dict(n=str(MAX - 1)))
        self.assertEqual(witness['arguments'], dict(x=str(MAX - 1)))
        self.assertNotIn('result', witness)
        self.assertEqual(witness['callee'], 'next_pair')

    def test_proof_program_and_bundle(self):
        m, proofs = compile_with_proofs(CALLS)
        self.assertEqual([x.call_checks for x in proofs], [0, 2, 1])
        self.assertEqual([x.conditions for x in proofs], [1, 3, 3])
        self.assertEqual([x.query.count('(check-sat)') for x in proofs], [2, 4, 3])
        for opt in (0, 2):
            files, report = generate(m, CALLS.encode(), opt, True)
            self.assertEqual(report['undefined_symbols'], [])
            for proof in proofs:
                self.assertEqual(files[f'proof-{proof.procedure}.smt2'], proof.query.encode())

    def test_recheck_graph_before_lowering(self):
        for change in (dict(resource='unknown'), dict(args=()), dict(args=(Ref(0, 64),))):
            m = compile_source(CALLS)
            graph = m.graphs['bump_checked']
            last = graph.blocks[-1]
            inst = replace(last.instructions[-1], **change)
            m.graphs['bump_checked'] = replace(
                graph, blocks=(*graph.blocks[:-1], replace(last, instructions=(inst,)))
            )
            with self.assertRaises(InvalidGraph):
                _ = m.ir
        m = compile_source(CALLS)
        graph = m.graphs['bump_checked']
        last = graph.blocks[-1]
        inst = replace(last.instructions[-1], args=(Ref(MAX, 32),))
        m.graphs['bump_checked'] = replace(
            graph, blocks=(*graph.blocks[:-1], replace(last, instructions=(inst,)))
        )
        with self.assertRaises(AidError) as ex:
            _ = m.ir
        self.assertEqual(ex.exception.code, 'E76')

    def test_checked_specialization_and_incremental(self):
        fixed = specialize(CALLS, 'n', 8)
        m = compile_source(fixed)
        self.assertEqual(run(m, 'bump_checked__n_8', [])['result'], 10)
        session = ObjectSession()
        self.assertEqual(session.compile(CALLS).symbols, ('bump_checked',))
        with self.assertRaises(AidError):
            session.compile(CALLS.replace('result == x + 1', 'result == x + 2'))

    def test_failing_helper_does_not_authorize_an_assumption(self):
        with self.assertRaises(ModuleErrors) as err:
            compile_source(CALLS.replace('x + 1]', 'x + 2]'), keep_going=True)
        self.assertEqual([e.code for e in err.exception.errors], ['E72', 'E78', 'E78'])
