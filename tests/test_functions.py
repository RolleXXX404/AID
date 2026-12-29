"""Call-site obligations, function encapsulation and proof-boundary controls."""

from dataclasses import replace
import gc
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
import weakref

from abi import describe, interface
from bundle import generate
from check import compile_source, compile_with_proofs, ModuleErrors
from flow import Ref
from flowcheck import InvalidGraph, function_bounds, verify_graph
from incremental import ObjectSession
from model import run
from specialize import specialize
from syntax import AidError

EXAMPLES = Path(__file__).resolve().parents[1] / 'examples/systems'
CALLS = (EXAMPLES / 'calls.aid').read_text(encoding='ascii')
MAX = 2**32 - 1
BAD = CALLS.replace('guard n <= 0xffff_fffd', 'guard n <= 0xffff_fffe')

CHAIN = 'fn f0()->u32=1;' + ''.join(f'fn f{i}()->u32=f{i - 1}();' for i in range(1, 33))
TREE = 'fn t0()->u32=1;' + ''.join(f'fn t{i}()->u32=t{i - 1}() +% t{i - 1}();' for i in range(1, 16))


def deep_expression():
    # 126 binary nodes, a call, and its parameter use exactly 128 levels.
    tail = ' | 0' * 126
    header = '(buf:loan view<u32,1>,x:u32)->u32 uses[read(buf)]'
    base = 'fn read0' + header + ' = buf[0] ^ x;'
    functions = ''.join(f'fn read{i}{header} = read{i - 1}(&buf,x){tail};' for i in range(1, 32))
    caller = (
        'proc deep_read(a:view<u32,1>,s:signal<u32>)->u32 uses[read(a),acquire(s)]{'
        f'let first = read31(&a,acquire(s)){tail};return first +% acquire(s);}}'
    )
    return base + functions + caller


def deep_blocks():
    prefix = 'guard n!=0 else {' * 40
    suffix = '}return n;' * 40
    functions = ''.join(f'fn f{i}(n:u32)->u32{{{prefix}return f{i - 1}(n);{suffix}}}' for i in range(1, 32))
    return 'fn f0(n:u32)->u32=1;' + functions + 'proc deep_return(n:u32)->u32 uses[]{return f31(n);}'


def budget_cases():
    for tail, status in (
        ('ensures [result==2] {return f32();}', 'E79'),
        ('{return f32()+1;}', 'E79'),
        ('{for i in 0..0 {let a=f32();}return 0;}', 'E79'),
        ('{for i in 0..0 {let a=f31();}return 0;}', 'OK'),
        ('{if x==0 {return f32();}return 0;}', 'E79'),
    ):
        yield CHAIN + 'proc g(x:u32)->u32 uses[] ' + tail, status
    # t15 costs 65,535 including the call. Charge both arms even if
    # execution can choose only one, but discard a checked zero-trip body.
    for body, status in (
        ('return t15() +% t0();', 'OK'),
        ('return t15() +% t0() +% t0();', 'E79'),
        ('if x==0 {return t15();}return t0();', 'OK'),
        ('if x==0 {return t15();}return t0() +% t0();', 'E79'),
        ('for i in 0..0 {let a=t15();}return t15() +% t0();', 'OK'),
        ('let a=t15();for i in 0..0 {let b=t0() +% t0();}return a;', 'E79'),
    ):
        yield TREE + 'proc g(x:u32)->u32 uses[]{' + body + '}', status


def call_cases():
    yield from budget_cases()
    yield deep_expression(), 'OK'
    yield deep_blocks(), 'OK'
    loans = (
        'const ZERO:u32=0; enum K:u32{A=0;} struct R{x:u32;} '
        'fn f(v:loan view<u32,2>,r:loan R,n:u32)->u32 uses[read(v),read(r)] requires '
    )
    for key in ('v', 'r'):
        for expr in ('X==0', '0==X', 'X==ZERO', 'ZERO==X', 'X==K.A', 'K.A==X', '0==X && n==0'):
            yield loans + '[' + expr.replace('X', key) + '] = 0;', 'E70'
    yield loans + '[n<2 && r.x==0 && v[0]==ZERO] = v[n];', 'OK'
    yield loans + '[n<=2 && r.x==0 && v[0]==ZERO] = v[n];', 'E24'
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
    def test_completed_calls_release_the_module_without_cyclic_gc(self):
        def batch():
            module = compile_source('fn f(x:u32)->u32=x;proc g(n:u32)->u32 uses[]{return f(f(n));}')
            reference = weakref.ref(module)
            for value in range(32):
                self.assertEqual(run(module, 'g', [value])['result'], value)
            return reference

        enabled = gc.isenabled()
        try:
            gc.disable()
            reference = batch()
            self.assertIsNone(reference())
        finally:
            if enabled:
                gc.enable()

    def test_word_arguments_keep_validation_and_rows_keep_isolation(self):
        source = (
            'enum K:u32{A=2;} struct R{field:K;} '
            'proc word(k:K)->K uses[]{return k;} '
            'proc cell(r:R)->K uses[read(r)]{return r.field;}'
        )
        module = compile_source(source)
        with patch('model.deepcopy', side_effect=AssertionError('copied scalar inputs')):
            for value in (2, 'K.A'):
                self.assertEqual(run(module, 'word', [value])['result'], 2)
            for value in (1, 1 << 32, 'K.B'):
                with self.assertRaises(ValueError):
                    run(module, 'word', [value])
        row = {'field': 'K.A'}
        self.assertEqual(run(module, 'cell', [row])['result'], 2)
        self.assertEqual(row, {'field': 'K.A'})

    def test_composed_depth_preserves_arguments_and_loan_reads(self):
        source = deep_expression()
        module = compile_source(source)
        limit = sys.getrecursionlimit()
        args = [[12], {'reads': [9, 17]}]
        result = run(module, 'deep_read', args)
        self.assertEqual(sys.getrecursionlimit(), limit)
        self.assertEqual(result['result'], (12 ^ 9) + 17)
        self.assertEqual(result['events'], [['acquire', 's'], ['read', 'a', 0], ['acquire', 's']])
        self.assertEqual(run(module, 'deep_read', [[12], 9])['result'], 14)
        with self.assertRaisesRegex(ValueError, 'missing an acquire'):
            run(module, 'deep_read', [[12], {'reads': [9]}])
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / 'deep.aid'
            path.write_text(source, encoding='ascii')
            command = [
                sys.executable,
                '-B',
                EXAMPLES.parents[1] / 'aidc.py',
                'run',
                path,
                '--proc',
                'deep_read',
                '--args',
                json.dumps(args),
            ]
            self.assertEqual(json.loads(subprocess.check_output(command, timeout=30)), result)

    def test_composed_block_depth_and_early_returns(self):
        module = compile_source(deep_blocks())
        self.assertEqual(run(module, 'deep_return', [0])['result'], 1)
        self.assertEqual(run(module, 'deep_return', [7])['result'], 7)

    def test_interpreter_rejects_an_unchecked_call_cycle(self):
        module = compile_source('fn inner()->u32=1; proc g()->u32 uses[]{return inner();}')
        module.procs['inner'] = replace(module.procs['inner'], body=module.procs['g'].body)
        with self.assertRaisesRegex(AssertionError, 'call budget'):
            run(module, 'g', [])

    def test_bad_loan_requirement_does_not_abort_independent_diagnostics(self):
        source = (
            'fn f(v:loan view<u32,1>)->u32 uses[read(v)] requires [v==0]=0;\n'
            'proc g(n:u32)->u32 uses[]{return n+1;}'
        )
        with patch('solver_bridge.solve') as solve:
            with self.assertRaises(ModuleErrors) as failed:
                compile_source(source, keep_going=True)
            solve.assert_not_called()
        errors = [(e.code, e.token.line, e.token.s) for e in failed.exception.errors]
        self.assertEqual(errors, [('E70', 1, 'v'), ('E16', 2, '+')])

    def test_budget_is_checked_before_proof_and_recomputed_on_the_graph(self):
        source = CHAIN + 'proc g()->u32 uses[] ensures [result==0]{return f32();}'
        with patch('solver_bridge.solve') as solve:
            with self.assertRaisesRegex(AidError, 'E79'):
                compile_source(source)
            solve.assert_not_called()
        module = compile_source(source.replace('return f32();', 'return f31() & 0;'))
        g = module.graphs['g']
        (block,) = g.blocks
        call, mask = block.instructions
        forged = replace(call, resource='f32')
        module.graphs['g'] = replace(g, blocks=(replace(block, instructions=(forged, mask)),))
        with patch('solver_bridge.solve') as solve, patch('lower.Emitter') as emitter:
            with self.assertRaisesRegex(AidError, 'E79'):
                _ = module.ir
            solve.assert_not_called()
            emitter.assert_not_called()

    def test_summaries_do_not_leak_between_verification_passes(self):
        lib = 'fn lane(x:u32)->u32 ensures [result<4]=x & 3;'
        source = lib + 'proc g(x:u32)->u32 uses[]{return lane(x) + lane(x);}'
        with patch('flowcheck.function_bounds', wraps=function_bounds) as infer:
            module = compile_source(source)
            self.assertEqual(infer.call_count, 1)
            self.assertEqual(module.ir.count('call i32 @aid.fn.lane'), 2)
            self.assertEqual(infer.call_count, 2)
        helper = module.procs['lane']
        caller = module.procs['g']
        graph = module.graphs['g']
        other = verify_graph(helper, module.graphs['lane'], 'x86_64')
        for stale in (helper, other):
            with self.assertRaisesRegex(InvalidGraph, 'unverified call target'):
                verify_graph(caller, graph, module.target, {'lane': stale})
        module.procs['lane'] = replace(helper, ensures=())
        with self.assertRaisesRegex(InvalidGraph, 'outside 32 bits'):
            _ = module.ir

    def test_budget_includes_both_subtrees_but_not_discarded_calls(self):
        source = TREE + 'proc g()->u32 uses[]{for i in 0..0 {let a=t15();}return t15() +% t0();}'
        module = compile_source(source)
        (proc,) = describe(module)['procedures']
        self.assertEqual((proc['call_depth'], proc['call_limit']), (16, 65536))
        self.assertEqual([call['function'] for call in proc['calls']], ['t15', 't0'])
        self.assertEqual(run(module, 'g', [])['result'], 32769)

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
