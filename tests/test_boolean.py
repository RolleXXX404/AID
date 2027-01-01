"""One-bit data, independent control flow and typed proof counterexamples."""

from dataclasses import replace
from itertools import product
from pathlib import Path
import json
import unittest

from abi import describe, interface
from abi_peer import compare
from casecheck import evaluate
from check import compile_source, compile_with_proofs
from flow import Compute, Ref, render
from flowcheck import InvalidGraph, verify_graph
from model import run
from mutation_model import arguments
from mutation_sites import Body
from postcheck import group_claims
from proof_reports import independent, outcomes
from semantic_verify import analyze, replay
from solver_bridge import SolverError, decode_model
from syntax import AidError

NOT = 'proc flip(x:bool)->boolean uses[] ensures[result!=x] {return !x;}'
FLAGS = (Path(__file__).resolve().parents[1] / 'examples/systems/flags.aid').read_text(encoding='ascii')
PUBLISH = """proc send(enabled:bool, q:slot<u32,1>, n:u32)->bool uses[publish(q) on true]
    ensures[result==enabled, result=>published(q) && q[0]==n,!result=>cancelled(q)]{
    guard enabled else cancel q->enabled;
    stage q[0]=n;
    publish q->enabled;
}"""
RETRY = """proc poll(s:signal<u32>)->bool uses[acquire(s)]
    ensures[reads(s) in 1..=4, result==(observed(s,reads(s)-1)!=0), !result=>reads(s)==4] {
    let mut done:bool=false;
    do limit 4 {done=acquire(s)!=0;} when !done exhausted return false;
    return done;
}"""
LOOP = """proc f(b:bool,n:u32)->bool uses[] ensures[result==b]{
    guard n<=256 else return b;
    let mut flag=b;
    for i in 0..n limit 256 invariant[i<=n,flag==b]{ flag=!!flag; }
    return flag;
}"""
CALL = """fn take(valid:bool)->bool requires[valid] ensures[!result]=!valid;
proc f(x:bool)->bool uses[] {guard x else return true;return take(x);}"""
PROBE = """proc f(x:u32)->u32 uses[]{
    guard !(x>=4) else return 9;
    return x+1;
}"""


def cases():
    for src in (FLAGS, NOT, LOOP, RETRY, CALL, PUBLISH, PROBE):
        yield src, 'OK'
    for name in ('bool', 'boolean'):
        base = f'proc f(x:{name},y:{name})->{name} uses[]'
        for expr, code in (
            ('true', 'OK'),
            ('false', 'OK'),
            ('!!x', 'OK'),
            ('x!=y', 'OK'),
            ('x==!y', 'OK'),
            ('when(x){true->y;false->!y;}', 'OK'),
            ('when(x){true,false->y;}', 'OK'),
            ('when(x){true->y;else->false;}', 'OK'),
            ('when{x->false;!y->true;else->x;}', 'OK'),
            ('when(x){true->y;}', 'E92'),
            ('when(x){true->y;true->x;}', 'E92'),
            ('when(x){true->y;1->x;else->false;}', 'E92'),
            ('x in 0..2', 'E12'),
            ('x+y', 'E12'),
            ('x<y', 'E12'),
            ('x&y', 'E12'),
            ('1', 'E10'),
            ('0', 'E10'),
            ('x==0', 'E10'),
            ('!1', 'E10'),
            ('u32(x)', 'E19'),
            ('bits(x,0,1)', 'E14'),
        ):
            yield base + '{return ' + expr + ';}', code
        yield base + '{let mut b=true;b=!b;return b;}', 'OK'
        yield base + '{let mut b=x;b+=y;return b;}', 'E82'
        yield base + '{let b=x;b=false;return b;}', 'E82'
        yield base + '{let b:bool=fit(x) else return false;return b;}', 'E19'
        yield base + '{let b=add_checked(x,y) else return false;return b;}', 'E12'
        yield base + ' ensures [result==x, x==true => result] {return x;}', 'OK'
        yield base + ' ensures [result==1] {return x;}', 'E71'
        yield base + ' ensures [result>x] {return x;}', 'E71'
    yield 'const A:bool=0;proc f()->bool uses[]{return A;}', 'E53'
    yield 'const A:bool=true;proc f()->u32 uses[]{return A;}', 'E12'
    yield 'const A:bool=true;proc f()->bool uses[]{return !A;}', 'OK'
    yield 'const A:bool=true;const B:boolean= A==false;proc f()->bool uses[]{return B;}', 'OK'
    yield 'const A:bool=true;proc f()->u32 uses[]{for i in 0..A {} return 0;}', 'E55'
    yield 'proc f()->u32 uses[]{for i in 0..true {} return 0;}', 'E55'
    yield 'const T:bool=true;proc f(a:view<u32,T>)->bool uses[]{return T;}', 'E55'
    yield 'proc f(a:loan view<u32,2>)->u32 uses[read(a)]{let b=slice(a,0,true);return b[0];}', 'E04'
    for kind, code in (('view', 'E70'), ('buffer', 'E71')):
        yield (
            f'proc f(a:loan {kind}<u32,2>)->u32 uses[read(a)] ensures [result==a[false]]{{return a[0];}}',
            code,
        )
    yield 'record R { ok:bool; } proc f()->u32 uses[]{return 0;}', 'E04'
    yield 'proc f(x:signal<bool>)->bool uses[acquire(x)]{return acquire(x);}', 'E04'
    yield 'proc f(a:view<bool,4>)->bool uses[read(a)]{return a[0];}', 'E04'
    yield 'proc f(n:u32)->u32 uses[]{return when(n){true,false->0;};}', 'E12'
    yield 'proc f(n:u32)->u32 uses[]{return when(n){0->1\nin 1..3->2\nelse->3};}', 'OK'
    yield 'proc f(x:bool)->bool uses[]{return when{x->true\n!x->false\nelse->x};}', 'OK'
    yield 'proc f(x:bool)->u32 uses[]{return x;}', 'E12'
    yield 'proc f(x:bool,a:view<u32,2>)->u32 uses[read(a)]{return a[x];}', 'E24'
    yield 'proc f(x:u32)->bool uses[]{return !x;}', 'E12'
    yield NOT.replace('!=', '=='), 'E72'
    yield PUBLISH.replace('on true', 'on 1'), 'E12'
    yield PUBLISH.replace('on true', 'on false'), 'E33'
    yield PUBLISH.replace('stage q[0]=n;', ''), 'E32'
    yield PUBLISH.replace('publish q->enabled', 'publish q->false'), 'E31'
    yield LOOP.replace('flag=!!flag', 'flag=!flag'), 'E88'
    yield CALL.replace('guard x', 'guard !x'), 'E76'
    yield CALL.replace('requires[valid]', 'requires[false]'), 'E75'
    yield RETRY.replace('when !done', 'when done'), 'E72'
    yield PROBE.replace('!(x>=4)', '!(x<4)'), 'E16'


class Boolean(unittest.TestCase):
    def test_decisions(self):
        for source, code in cases():
            with self.subTest(source=source):
                if code == 'OK':
                    compile_source(source)
                else:
                    with self.assertRaises(AidError) as err:
                        compile_source(source)
                    self.assertEqual(err.exception.code, code)

    def test_truth_tables_calls_and_interpreter_types(self):
        m = compile_source(FLAGS)
        for a, b in product((False, True), repeat=2):
            self.assertIs(run(m, 'toggle', [a])['result'], not a)
            self.assertIs(run(m, 'same', [a, b])['result'], a == b)
            self.assertEqual(run(m, 'choose', [b, 42, 99])['result'], 42 if b else 99)
        for n in (0, 1, 3, 4, 2**32 - 1):
            self.assertIs(run(m, 'classify', [n])['result'], n < 4)
        for bad in (0, 1, 'true', None, 0.0, {}):
            with self.assertRaises(ValueError):
                run(m, 'toggle', [bad])
        with self.assertRaises(ValueError):
            run(m, 'classify', [True])
        self.assertIn('-> bool', render(m.procs['toggle'], m.graphs['toggle']))

    def test_loop_retry_and_terminal_disposition(self):
        m = compile_source(LOOP)
        for bit, n in product((False, True), (0, 1, 5, 256, 257)):
            self.assertIs(run(m, 'f', [bit, n])['result'], bit)
        m = compile_source(RETRY)
        for samples in ([1], [0, 0, 0, 1], [0, 0, 0, 0]):
            obs = run(m, 'poll', [dict(reads=samples)])
            self.assertIs(obs['result'], samples[-1] != 0)
            self.assertEqual(obs['events'], [['acquire', 's']] * len(samples))
        m = compile_source(PUBLISH)
        for bit in (False, True):
            out = run(m, 'send', [bit, dict(row=[2], tail=3, next=4), 5])
            self.assertIs(out['result'], bit)
            q = out['slots']['q']
            self.assertEqual((q['row'], q['tail']), ([5], 4) if bit else ([2], 3))

    def test_solver_and_replay(self):
        for group in (1, 8):
            with group_claims(group):
                _, proofs = compile_with_proofs(FLAGS)
                self.assertIn('(declare-const p0 Bool)', proofs[0].query)
                for src in (NOT.replace('!=', '=='), CALL.replace('guard x', 'guard !x')):
                    with self.assertRaises(AidError) as error:
                        compile_source(src)
                    witness = error.exception.counterexample
                    self.assertEqual(witness['cause'], 'false')
                    if error.exception.code == 'E72':
                        args = arguments(compile_source(NOT).exports['flip'], witness['inputs'], {})
                        out = run(compile_source(NOT), 'flip', args)
                        self.assertEqual(str(out['result']).lower(), witness['result'])
                    else:
                        self.assertEqual(error.exception.code, 'E76')
                        self.assertEqual(witness['arguments'], {'valid': 'false'})

    def test_model_parser_is_strict_per_symbol(self):
        query = '(declare-const a Bool)\n(define-fun y () (_ BitVec 32) #x00000000)\n(define-fun ret () Bool (not a))\n'
        valid = '((y #x00000000) (a false) (ret true))'
        self.assertEqual(decode_model(query, ['a', 'ret', 'y'], valid), dict(a=0, ret=1, y=0))
        for bad in ['#x00000001', '1', 'True', 'false true', 'truex', '0', '']:
            with self.assertRaises(SolverError):
                decode_model(query, ['a', 'ret', 'y'], valid.replace('true', bad))
        with self.assertRaises(SolverError):
            decode_model(query, ['a', 'ret', 'y'], valid.replace('#x00000000', 'false'))

    def test_outcome_codes_and_typed_assumptions(self):
        report = outcomes(RETRY)
        self.assertEqual(report['status'], 'complete')
        for item, bit in zip(report['results'], (False, True), strict=True):
            self.assertIs(item['code'], bit)
            reads = item['signals']['s']
            self.assertEqual((reads['min']['reads'], reads['max']['reads']), (1 if bit else 4, 4))
        with self.assertRaises(ValueError):
            outcomes(RETRY, codes=[0])
        self.assertEqual(independent(NOT, secret=['x'])['status'], 'different')
        restricted = independent(NOT, secret=['x'], assume=['x==true'])
        self.assertEqual(restricted['status'], 'UNKNOWN')
        for bad in ('x==1', 'x<true'):
            with self.assertRaises(ValueError):
                independent(NOT, secret=['x'], assume=[bad])

    def test_typed_generation_admission_and_mutation(self):
        module = NOT + ' proc permit(x:bool)->bool uses[]{return x;}'
        result = evaluate(module.encode(), 'flip', count=2, where=['permit'])
        self.assertEqual(result['checked'], 2)
        self.assertTrue(
            all(row['args'] == [True] and row['output']['result'] is False for row in result['cases'])
        )
        with self.assertRaises(ValueError):
            evaluate(module.encode(), 'flip', args=[1])
        with self.assertRaises(ValueError):
            evaluate(module.encode(), 'flip', ranges={'x': (0, 2)})
        for src, want in (
            (NOT.replace('return !x', 'return!x'), 'contract_rejected'),
            (CALL, 'contract_rejected'),
            ('proc g(x:double)->u32 uses[fp]{ if x>0.5{return 1;}return 0;}', 'different'),
        ):
            result = analyze(src, operators=['invert'])
            self.assertEqual(result['counts'][want], 1)
            self.assertTrue(replay(result, result['mutations'][0]['id'], shrink_budget=5)['verified'])
        for suffix in ('0.5', '1.0', '1e2'):
            src = f'proc g(x:double)->u32 uses[fp]{{ if x>{suffix}{{return 1;}}return 0;}}'
            self.assertEqual(
                [x.operator for x in Body(src, compile_source(src), 'g').generate()], ['invert', 'boundary']
            )

    def test_abi_includes_only_typed_scalars(self):
        ref = interface(compile_source(FLAGS))
        for target in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
            m = compile_source(FLAGS, target)
            data = describe(m)
            self.assertEqual(data['version'], 8)
            self.assertEqual(data['constants'][0]['value'], 'true')
            a = data['procedures'][0]
            self.assertEqual(a['arguments'][0]['type'], 'bool')
            self.assertEqual(
                a['result'], dict(type='bool', extension=None if target == 'aarch64' else 'zeroext')
            )
            self.assertIn('_Bool toggle(_Bool p0)', interface(m, 'target-c'))
            if target != 'wasm32':
                self.assertIn('pub fn toggle(p0: bool) -> bool;', interface(m, 'rust'))
            compare(m, ref)
            a['result']['extension'] = 'signext'
            with self.assertRaises(ValueError):
                compare(m, json.dumps(data))
        self.assertEqual(describe(compile_source(PROBE))['version'], 1)

    def test_independent_graph_rejects_noncanonical_data(self):
        m = compile_source(NOT)
        p = m.procs['flip']
        graph = m.graphs['flip']
        first = graph.blocks[0]
        (op,) = first.instructions
        self.assertIsInstance(op, Compute)
        for bad in (Ref(2, 1), Ref(-1, 1), Ref(1, 32), Ref(True, 1)):
            with self.assertRaises(InvalidGraph):
                verifier = replace(first, instructions=(replace(op, args=(bad,)),))
                verify_graph(p, replace(graph, blocks=(verifier,)), m.target)
