"""FP profile isolation, single rounding, contracts and reproducible bit patterns."""

from dataclasses import replace
import json
from pathlib import Path
import math
import unittest
from unittest.mock import patch

from abi import interface, describe
from diagnostics import diagnostic
from abi_peer import compare
from check import compile_source, compile_with_proofs
from flow import Graph
from flowcheck import InvalidGraph, verify_graph
from model import run
from mutation_model import arguments, confirm_violation, paired
from proof_reports import independent, outcomes
import floatmath as fp
import solver_bridge
from syntax import AidError, lex

EXAMPLE = Path(__file__).resolve().parents[1] / 'examples/arithmetic/floating.aid'


def cases(w):
    t = f'f{w}'
    alias = 'float' if w == 32 else 'double'
    other = 'double' if w == 32 else 'float'
    start = f'proc f(x:{t},y:{alias})->{t} uses[fp]'
    for expr in (
        'x',
        '-x',
        'x+y',
        'x-y',
        'x*y',
        'x/y',
        'x/0.0',
        '-0.0',
        '1e-2',
        '0.25',
        '1.2_5e+0_2',
        'abs(x)',
        'sqrt(x)',
        '0.5*x+2',
        '1.0/2',
        '1/2.0',
        'x*2',
        f'{alias}(16777217)',
        f'{t}(-19)',
        f'{t}({other}(x))',
        'when {x < y -> y; else -> x;}',
    ):
        yield start + '{return ' + expr + ';}', 'OK'
    for pred in sorted(fp.PREDICATES):
        yield start + f'{{guard {pred}(x) else return 1;return 0;}}', 'OK'
    for op in ('==', '!=', '<', '>', '<=', '>='):
        yield start + f'{{if 0.0 {op} x {{return x;}}return y;}}', 'OK'
    for expr in ('x%y', 'x +% y', 'x&y', 'x<<y', 'x ^ y', 'x >> y', 'x *% y'):
        yield start + '{return ' + expr + ';}', 'E12'
    for expr in ('1e800', '1e-800', '1e4097', '0.' + '0' * 128 + '1'):
        yield start + '{return ' + expr + ';}', 'E10'
    for expr in ('0.0/0.0', '1.0/0.0'):
        yield f'const BAD:{t}={expr};' + start + '{return BAD;}', 'E18'
    yield start.replace('[fp]', '[]') + '{return x;}', 'E18'
    yield start.replace('[fp]', '[fp,fp]') + '{return x;}', 'E23'
    yield start.replace('y:' + alias, 'y:' + other) + '{return x+y;}', 'E55'
    yield start.replace('y:' + alias, 'y:i32') + '{return x+y;}', 'E55'
    yield start + '{return code(x);}', 'E55'
    yield start + '{return bits(x,0,1);}', 'E55'
    yield start + '{let r=mul_checked(x,y) else return 1; return r;}', 'E55'
    yield start + '{let mut n=x; n/=y; n+=x; return n;}', 'OK'
    yield f'proc f(a:view<u32,4>,x:{t})->u32 uses[fp,read(a)]{{return a[x];}}', 'E55'
    yield f'proc f(s:signal<u32>,x:{t})->u32 uses[fp,acquire(s)]{{return 0;}}', 'E18'
    yield f'proc f(s:slot<u32,1>,x:{t})->u32 uses[fp,publish(s) on 0]{{cancel s->1;}}', 'E18'
    yield f'proc f(s:receipt<u32,1>,x:{t})->u32 uses[fp,consume(s) on 0]{{retain s->1;}}', 'E18'
    yield f'const K:{alias}=1.5*2.0;' + start + '{return K;}', 'OK'
    yield f'const K:{alias}=1.5*2.0;proc f()->u32 uses[]{{let z=K;return 0;}}', 'E18'
    yield f'proc f(x:u64)->{alias} uses[fp]{{return {t}(x);}}', 'OK'
    yield f'proc f(x:i64)->{alias} uses[fp]{{return {t}(x);}}', 'OK'
    yield f'proc f(x:u32)->{alias} uses[fp]{{return {t}(x==0);}}', 'E55'
    yield f'proc f()->{t} uses[fp]{{return 16777217;}}', 'E10' if w == 32 else 'OK'
    yield f'proc f()->{t} uses[fp]{{return 9007199254740993;}}', 'E10'
    yield f'fn g(x:{alias})->{t} uses[fp] = -x;' + start + '{return g(y);}', 'OK'
    yield 'fn g(x:int)->int uses[fp]=x; proc f(x:int)->int uses[] {return g(x);}', 'E18'
    yield 'proc f(x:u32)->u32 uses[] ensures [1.0==1.0] {return x;}', 'E18'
    for expr, code in (
        ('result==x', 'E72'),
        ('is_nan(x) || result == x', 'OK'),
        ('is_nan(x) => result!=result', 'OK'),
        ('x!=x => is_nan(result)', 'OK'),
        ('is_zero(x) => result == -0.0', 'OK'),
        ('result%y==0', 'E71'),
        ('code(result)==0', 'E71'),
        ('is_finite(x) && x>1.0 => result<0.0', 'E72'),
        ('1e800==x', 'E71'),
    ):
        yield start + ' ensures [' + expr + '] {return x;}', code


class FloatTests(unittest.TestCase):
    def test_choice_precision_help_is_specific_to_decimal_branches(self):
        body = 'proc mix(t:f32,n:u32)->float uses[fp]{\nlet gain=when{n<2 -> 0.125;else -> -0.75;};\nreturn t*gain;}'
        compile_source(body.replace('let gain=', 'let gain:float='))
        for variant, inferred in (
            (body, True),
            (body.replace('let gain=', 'let gain:double='), False),
            (body.replace('-0.75', '-1e-110'), False),
            (body.replace('0.125', 'double(0.125)'), False),
            (body.replace('let gain=', 'let mut gain='), False),
            (body.replace('when{n<2 -> 0.125;else -> -0.75;}', '0.125'), False),
        ):
            with self.assertRaises(AidError) as caught:
                compile_source(variant)
            err = caught.exception
            data = json.loads(diagnostic('mix.aid', variant, err, 'json'))
            self.assertEqual((data['code'], data['line'], data['column']), ('E55', 3, 10))
            self.assertEqual('let gain: float' in data['help'], inferred)
            text = diagnostic('mix.aid', variant, err)
            self.assertIn(data['help'], text)
            self.assertNotIn('code(value)', text)
            self.assertNotIn('declared here', text)
            self.assertNotIn('with range', text)
            self.assertEqual(data['notes'][0]['line'], 2)

    def test_json_rounds_directly_at_the_boundary(self):
        source = 'proc f(x:float)->f32 uses[fp] {return x;}'
        args = json.loads('[1.0000000596046447753906250000000000000001]', parse_float=fp.DecimalInput)
        m = compile_source(source)
        self.assertEqual(fp.pack(run(m, 'f', args)['result'], 32), 0x3F800001)
        self.assertEqual(run(m, 'f', ['0x80000000'])['result'].hex(), '-0x0.0p+0')

    def test_fp_precondition_and_profile_boundary(self):
        template = (
            'fn pure(x:float)->float uses[fp] requires [is_finite(x)] ensures [result==x] = x; '
            'proc f(y:f32)->f32 uses[fp] {guard is_finite(y) else return 0; return pure(y);}'
        )
        self.assertEqual(run(compile_source(template), 'f', ['inf'])['result'], 0.0)
        with self.assertRaises(AidError) as caught:
            compile_source(template.replace('guard is_finite(y) else return 0;', ''))
        self.assertEqual(caught.exception.code, 'E76')
        raw = caught.exception.counterexample['arguments']['x']
        self.assertFalse(math.isfinite(fp.unpack(int(raw, 16), 32)))
        # A floating helper is still a floating effect when the calling
        # convention of the helper itself uses only integer arguments.
        src = 'fn g(x:i32)->i32 uses[fp] = x; proc f(y:i32)->i32 uses[fp] {return g(y);}'
        mod = compile_source(src)
        with self.assertRaises(InvalidGraph):
            verify_graph(
                replace(mod.procs['f'], fp=False),
                mod.graphs['f'],
                mod.target,
                {'g': verify_graph(mod.procs['g'], mod.graphs['g'], mod.target)},
            )

    def test_examples(self):
        for width in (32, 64):
            for src, expected in cases(width):
                with self.subTest(src=src):
                    try:
                        compile_source(src)
                    except AidError as ex:
                        self.assertEqual(ex.code, expected, str(ex))
                    else:
                        self.assertEqual(expected, 'OK')

    def test_literal_boundaries_and_negative_zero(self):
        text = '1.0000000596046447753906250000000000000001'
        self.assertEqual(fp.decimal(text, 32), 0x3F800001)
        self.assertEqual(fp.pack(float(text), 32), 0x3F800000)
        self.assertEqual(fp.decimal('1.000000178813934326171875', 32), 0x3F800002)
        self.assertEqual(
            fp.decimal('1.00000000000000011102230246251565404236316680908203125', 64), 0x3FF0000000000000
        )
        self.assertEqual(fp.decimal('1.40129846e-45', 32), 1)
        self.assertEqual(fp.decimal('4.94e-324', 64), 1)
        self.assertEqual(fp.decimal('-0.0', 32), 0x80000000)
        self.assertEqual(
            [t.s for t in lex('3..5 1.0..2 0x1e2 2E+2 9_e7 3e- 1_.0')],
            [
                '3',
                '..',
                '5',
                '1.0',
                '..',
                '2',
                '0x1e2',
                '2E+2',
                '9',
                '_e7',
                '3',
                'e',
                '-',
                '1',
                '_',
                '.',
                '0',
                '<eof>',
            ],
        )

    def test_exceptions_and_nonfusion(self):
        m = compile_source(EXAMPLE.read_text())

        def call(name, *a):
            return run(m, name, list(a))['result']

        self.assertEqual(call('divide', 1.0, -0.0), '-inf')
        self.assertEqual(call('divide', 0.0, 0.0), 'nan')
        self.assertEqual(call('divide', 'inf', 'inf'), 'nan')
        self.assertEqual(call('root', -1), 'nan')
        self.assertEqual(math.copysign(1, call('root', -0.0)), -1)
        self.assertEqual(math.copysign(1, call('negate', 0.0)), -1)
        self.assertEqual(call('classify', '0x7f800001'), 0)
        self.assertEqual(call('classify', '-inf'), 1)
        self.assertEqual(call('classify', '0x80000000'), 2)
        self.assertEqual(call('classify', '0x00000001'), 3)
        self.assertEqual(call('classify', '0x00800000'), 4)
        self.assertEqual(call('sum_samples', [1, 2, 3, 4, 5, 6, 7, 8]), 36.0)
        self.assertEqual(call('blend32', 1 + 2**-23, 1 - 2**-23, -1), 0.0)
        self.assertEqual(call('blend64', 1 + 2**-52, 1 - 2**-52, -1), 0.0)
        self.assertEqual(call('narrow', 'inf'), 'inf')
        self.assertEqual(call('rounded_once'), 1 + 2**-23)
        self.assertEqual(call('adjust', 0.25, 4.0), 1.125)
        self.assertEqual(run(m, 'finite_sample', ['nan', [-7.5]])['objects']['dst'], [-7.5])
        self.assertEqual(run(m, 'finite_sample', [0.75, [-7.5]])['objects']['dst'], [0.75])

    def test_ir_types_and_isolation(self):
        text = 'proc f(x:f32,y:float)->f32 uses[fp]{return x*y+0.25;}'
        m = compile_source(text, 'riscv64')
        self.assertIn('!"target-abi", !"lp64"', m.ir)
        self.assertNotIn('signext float', m.ir)
        self.assertIn('fmul float', m.ir)
        self.assertIn('fadd float', m.ir)
        self.assertNotIn('fast ', m.ir)
        self.assertIn('float f(float p0, float p1)', interface(m, 'c'))
        self.assertIn('p0: f32', interface(m, 'rust'))
        self.assertEqual(describe(m)['procedures'][0]['fp'], 'ieee-rne')
        compare(compile_source(text, 'x86_64'), interface(m))
        proc, graph = m.procs['f'], m.graphs['f']
        with self.assertRaises(InvalidGraph):
            verify_graph(replace(proc, fp=False), graph, m.target)
        (block,) = graph.blocks
        op, *rest = block.instructions
        with self.assertRaises(InvalidGraph):
            verify_graph(
                proc, Graph((replace(block, instructions=(replace(op, op='*%'), *rest)),)), m.target
            )

    def test_floating_model_is_not_an_unsigned_interval(self):
        # The below-zero arm of an IEEE comparison can execute. A branch
        # on NaN must never create a range proof for a later integer store.
        src = """proc f(x:float, buf:view<u32,1>)->u32 uses[fp,read(buf)]{
            let mut k:u32=0;
            if x < 0 {k=1;}
            return buf[k];
        }"""
        for predicate in ('x < 0', 'x != x', 'is_nan(x)', 'x > 0'):
            with self.assertRaises(AidError) as caught:
                compile_source(src.replace('x < 0', predicate))
            self.assertEqual(caught.exception.code, 'E24')

    def test_replay_nan_and_signed_zero(self):
        text = 'proc f(x:float)->float uses[fp]{return x;}'
        wrong = text.replace('uses[fp]', 'uses[fp] ensures[result==x]')
        m = compile_source(text)
        with self.assertRaises(AidError) as caught:
            compile_source(wrong)
        err = caught.exception
        args = arguments(m.procs['f'], err.counterexample['inputs'], {})
        self.assertEqual(run(m, 'f', args)['result'], 'nan')
        self.assertEqual(confirm_violation(wrong, m, 'f', err, args)['logic'], 'QF_FPBV')
        start = 'proc f(x:float)->float uses[fp] {'
        a = compile_source(start + 'return 0.0;}')
        b = compile_source(start + 'return -0.0;}')
        self.assertIn('result', paired(a, b, 'f', [1.0])['changed'])
        for expr, answer in (('1.0', 'independent'), ('0.0/0.0', 'UNKNOWN')):
            report = independent(start + 'return ' + expr + ';}', secret=['x'])
            self.assertEqual(report['status'], answer)
        observe = start + 'if x<0 {return 0.0;}return -0.0;}'
        self.assertEqual(independent(observe, secret=['x'])['status'], 'different')
        status = 'proc f(x:double)->u32 uses[fp]{if is_nan(x){return 1;} return 0;}'
        self.assertEqual(outcomes(status)['status'], 'complete')

    def test_logic_and_unknown(self):
        source = 'proc f(x:f64)->f64 uses[fp] ensures[is_nan(x)||result==x]{return x;}'
        m, (proof,) = compile_with_proofs(source)
        self.assertIn('fpa2bv', proof.query)
        self.assertEqual(proof.summary()['logic'], 'QF_FPBV')
        self.assertIn('double @f', m.ir)
        with patch('solver_bridge.solve', side_effect=solver_bridge.Unknown(0, 'budget')):
            with self.assertRaises(AidError) as err:
                compile_source(source)
        self.assertEqual(err.exception.code, 'E74')
        self.assertIn('QF_FPBV', err.exception.unproved_program)
