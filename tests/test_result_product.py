"""Result selection must not weaken checked products or lazy definedness."""

from unittest import TestCase
from unittest.mock import patch

from check import compile_source, compile_with_proofs
from model import run
from postcheck import Obligations
from syntax import AidError
import solver_bridge


def simple(w, item, *, body=None):
    if body is None:
        body = 'guard x <= 16 else return 0; guard y <= 64 else return 0; return x;'
    return f'proc f(x:u{w},y:u{w})->u{w} uses [] ensures [{item}] {{ {body} }}'


def result_cases():
    for w in (32, 64):
        for clause in (
            'result*y<=1024',
            'y*result<=1024',
            'result*result<=256',
            'result>0 => y*result==y*x',
            'result==0 || x*y==result*y',
        ):
            yield simple(w, clause), 'OK'
        yield simple(w, 'result*y<1024'), 'E72'
        yield simple(w, 'result!=0 => result*y==x*y', body='guard x<=16 else return 0; return x;'), 'E72'
        yield simple(w, 'result==0 => result*(x+1)==0'), 'E72'
        yield simple(w, 'x < ' + str((1 << w) - 1) + ' => result==0 => (x+1)*result==0'), 'OK'
        yield simple(w, 'result==0 => result*(x+1)==0', body='return 0;'), 'E72'
        yield (
            simple(w, 'result*(x&15)<=225', body='if x==0{return 0;} if y==0{return x&15;} return y&15;'),
            'OK',
        )
        yield (
            simple(w, 'result*(x&15)==0', body='if x==0{return 0;} if y==0{return x&15;} return y&15;'),
            'E72',
        )


class ResultProductTests(TestCase):
    def test_examples(self):
        for src, expected in result_cases():
            with self.subTest(source=src):
                if expected == 'OK':
                    compile_source(src)
                else:
                    with self.assertRaises(AidError) as error:
                        compile_source(src)
                    self.assertEqual(error.exception.code, expected)

    def test_projection_is_proved_even_without_other_claims(self):
        for width in (32, 64):
            src = simple(width, 'y*result<=1024')
            checked, (proof,) = compile_with_proofs(src)
            self.assertIn(f'(ite (= ret (_ bv0 {width})) (_ bv0 {width}) (bvmul p1 p0))', proof.query)
            self.assertIn('(= ret p0)', proof.query)
            self.assertIn(f'((_ zero_extend {width}) p1)', proof.query)
            self.assertEqual(proof.query.count(solver_bridge.PRODUCT_CHECK), 1)
            with patch.object(Obligations, 'result_product', return_value=None):
                ordinary, (original,) = compile_with_proofs(src)
            self.assertNotEqual(proof.query, original.query)
            self.assertEqual(checked.ir, ordinary.ir)
            for args in ([0, 0], [16, 64], [16, 65], [17, 0], [(1 << width) - 1, 1]):
                self.assertEqual(run(checked, 'f', args), run(ordinary, 'f', args))

    def test_zero_product_still_needs_two_defined_operands(self):
        for w in (32, 64):
            for src in (
                simple(w, 'result==0 => result*(x+1)==0'),
                simple(w, 'result==0 => (x+1)*result==0'),
                simple(
                    w,
                    'result*y<=1024',
                    body=f'guard x=={(1 << w) - 1} else return 0; guard y==2 else return 0; return x;',
                ),
            ):
                with self.assertRaises(AidError) as err:
                    compile_source(src)
                ex = err.exception
                self.assertEqual((ex.code, ex.counterexample['cause']), ('E72', 'undefined'))
                self.assertEqual(int(ex.counterexample['inputs']['x']), (1 << w) - 1)
            with self.assertRaises(AidError) as err:
                compile_source(simple(w, 'y*result<1024'))
            self.assertEqual(err.exception.counterexample['cause'], 'false')
            self.assertEqual(err.exception.counterexample['inputs'], dict(x='16', y='64'))

    def test_multiple_outputs_or_literal_factors_keep_the_ordinary_product(self):
        for src in (
            simple(32, 'result*(x&15)<=225', body='if x==0{return 0;} if y==0{return x&15;} return y&15;'),
            simple(32, 'result*64<=1024'),
            simple(32, 'result*%y<=1024'),
        ):
            _, (proof,) = compile_with_proofs(src)
            self.assertIn('(bvmul ret ', proof.query)
            self.assertNotIn('(ite (= ret ', proof.query)

    def test_solver_budget_is_terminal(self):
        with patch('solver_bridge.solve', side_effect=solver_bridge.Unknown(0, 'time limit')) as solve:
            with self.assertRaises(AidError) as err:
                compile_source(simple(32, 'result*y<=1024'))
            self.assertEqual(err.exception.code, 'E74')
            self.assertEqual(solve.call_count, 1)
