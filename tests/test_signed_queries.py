"""Repeated signed division terms select a search strategy without changing the relation."""

from pathlib import Path
import unittest
from unittest.mock import patch

from check import compile_source, compile_with_proofs
from model import run
from postcheck import group_claims
import solver_bridge as solver
from syntax import AidError

CHECK = solver.DIVISION_CHECK
SIGNED = (Path(__file__).resolve().parents[1] / 'examples/arithmetic/signed.aid').read_text('ascii')


def example(w, op):
    x = SIGNED[SIGNED.index('proc residue64') : SIGNED.index('proc positive')]
    low = f'const LOW64:i{w} = {-(2 ** (w - 1))};\n'
    x = x.replace('long', f'i{w}').replace('d:i64', f'd:i{w}')
    if op == '/':
        x = x.replace('rem_checked', 'div_checked').replace('a % d', 'a / d')
    return low + x


class SignedQueries(unittest.TestCase):
    def test_select_only_for_equal_whole_terms(self):
        for op in ('bvsrem', 'bvsdiv'):
            first = f'(define-fun a () (_ BitVec 64) ({op} x y))\n'
            second = first.replace('fun a', 'fun b')
            text = '(set-logic QF_BV)\n' + first
            self.assertEqual(solver.check_command(text + second), CHECK)
            for other in (
                second.replace('x y', 'y x'),
                second.replace('64', '32'),
                second.replace(op, 'bvurem'),
                second.replace('x y', 'z y'),
            ):
                self.assertEqual(solver.check_command(text + other), '(check-sat)')
            product = text + '; aid: symbolic product\n' + second
            self.assertEqual(solver.check_command(product), solver.PRODUCT_CHECK)

    def test_signed_quotients_and_inequality(self):
        for size in (1, 8):
            with group_claims(size):
                for w in (32, 64):
                    for op in ('%', '/'):
                        text = example(w, op)
                        m, (proof,) = compile_with_proofs(text)
                        self.assertEqual(proof.query.count(CHECK), 2 if size == 1 else 1)
                        for a, b, div, rem in [
                            (-7, 3, -2, -1),
                            (7, -3, -2, 1),
                            (-7, -3, 2, -1),
                            (-(2 ** (w - 1)), -1, 0, 0),
                            (7, 0, 0, 0),
                            (0, 1, 0, 0),
                        ]:
                            self.assertEqual(
                                run(m, 'residue64', [a, b])['result'], div if op == '/' else rem
                            )
                        wrong = text.replace('=> result == a', '=> a != 7 || d != 3 || result != a')
                        with self.assertRaises(AidError) as err:
                            compile_source(wrong)
                        self.assertEqual(err.exception.code, 'E72')
                        self.assertEqual(err.exception.counterexample['condition'], 2)
                        self.assertEqual(err.exception.counterexample['inputs'], dict(a='7', d='3'))

    def test_unknown_stops_at_the_same_question(self):
        with patch('solver_bridge.solve', side_effect=solver.Unknown(1, 'budget')) as issued:
            with self.assertRaisesRegex(AidError, 'E74') as err:
                compile_source(example(64, '%'))
            self.assertEqual(issued.call_count, 1)
            self.assertEqual(err.exception.proof['strategy'], CHECK)
            self.assertEqual(err.exception.proof['query'], 2)

    def test_archive_requires_the_exact_prior_script(self):
        from hashlib import sha256
        from types import SimpleNamespace
        from mutation_model import Inconclusive, verify_recheck_stamp

        _, (proof,) = compile_with_proofs(example(64, '%'))
        base = proof.query.split('(push 1)')[0]
        pin = '(assert (= p1 (_ bv3 64)))\n'
        old = base + pin + '(push 1)\n(assert (not claim1))\n(check-sat)\n(pop 1)\n'
        archived = dict(bytes=len(old), queries=1, sha256=sha256(old.encode()).hexdigest())
        ob = SimpleNamespace(program=lambda: base, has_indexed_history=False)
        verify_recheck_stamp(archived, {}, ob, None, pin, 1)
        with self.assertRaises(Inconclusive):
            verify_recheck_stamp(archived, {}, ob, None, pin.replace('bv3', 'bv5'), 1)
