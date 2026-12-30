"""Retain the complete FP goal when Boolean preprocessing alone is insufficient."""

from unittest.mock import patch
import unittest

from check import compile_source, compile_with_proofs
from model import run
from postcheck import group_claims
from syntax import AidError
from test_unknown_profile import snapshot
import unknown_profile
import solver_bridge


def scaled(width, target):
    return f"""proc scaled(x:f{width})->{target} uses[fp]
        ensures[!fits_{target}(x*2.0)=>result==0,
                fits_{target}(x*2.0)=>result=={target}(x*2.0)] {{
            let y:{target}=fit(x*2.0) else return 0;
            return y;
        }}"""


def cases():
    for width in (32, 64):
        for target in ('u32', 'i32', 'i64', 'u64'):
            source = scaled(width, target)
            yield source, 'OK'
            yield source.replace('return 0', 'return 1'), 'E72'
            yield source.replace('return y;', 'return y+%1;'), 'E72'


class PreprocessTests(unittest.TestCase):
    def test_both_failures_reproduce_in_the_model(self):
        for width in (32, 64):
            for target in ('u32', 'i32', 'u64', 'i64'):
                src = scaled(width, target)
                original, (proof,) = compile_with_proofs(src)
                self.assertEqual(proof.query.count(solver_bridge.FP_CAST_CHECK), 2)
                for i, text in enumerate(
                    (src.replace('return 0', 'return 1'), src.replace('return y;', 'return y+%1;')), 1
                ):
                    with group_claims(8), self.assertRaises(AidError) as caught:
                        compile_source(text)
                    self.assertEqual(caught.exception.code, 'E72')
                    error = caught.exception.counterexample
                    self.assertEqual((error['condition'], error['cause']), (i, 'false'))
                    arg = [error['inputs']['x']]
                    actual = compile_source(text[: text.index('ensures')] + text[text.index('{') :])
                    observed = run(actual, 'scaled', arg)['result']
                    self.assertEqual(observed, int(error['result']))
                    self.assertNotEqual(run(original, 'scaled', arg)['result'], observed)

    def test_unknown_stays_a_single_failure_and_old_transcripts_are_readable(self):
        src = scaled(32, 'u32')
        with patch('solver_bridge.solve', side_effect=solver_bridge.Unknown(1, 'budget')) as solve:
            with self.assertRaises(AidError) as caught:
                compile_source(src)
        self.assertEqual(caught.exception.code, 'E74')
        solve.assert_called_once()
        data = snapshot(src, index=1, group=1)
        self.assertEqual(unknown_profile.context(data)[2], solver_bridge.FP_CAST_CHECK)
        archived = data.replace(solver_bridge.FP_CAST_CHECK.encode(), solver_bridge.FP_CHECK.encode())
        self.assertEqual(unknown_profile.context(archived)[2], solver_bridge.FP_CHECK)
        with self.assertRaises(ValueError):
            unknown_profile.context(data.replace(b'fail-if-undecided', b'fail'))

    def test_ordinary_profiles_keep_their_commands(self):
        selector = solver_bridge.check_command
        marker = '(set-logic QF_FPBV)\n'
        product = '(fp.mul RNE x y)'
        cast = '((_ fp.to_ubv 32) RTZ a)'
        for op in ('', product, cast):
            self.assertEqual(selector(marker + op), solver_bridge.FP_CHECK)
        self.assertEqual(selector(marker + product + cast), solver_bridge.FP_CAST_CHECK)
        self.assertEqual(selector('(set-logic QF_BV)\n'), '(check-sat)')
