"""Call evidence uses the definition's fully qualified name, including aliases."""

from copy import deepcopy
from pathlib import Path
import unittest
from unittest.mock import patch

from mutation_model import Inconclusive
from semantic_verify import analyze, replay
from solver_bridge import SolverError, solve

LAB = Path(__file__).resolve().parents[1] / 'verification/lab'
PRIVATE = (LAB / 'ModuleCall.aid').read_text(encoding='ascii')
LOOP = (LAB / 'LoopCall.aid').read_text(encoding='ascii')
LIBRARY = """module board::hw {
    pub fn s(n:u32)->u32 requires [n==n, n<4]=n;
}
module other {
    pub fn s(n:u32)->u32 requires [n==n, n<4]=n;
}"""
CALLER = """proc f(x:u32)->u32 uses [] {
    guard x<4 else return 0;
    return CALL(x);
}"""


def callers():
    yield 'private', PRIVATE, 'hw::f', 'hw::s', 1
    yield 'qualified', LIBRARY + '\n' + CALLER.replace('CALL', 'board::hw::s'), 'f', 'board::hw::s', 2
    yield (
        'alias',
        LIBRARY + '\nuse board::hw::s as convert;\n' + CALLER.replace('CALL', 'convert'),
        'f',
        'board::hw::s',
        2,
    )
    nested = 'module api {use board::hw::s as convert;\npub ' + CALLER.replace('CALL', 'convert') + '\n}'
    yield 'imported', LIBRARY + '\n' + nested, 'api::f', 'board::hw::s', 2
    signals = """proc check_call(a:signal<u32>,b:signal<u32>)->u32 uses[acquire(a),acquire(b)] {
        let x=acquire(a);
        guard x<4 else return 0;
        let y=board::hw::s(x);
        let after=acquire(b);
        return y;
    }"""
    yield 'signals', LIBRARY + '\n' + signals, 'check_call', 'board::hw::s', 2


CHAIN = (LAB / 'CallPrefix.aid').read_text(encoding='ascii')
ABSTRACT = CHAIN.replace('ensures [result==n] = n', '= 0')
POST = """module hw {
    fn identity(n:u32)->u32 ensures [result==n] = n;
    pub proc f(x:u32)->u32 uses [] ensures [result==x] {
        let y=identity(x);
        guard y==0 else return x;
        return 0;
    }
}
"""


def chains():
    yield 'prior', CHAIN, 'E76', ['hw::identity']
    wide = CHAIN.replace('u32', 'u64').replace('<4', '<18446744073709551615')
    yield 'wide', wide, 'E76', ['hw::identity']
    yield 'nested', CHAIN.replace('identity(x)', 'identity(identity(x))'), 'E76', ['hw::identity'] * 2
    yield (
        'same-name',
        CHAIN.replace('let y=identity(x);', 'let before=bounded(0); let y=x;'),
        'E76',
        ['hw::bounded'],
    )
    yield 'post', POST, 'E72', ['hw::identity']
    signal = CHAIN.replace(
        'f(x:u32)->u32 uses []',
        'f(first:signal<u32>,later:signal<u32>)->u32 uses [acquire(first),acquire(later)]',
    )
    signal = signal.replace('identity(x)', 'identity(acquire(first))').replace(
        'return bounded(y);', 'let z=bounded(y); let unused=acquire(later); return z;'
    )
    yield 'signal', signal, 'E76', ['hw::identity']


def unrolled():
    yield 'first', PRIVATE.replace('return s(x);', 'for i in 0..2 {let v=s(x);} return 0;'), 1, 2
    yield 'second', LOOP, 2, 3
    retry = PRIVATE.replace(
        'return s(x);',
        'let mut y:u32=0; do {let v=s(y);y=x;} when y>=4 limit 2 exhausted return 7; return y;',
    )
    yield 'retry', retry, 2, 2


class CallTests(unittest.TestCase):
    def test_requirements_by_definition(self):
        for label, src, proc, callee, condition in callers():
            with self.subTest(case=label):
                report = analyze(src, proc=proc, operators=['invert'])
                self.assertEqual(report['status'], 'complete')
                self.assertEqual(report['procedure'], proc)
                (item,) = report['mutations']
                self.assertEqual(item['classification'], 'contract_rejected')
                self.assertEqual(item['frontends']['python']['code'], 'E76')
                trial = replay(report, item['id'])
                self.assertTrue(trial['verified'])
                proof = trial['counterexamples']['python']
                self.assertEqual(proof['failed_call'], callee)
                self.assertEqual(proof['recheck']['condition'], condition)
                self.assertGreaterEqual(int(proof['arguments']['n']), 4)
                self.assertEqual(proof['acquire_order'], ['a'] if label == 'signals' else [])

    def test_leaf_name_is_insufficient_and_coordinates_matter(self):
        _, src, proc, _, _ = next(c for c in callers() if c[0] == 'alias')
        report = analyze(src, proc=proc, operators=['invert'])
        for key, value in [
            ('callee', 's'),
            ('callee', 'other::s'),
            ('callee', 'convert'),
            ('callee', 'aidm_5_board_2_hw_1_s'),
            ('requirement_line', 5),
            ('arguments', {'n': '0'}),
            ('acquire_order', ['absent']),
        ]:
            with self.subTest(key=key, value=value):
                changed = deepcopy(report)
                item = changed['mutations'][0]
                item['frontends']['python']['counterexample'][key] = value
                with self.assertRaises((Inconclusive, ValueError)):
                    replay(changed, item['id'])

    def test_completed_helpers_before_a_violation(self):
        for label, src, code, names in chains():
            with self.subTest(case=label):
                report = analyze(src, operators=['invert'])
                self.assertEqual(report['status'], 'complete')
                (item,) = report['mutations']
                self.assertEqual(item['frontends']['python']['code'], code)
                self.assertEqual(item['classification'], 'contract_rejected')
                proof = replay(report, item['id'])['counterexamples']['python']
                prefix = proof['recheck']['completed_calls']
                self.assertEqual([x['callee'] for x in prefix], names)
                self.assertTrue(all(x['arguments']['n'] == x['result'] for x in prefix))
                if label == 'same-name':
                    self.assertEqual(prefix[0]['result'], '0')
                elif code == 'E76':
                    self.assertTrue(all(x['result'] == proof['arguments']['n'] for x in prefix))
                if label == 'signal':
                    self.assertEqual(proof['acquire_order'], ['first'])
                if label == 'wide':
                    self.assertEqual(prefix[0]['result'], str(2**64 - 1))
                prefix = item['counterexamples']['python']['recheck']['completed_calls']
                prefix[0]['result'] = str(int(prefix[0]['result']) ^ 1)
                with self.assertRaises(ValueError):
                    replay(report, item['id'])

    def test_skip_inactive_previous_call(self):
        src = CHAIN.replace('let y=identity(x);', 'if x==0 {return identity(x);} let y=x;')
        report = analyze(src, operators=['invert'])
        (item,) = [m for m in report['mutations'] if m['edits'][0]['original'] == '<']
        proof = replay(report, item['id'])['counterexamples']['python']
        self.assertEqual(proof['recheck']['completed_calls'], [])

    def test_interpreter_disagreement_never_confirms_a_failure(self):
        with patch('mutation_model._invoke', return_value={'result': 0, 'events': []}):
            report = analyze(CHAIN, operators=['invert'])
        self.assertEqual(report['status'], 'UNKNOWN')
        self.assertIn('differs from the replay model', report['mutations'][0]['reason'])

    def test_call_after_an_abstract_return_is_still_inconclusive(self):
        # A summary permits y >= 4, while the actual function always returns
        # zero. The guard inversion cannot reach the bad call in execution.
        report = analyze(ABSTRACT, operators=['invert'])
        self.assertEqual(report['status'], 'UNKNOWN')
        self.assertEqual(report['counts']['UNKNOWN'], 1)
        self.assertEqual(report['mutations'][0]['frontends']['python']['code'], 'E76')
        self.assertIn('concrete helper results', report['mutations'][0]['reason'])
        with self.assertRaises(Inconclusive):
            replay(report, report['mutations'][0]['id'])

    def test_expansion_budget_remains_unknown(self):
        with patch('mutation_model.MAX_HELPERS', 0):
            report = analyze(CHAIN, operators=['invert'])
            self.assertEqual(report['status'], 'UNKNOWN')
            self.assertIn('limit exceeded', report['mutations'][0]['reason'])

    def test_unrolled_call_uses_the_actual_failed_obligation(self):
        for label, source, index, total in unrolled():
            with self.subTest(case=label):
                report = analyze(source, operators=['invert'])
                item = report['mutations'][0]
                self.assertEqual(item['classification'], 'contract_rejected')
                proof = replay(report, item['id'])['counterexamples']['python']
                choice = proof['recheck']['expanded_call']
                self.assertEqual(
                    (choice['instance'], choice['instances'], choice['queries']), (index, total, index)
                )
                completed = proof['recheck'].get('completed_calls', [])
                self.assertEqual(len(completed), index - 1)
                self.assertTrue(all(call['result'] == '0' for call in completed))
                self.assertGreaterEqual(int(proof['arguments']['n']), 4)
                if label == 'second':
                    self.assertEqual(proof['acquire_order'], ['first', 'probe', 'probe'])
                item['counterexamples']['python']['recheck']['expanded_call']['instance'] = 3 - index
                with self.assertRaises(ValueError):
                    replay(report, item['id'])

    def test_wrong_earlier_or_later_copy_is_not_a_witness(self):
        def substitution(answer):
            def control(program, n, names):
                if names == ['coverage']:
                    if isinstance(answer, Exception):
                        raise answer
                    return answer
                return solve(program, n, names)

            return control

        first = next(unrolled())[1]
        # The first copy of LOOP gets zero. Conversely, in first the first
        # call already violates its contract, so a later copy is unreachable.
        for source, bad in [
            (LOOP, (0, {'coverage': 1})),
            (first, (1, {'coverage': 1})),
            (LOOP, None),
            (LOOP, SolverError('unknown')),
        ]:
            with (
                self.subTest(selection=bad),
                patch('mutation_model.solver_bridge.solve', side_effect=substitution(bad)),
            ):
                report = analyze(source, operators=['invert'])
                self.assertEqual(report['status'], 'UNKNOWN')
                self.assertEqual(report['counts']['contract_rejected'], 0)


if __name__ == '__main__':
    unittest.main()
