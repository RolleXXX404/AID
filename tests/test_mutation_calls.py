"""Call evidence uses the definition's fully qualified name, including aliases."""

from copy import deepcopy
import unittest

from mutation_model import Inconclusive
from semantic_verify import analyze, replay

PRIVATE = """module hw {
    fn s(n: u32) -> u32
        requires [n < 4] = n;

    pub proc f(x: u32) -> u32 uses [] {
        guard x < 4 else return 0;
        return s(x);
    }
}
"""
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

    def test_call_after_an_abstract_return_is_still_inconclusive(self):
        src = PRIVATE.replace('module hw {', 'module hw {\n    fn identity(n:u32)->u32=n;')
        src = src.replace('guard x < 4', 'let before=identity(x); guard x < 4')
        report = analyze(src, operators=['invert'])
        self.assertEqual(report['status'], 'UNKNOWN')
        self.assertEqual(report['counts']['UNKNOWN'], 1)
        self.assertEqual(report['mutations'][0]['frontends']['python']['code'], 'E76')


if __name__ == '__main__':
    unittest.main()
