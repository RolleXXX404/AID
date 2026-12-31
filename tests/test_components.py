"""The right inputs and the right fold are two independent obligations."""

from pathlib import Path
import unittest

from check import compile_source, compile_with_proofs
from model import run
from sumsq import require_sumsq
from syntax import AidError

EXAMPLE = Path(__file__).resolve().parents[1] / 'examples/arithmetic/components.aid'
SOURCE = EXAMPLE.read_text(encoding='ascii')
X = 'delta[0] = f32(b % 32) - f32(a % 32);'
Y = 'delta[1] = f32(b / 32) - f32(a / 32);'
CALL = 'return displacement(&delta, a, b);'
BAD_FOLD = SOURCE.replace('let term = v[k];', 'let term = v[0];')


def changes():
    yield SOURCE.replace(X, 'delta[0] = f32(a % 32) - f32(b % 32);'), 1
    yield SOURCE.replace(Y, 'delta[1] = delta[0];'), 2
    yield SOURCE.replace(CALL, 'return displacement(&delta, b, a);'), 1
    # Checking just the contents on return misses the corrupted argument.
    late = 'delta[1] = delta[0]; let old_result = displacement(&delta, a, b); ' + Y + ' return old_result;'
    yield SOURCE.replace(CALL, late), 2


def cases():
    yield SOURCE, 'OK'
    for text, _ in changes():
        yield text, 'E76'
    yield SOURCE.replace('else return -1.0;', 'else return -2.0;'), 'E72'
    yield BAD_FOLD, 'OK'


class ComponentTest(unittest.TestCase):
    def test_measurement_and_frame_conditions(self):
        module, proofs = compile_with_proofs(SOURCE)
        self.assertEqual([(p.entry_requirements, p.call_checks) for p in proofs], [(0, 0), (2, 0), (0, 2)])
        self.assertEqual(require_sumsq(module, ['norm2'])['norm2']['elements'], 2)
        for a, b in [
            (0, 131),
            (131, 0),
            (268, 268),
            (31, 992),
            (0, 1023),
            (0, 1024),
            (2**32 - 1, 1024),
            (1024, 23),
        ]:
            initial = [-70.0, 99.0]
            r = run(module, 'distance_squared', [a, b, initial])
            if max(a, b) >= 1024:
                self.assertEqual(r['result'], -1.0)
                self.assertEqual(r['objects']['delta'], initial)
                self.assertEqual(r['events'], [])
            else:
                ay, ax = divmod(a, 32)
                by, bx = divmod(b, 32)
                self.assertEqual(r['result'], (ax - bx) ** 2 + (ay - by) ** 2)
                self.assertEqual(r['objects']['delta'], [bx - ax, by - ay])

    def test_requirements_identify_the_bad_component_at_call_time(self):
        for text, clause in changes():
            with self.subTest(clause=clause), self.assertRaises(AidError) as err:
                compile_source(text)
            self.assertEqual(err.exception.code, 'E76')
            case = err.exception.counterexample
            self.assertEqual(
                (case['callee'], case['condition'], case['cause']), ('displacement', clause, 'false')
            )
            self.assertTrue({'a', 'b', 'v[0]', 'v[1]'} <= case['arguments'].keys())

    def test_good_arguments_do_not_certify_the_fold(self):
        m = compile_source(BAD_FOLD)
        self.assertEqual(run(m, 'distance_squared', [0, 131, [0, 0]])['result'], 18.0)
        with self.assertRaises(AidError) as err:
            require_sumsq(m, ['norm2'])
        self.assertEqual(err.exception.code, 'E73')

    def test_bypass_is_outside_the_contract(self):
        direct = SOURCE.replace(CALL, 'return norm2(&delta);').replace(Y, 'delta[1] = delta[0];')
        module, ps = compile_with_proofs(direct)
        self.assertEqual(ps[-1].call_checks, 0)
        require_sumsq(module, ['norm2'])
        self.assertEqual(run(module, 'distance_squared', [0, 131, [0, 0]])['result'], 18.0)
