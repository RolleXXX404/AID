"""Checked width comparisons preserve signedness, definedness and the fallback."""

from itertools import product
from operator import ge, gt, le, lt
import unittest

from check import compile_source, compile_with_proofs
from model import run
from postcheck import group_claims
from syntax import AidError
from verification.arithmetic.difference_order import (
    RELATIONS,
    SHORTCUT,
    TYPES,
    declaration,
    fixture,
    update_cases,
)

ORDER = {'<': lt, '>': gt, '<=': le, '>=': ge}


def scalar(ty, op, shared):
    high = 'a' if shared else 'c'
    cond = f'a>=b && {high}>=d' if ty[0] == 'u' else 'a>=0 && b>=0 && c>=0 && d>=0'
    rule = f'a-b {op} {high}-d'
    args = ','.join(f'{x}:{ty}' for x in 'abcd')
    return (
        f'proc order({args})->bool uses[] ensures[{cond} => result==({rule})]'
        f'{{guard {cond} else return false;return {rule};}}'
    )


def replaced(ty, flag, early=True):
    """A full replacement followed by a comparison used verbatim in the contract."""
    given = (
        'a>=b && old(w.hi)>=old(w.lo)'
        if ty.startswith('u')
        else 'a>=0 && b>=0 && old(w.hi)>=0 && old(w.lo)>=0'
    )
    guard = given.replace('old(w.hi)', 'c').replace('old(w.lo)', 'd')
    result, condition, failure, success = (
        ('bool', 'result ==', 'false', 'return a-b<c-d;')
        if flag
        else ('u32', 'result==1 =>', '0', 'if a-b<c-d{return 1;}return 0;')
    )
    store = 'w.hi=a;w.lo=b;'
    check = f'guard {guard} else return {failure};'
    steps = store + check if early else check + store
    return (
        f'record Window{{hi:{ty};lo:{ty};}}'
        f'proc order(a:{ty},b:{ty},w:edit Window)->{result} uses[read(w),write(w)] '
        f'ensures[({given}) => ({condition} (w.hi-w.lo < old(w.hi)-old(w.lo)))]'
        '{let c=w.hi;let d=w.lo;'
        f'{steps}{success}}}'
    )


def comparison(ty, op, *, wrong=False, contract=True):
    def limits(c, d):
        terms = [f'{x}>=0 && {x}<8' for x in ('a', 'b', c, d)]
        if ty.startswith('u'):
            terms.extend((f'a>={d}', f'{c}>=b', f'{c}>={d}'))
        return ' && '.join(terms)

    before = limits('old(w.hi)', 'old(w.lo)')
    post = f' ensures[{before} => result==(w.hi-w.lo {op} old(w.hi)-old(w.lo))]' if contract else ''
    expr = f'when(upper){{true->a-d {op} c-d;false->c-b {op} c-d;}}'
    body = f'!({expr})' if wrong else expr
    return (
        declaration(ty) + post + '{let c=w.hi;let d=w.lo;'
        f'guard {limits("c", "d")} else return false;'
        'if upper{w.hi=a;}else{w.lo=b;}'
        f'return {body};}}'
    )


def edge(ty, *, wrapping=False, side='left', short=False):
    minimum = -(1 << (int(ty[1:]) - 1)) if ty[0] == 'i' else 0
    op = '-%' if wrapping else '-'
    lhs = f'w.hi {op} w.lo'
    rhs = f'old(w.hi) {op} old(w.lo)'
    # Equal minuends. Subtracting one from the minimum wraps to the maximum.
    if side == 'left':
        pin = f'!upper && a=={minimum} && old(w.hi)==a && b==1 && old(w.lo)==0'
        expr = f'{lhs} > {rhs}'
    else:
        pin = f'!upper && old(w.hi)=={minimum} && a==old(w.hi) && old(w.lo)==1 && b==0'
        expr = f'{lhs} < {rhs}'
    outer = 'true || ' if short else ''
    return (
        declaration(ty)
        + f' ensures[{outer}({pin} => {expr})]'
        + '{if upper{w.hi=a;}else{w.lo=b;}return true;}'
    )


def cases():
    for ty, flag, early in product(TYPES, (False, True), (False, True)):
        yield replaced(ty, flag, early), 'OK'
    for ty, op in product(TYPES, RELATIONS):
        for shared in (False, True):
            yield scalar(ty, op, shared), 'OK'
        yield comparison(ty, op), 'OK'
        yield comparison(ty, op, wrong=True), 'E72'
    for ty, side in product(TYPES, ('left', 'right')):
        yield edge(ty, side=side), 'E72'
        yield edge(ty, side=side, wrapping=True), 'OK'
        yield edge(ty, side=side, short=True), 'OK'
    for ty in TYPES:
        for left, right in (('-%', '-'), ('-', '-%'), ('-%', '-%')):
            yield fixture(ty, '<', left, right), 'OK'


class DifferenceOrder(unittest.TestCase):
    def test_only_read_only_joins_preserve_the_original_branch(self):
        for source, keep in update_cases():
            with self.subTest(source=source):
                _, (proof,) = compile_with_proofs(source)
                (self.assertRegex if keep else self.assertNotRegex)(proof.query, SHORTCUT)

    def test_scalar_order_keeps_the_direct_formula(self):
        for ty, op, shared in product(TYPES, RELATIONS, (False, True)):
            _, (proof,) = compile_with_proofs(scalar(ty, op, shared))
            self.assertNotRegex(proof.query, SHORTCUT)
        for ty, flag, early in product(TYPES, (False, True), (False, True)):
            _, (proof,) = compile_with_proofs(replaced(ty, flag, early))
            self.assertNotRegex(proof.query, SHORTCUT)

    def test_numeric_order_and_erasure(self):
        for ty, op in product(TYPES, RELATIONS):
            with self.subTest(ty=ty, op=op):
                m, (proof,) = compile_with_proofs(comparison(ty, op))
                self.assertEqual(m.ir, compile_source(comparison(ty, op, contract=False)).ir)
                self.assertRegex(proof.query, SHORTCUT)
                for args in product((0, 1, 4, 7), repeat=4):
                    a, b, c, d = args
                    admitted = ty.startswith('i') or a >= d and c >= b and c >= d
                    for upper in (False, True):
                        new = a - d if upper else c - b
                        expected = admitted and ORDER[op](new, c - d)
                        self.assertIs(run(m, 'order', [a, b, dict(hi=c, lo=d), upper])['result'], expected)

    def test_inverted_result_is_false(self):
        for ty, op in product(TYPES, RELATIONS):
            with self.subTest(ty=ty, op=op), self.assertRaises(AidError) as err:
                compile_source(comparison(ty, op, wrong=True))
            self.assertEqual(err.exception.code, 'E72')
            witness = err.exception.counterexample
            self.assertEqual(witness['cause'], 'false')
            a, b, c, d = (int(witness['inputs'][key]) for key in ('a', 'b', 'w.hi', 'w.lo'))
            new = a - d if witness['inputs']['upper'] == 'true' else c - b
            self.assertEqual(witness['result'], str(not ORDER[op](new, c - d)).lower())

    def test_overflow_is_undefined_even_when_the_low_bits_compare_true(self):
        for ty, side in product(TYPES, ('left', 'right')):
            with self.subTest(ty=ty, side=side), self.assertRaises(AidError) as err:
                compile_source(edge(ty, side=side))
            self.assertEqual(err.exception.code, 'E72')
            self.assertEqual(err.exception.counterexample['cause'], 'undefined')
            compile_source(edge(ty, side=side, wrapping=True))
            compile_source(edge(ty, side=side, short=True))

    def test_no_rewrite_for_wrapping_or_floating_subtraction(self):
        for ty in TYPES:
            for a, b in (('-%', '-'), ('-', '-%'), ('-%', '-%')):
                _, (proof,) = compile_with_proofs(fixture(ty, '<', a, b))
                self.assertNotRegex(proof.query, SHORTCUT)
        for ty in ('f32', 'f64'):
            text = fixture(ty, '<')
            _, (proof,) = compile_with_proofs(text)
            self.assertNotRegex(proof.query, SHORTCUT)

    def test_requires_matching_record_fields_at_opposite_times(self):
        sample = fixture('i32', '<')
        other = (
            sample.replace('w:edit Window', 'w:edit Window,v:edit Window')
            .replace('write(w)', 'write(w),read(v),write(v)')
            .replace('old(w.', 'old(v.')
        )
        for src in (
            sample.replace('old(w.hi)', 'w.hi'),
            sample.replace('old(w.hi) - old(w.lo)', 'w.hi - w.lo'),
            sample.replace('old(w.hi) - old(w.lo)', 'old(w.lo) - old(w.hi)'),
            sample.replace('w.lo', 'w.hi'),
            sample.replace('if upper{w.hi=a;}else{w.lo=b;}', 'w.hi=a;w.lo=b;'),
            sample.replace('return true;', 'w.hi=a;return true;'),
            sample.replace('if upper{w.hi=a;}else{w.lo=b;}', 'if upper{w.hi=a;w.lo=b;}'),
            other,
        ):
            with self.subTest(source=src):
                self.assertNotEqual(sample, src)
                _, (proof,) = compile_with_proofs(src)
                self.assertNotRegex(proof.query, SHORTCUT)

    def test_shared_contract_subexpressions_keep_their_own_versions(self):
        source = comparison('i64', '<')
        guard = source.split('ensures[')[1].split(' =>')[0]
        second = f'{guard} => result == (old(w.hi)-old(w.lo) > w.hi-w.lo)'
        mixed = source.replace(')]{', f'), {second}]{{')
        with group_claims(8):
            m, (proof,) = compile_with_proofs(mixed)
            self.assertEqual(proof.conditions, 2)
            self.assertEqual(proof.query.count('(check-sat'), 1)
            bad = mixed.replace('old(w.lo) > w.hi', 'old(w.lo) < w.hi')
            with self.assertRaises(AidError) as err:
                compile_source(bad)
            self.assertEqual(err.exception.code, 'E72')
            self.assertEqual(compile_source(source).ir, m.ir)
