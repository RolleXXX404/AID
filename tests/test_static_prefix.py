"""Static family members can each instantiate a universally checked position."""

import unittest
from unittest.mock import patch

from check import compile_source, compile_with_proofs
from model import run
from postcheck import group_claims
from syntax import AidError
import solver_bridge as solver

HEADER = 'proc stamp(dst:edit buffer<u32,8>,v:u32)->u32 uses[read(dst),write(dst)] '
FAMILY = 'all j in 0..8 {dst[j]==v}'
POST = 'ensures[result==0, ' + FAMILY + ']'
BODY = """{
    for i in 0..8 invariant [i<=8,all cell in 0..i {dst[cell]==v}] {
        dst[i]=v;
    }
    return 0;
}"""
STATIC = HEADER + POST + BODY
VARIABLE = STATIC.replace(FAMILY, FAMILY.replace('0..8', '0..8 limit 8'))
HELPER = VARIABLE.replace('proc stamp', 'internal proc inner')
CALL = HELPER + '\n' + HEADER + POST + '{return inner(&mut dst,v);}'
SHIFT = STATIC.replace('all j in 0..8', 'all j in 2..6')
DYNAMIC = (
    HEADER
    + """ ensures[result==0, all j in 0..8 {
    v<=8 && j<v => dst[j]==v
}, all k in 0..8 {k>=v => dst[k]==old(dst[k])}] {
    guard v<=8 else return 0;
    for i in 0..v limit 8 invariant [i<=v, all cell in 0..i {dst[cell]==v}] { dst[i]=v; }
    return 0;
}"""
)
BAD_DEFINEDNESS = STATIC.replace(FAMILY, 'all j in 0..8 {j-1<j && dst[j]==v}')
NAN = """proc paint(dst:edit buffer<f32,8>,v:f32)->u32 uses[fp,read(dst),write(dst)]
    ensures[all j in 0..8 {dst[j]==v || (is_nan(dst[j]) && is_nan(v))}] {
    for i in 0..8 invariant[all k in 0..i {dst[k]==v || (is_nan(dst[k]) && is_nan(v))}] {
        dst[i]=v;
    }
    return 0;
}"""


def broken(k):
    return STATIC.replace('return 0;', f'dst[{k}]=v+%1;return 0;')


def cases():
    for text in [STATIC, VARIABLE, SHIFT, DYNAMIC, CALL, NAN]:
        yield text, 'OK'
    for k in range(8):
        yield broken(k), 'E72'
        yield SHIFT.replace('return 0;', f'dst[{k}]=v+%1;return 0;'), ('E72' if 2 <= k < 6 else 'OK')
    yield BAD_DEFINEDNESS, 'E72'
    yield BAD_DEFINEDNESS.replace('j-1<j', '(j==0 || j-1<j)'), 'OK'
    yield STATIC.replace('i<=8,all cell in 0..i {dst[cell]==v}', 'i<=8'), 'E72'
    yield STATIC.replace('for i in 0..8', 'for i in 0..7'), 'E72'
    yield STATIC.replace('for i in 0..8', 'for i in 0..0'), 'E72'
    yield STATIC.replace('dst[i]=v;', 'if i!=7 {dst[i]=v;}'), 'E88'
    yield STATIC.replace('for i', 'if v==1 {return 0;} for i'), 'E72'
    yield STATIC.replace('dst[i]=v;', 'if i==3 { return 0; } dst[i]=v;'), 'E72'
    yield STATIC.replace('0..8 {dst[j]', '1..1 {dst[j]'), 'OK'
    yield STATIC.replace('0..8 {dst[j]', '1..1 {absent[j]'), 'E70'
    yield STATIC.replace(FAMILY, FAMILY + ', all z in 0..8 { z==5 => dst[z]!=v }'), 'E72'
    yield STATIC.replace(FAMILY, FAMILY + ', all z in 0..8 limit 8 {z<7}'), 'E72'
    yield (
        STATIC.replace('v:u32', 'ordinal:u32').replace('==v', '==ordinal').replace(']=v;', ']=ordinal;'),
        'OK',
    )
    yield (
        CALL.replace('return inner(&mut dst,v);', 'let rc=inner(&mut dst,v);dst[7]=v+%1;return rc;'),
        'E72',
    )
    yield (
        CALL.replace('return inner(&mut dst,v);', 'if v==1 { return 0; } return inner(&mut dst,v);'),
        'E72',
    )
    yield NAN.replace('dst[j]==v || (is_nan(dst[j]) && is_nan(v))', 'dst[j]==v'), 'E72'


class StaticPoint(unittest.TestCase):
    def test_decisions(self):
        for text, expected in cases():
            with self.subTest(text=text):
                try:
                    compile_source(text)
                except AidError as ex:
                    self.assertEqual(ex.code, expected, str(ex))
                else:
                    self.assertEqual(expected, 'OK')

    def test_independent_members_and_exact_positions(self):
        for size in (1, 8):
            with group_claims(size):
                for i in range(8):
                    with self.assertRaises(AidError) as err:
                        compile_source(broken(i))
                    self.assertEqual(err.exception.code, 'E72')
                    model = err.exception.counterexample
                    self.assertEqual(model['cause'], 'false')
                    self.assertEqual(model['condition'], i + 2)
                    self.assertEqual(model['family'], dict(binder='j', index=i))
                with self.assertRaises(AidError) as err:
                    compile_source(BAD_DEFINEDNESS)
                self.assertEqual(err.exception.code, 'E72')
                self.assertEqual(err.exception.counterexample['cause'], 'undefined')
                self.assertEqual(err.exception.counterexample['family'], dict(binder='j', index=0))

    def test_full_induction_and_erasure(self):
        old, (point,) = compile_with_proofs(VARIABLE)
        new, (fixed,) = compile_with_proofs(STATIC)
        self.assertEqual(old.ir, new.ir)
        self.assertEqual((fixed.conditions, point.conditions), (13, 6))
        self.assertEqual(fixed.invariant_checks, 4)
        self.assertEqual(fixed.query.split('(define-fun d4 ')[0], point.query.split('(define-fun d4 ')[0])
        self.assertNotIn('(assert (= ordinal', fixed.query)
        self.assertNotIn('ordinal', new.ir)
        for k in range(8):
            self.assertIn(f'(= ordinal (_ bv{k} 32))', fixed.query)
        self.assertEqual(run(new, 'stamp', [[0] * 8, 13])['objects']['dst'], [13] * 8)
        plain = compile_with_proofs(HEADER + POST + '{for i in 0..8 {dst[i]=v;}return 0;}')[1][0]
        self.assertNotIn('ordinal', plain.query)

    def test_budget_is_still_a_failure(self):
        with patch('solver_bridge.solve', side_effect=solver.Unknown(11, 'budget')) as solve:
            with self.assertRaises(AidError) as err:
                compile_source(STATIC)
        solve.assert_called_once()
        self.assertEqual(err.exception.code, 'E74')
