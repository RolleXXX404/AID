"""Successful edges and order facts for ordinary exact arithmetic."""

from dataclasses import replace
from unittest import TestCase

from check import compile_source, compile_with_proofs
from flow import Graph, Ref
from flowcheck import InvalidGraph, verify_graph
from model import run
from solver_bridge import multiplies_difference
from syntax import AidError

SCALE = """proc scaled(x:u32, pad:u32, copy:u32)->u32 uses[]
    ensures [pad==copy => result== (x & 65535)] {
    let n=5*(x&65535)+(pad&1023)+2;
    let r=sub_checked(n,copy&1023) else return 0;
    return r/5;
}"""


def cases(width):
    start = f'proc f(x:u{width},y:u{width},z:u{width})->u{width} uses[]'
    for guard in ('x>=y', 'y<=x', 'x>y', 'y<x', 'x==y'):
        yield start + f'{{guard {guard} else return 0; return x-y;}}', 'OK'
    for guard in ('x<y', 'y>x', 'x<=y', 'x!=y', 'x>=z'):
        yield start + f'{{guard {guard} else return 0; return x-y;}}', 'E16'
    for condition, code in [('x>y', 'OK'), ('x>=y', 'E17')]:
        yield start + f'{{guard {condition} else return 0; return z/(x-y);}}', code
    yield start + '{if x<y {return 1;} return x-y;}', 'OK'
    yield start + '{let n = sub_checked(x,y) else return 0; return x-y;}', 'OK'
    yield start + '{let n = sub_checked(x,y) else return x-y; return n;}', 'E16'
    yield start + '{if z==0 {guard x>y else return 0;} else {guard x>=y else return 0;} return x-y;}', 'OK'
    yield (
        start + '{if z==0 {guard x>y else return 0;} else {guard x>=y else return 0;} return z/(x-y);}',
        'E17',
    )
    yield start + '{if z==0 {guard x>=y else return 0;} return x-y;}', 'E16'
    yield start + '{let mut n=x;guard n>=y else return 1;n=z;return n-y;}', 'E16'
    yield start + '{return x-x;}', 'OK'
    yield start + '{let a = sub_checked(64,x) else return 0; return a*a*a;}', 'OK'
    yield start + '{let a = sub_checked(64,x) else return 0; return 63-a;}', 'E16'
    yield start + '{let a = add_checked(x,7) else return 0; return a-7;}', 'OK'
    yield start + '{let a = add_checked(x,7) else return 0; return a-8;}', 'E16'
    yield start + '{let a = mul_checked(x,0) else return 0; return 0-a;}', 'OK'
    yield start + '{guard x<4 else return 0; let a=mul_checked(x,7) else return 0;return 21-a;}', 'OK'
    yield start + '{guard x<4 else return 0; let a=mul_checked(x,7) else return 0;return 20-a;}', 'E16'
    yield start + '{do limit 4 {} when x < y exhausted return 0; return x-y;}', 'OK'
    yield start + '{do limit 4 {} when x < y exhausted return x-y; return 0;}', 'E16'
    typed = f'proc g(x:i{width},y:i{width})->i{width} uses[]'
    yield typed + '{guard x>=y else return 0;return x-y;}', 'E16'
    yield typed + '{guard x==y else return 0;return x-y;}', 'OK'
    yield (
        typed
        + '{guard x>=-10 else return 0;guard x<=10 else return 0; let a=mul_checked(x,-2) else return 0;return a*2;}',
        'OK',
    )
    yield (
        f'fn d(x:u{width},y:u{width})->u{width} requires [x>=y] = x-y;'
        + start
        + '{guard x>=y else return 0; return d(x,y);}',
        'OK',
    )
    yield (
        f'fn d(x:u{width},y:u{width})->u{width} requires [x>=y] = x-y;' + start + '{return d(x,y);}',
        'E76',
    )
    atomic = f'proc f(s:signal<u{width}>,y:u{width})->u{width} uses[acquire(s)]'
    yield atomic + '{guard acquire(s)>=y else return 0;return acquire(s)-y;}', 'E16'
    yield atomic + '{let n=acquire(s); guard n>=y else return 0;return n-y;}', 'OK'
    array = f'proc f(s:edit view<u{width},1>,y:u{width})->u{width} uses[read(s), write(s)]'
    yield array + '{guard s[0]>=y else return 0; s[0]=0; return s[0]-y;}', 'E16'
    yield array + '{let n=s[0]; guard n>=y else return 0; s[0]=0; return n-y;}', 'OK'


class OrderedMathTests(TestCase):
    def test_constant_difference_survives_exact_ssa_aliases(self):
        source = '''proc weight(k:u32)->u32 uses[] ensures [result <= 65536] {
            guard k < 256 else return 0;
            let tail = 256 - k;
            let copy = tail;
            return copy * copy;
        }'''
        _, (proof,) = compile_with_proofs(source)
        self.assertIn('(then simplify solve-eqs simplify qfbv)', proof.query)
        pattern = '''(define-fun t1 () (_ BitVec 32) (bvsub (_ bv8 32) k))
(define-fun t2 () (_ BitVec 32) {})
(define-fun t3 () (_ BitVec 32) t2)
(define-fun y () (_ BitVec 32) (bvmul t3 t3))'''
        for rhs, want in [('t1', True), ('t10', False), ('(bvadd t1 k)', False)]:
            self.assertEqual(multiplies_difference(pattern.format(rhs)), want)

    def test_control_flow(self):
        for width in (32, 64):
            for src, want in cases(width):
                with self.subTest(src=src):
                    try:
                        compile_source(src)
                    except AidError as ex:
                        self.assertEqual(ex.code, want, str(ex))
                    else:
                        self.assertEqual(want, 'OK')

    def test_stale_numerator_and_reversed_branch_fail_cfg_reconstruction(self):
        src = 'proc f(x:u32,y:u32,z:u32)->u32 uses[]{guard x>=y else return 1;return x-y;}'
        m = compile_source(src)
        first, no, yes = m.graphs['f'].blocks
        cmp = first.instructions[0]
        for op, args in [('<', cmp.args), ('>=', cmp.args[::-1]), ('>=', (Ref('p2', 32), Ref('p1', 32)))]:
            edge = replace(first, instructions=(replace(cmp, op=op, args=args),))
            with self.assertRaises(InvalidGraph):
                verify_graph(m.procs['f'], Graph((edge, no, yes)), m.target)

    def test_success_only(self):
        f = 'proc f(n:u32)->u32 uses[]{let r=sub_checked(64,n) else return 0;return r*r*r;}'
        m = compile_source(f)
        for k in (0, 1, 63, 64, 65, 2**32 - 1):
            self.assertEqual(run(m, 'f', [k])['result'], max(64 - k, 0) ** 3)
        first, *rest = m.graphs['f'].blocks
        forged = replace(first, end=replace(first.end, op='add'))
        with self.assertRaises(InvalidGraph):
            verify_graph(m.procs['f'], Graph((forged, *rest)), m.target)

    def test_scaled_division_uses_one_bounded_tactic(self):
        _, (report,) = compile_with_proofs(SCALE)
        self.assertIn(':max-steps 5000', report.query)
        self.assertEqual(report.query.count('(check-sat'), 1)
        with self.assertRaises(AidError) as error:
            compile_source(SCALE.replace('return r/5', 'return r/6'))
        self.assertEqual(error.exception.code, 'E72')
        self.assertEqual(error.exception.counterexample['cause'], 'false')
