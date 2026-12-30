"""Pure equality with one NaN class, and ordinary IEEE equality next to it."""

import unittest

from check import compile_source, compile_with_proofs
import floatmath as fm
import floatproof as fp
from model import run
from postcheck import group_claims, render_clause
import solver_bridge as solver
from syntax import AidError
import unknown_profile

EQUAL = 'equal_or_both_nan'
COPY = """proc same(x:Real)->Real uses[fp]
    ensures[equal_or_both_nan(result,x)] {return x;}"""
FULL = 'result==x || (is_nan(result) && is_nan(x))'
IDENTITY = """proc equivalent(x:Real,y:Real)->u32 uses[fp]
ensures [
    equal_or_both_nan(x,y) => x==y || (is_nan(x) && is_nan(y)),
    (x==y || (is_nan(x) && is_nan(y))) => equal_or_both_nan(x,y),
    (is_nan(x) && !is_nan(y)) => !equal_or_both_nan(x,y)
] {return 0;}"""
SIGN = """fn zero()->Real uses[fp] ensures[equal_or_both_nan(result,0.0)]=-0.0;
proc reciprocal()->Real uses[fp] ensures[result>0.0] {return 1.0/zero();}"""
INACTIVE = """fn unit()->Real uses[fp]
    ensures[1==0=>equal_or_both_nan(0.0,result),result==1.0]=1.0;
proc reciprocal()->Real uses[fp] ensures[is_inf(result)] {return 1.0/unit();}"""
MOVE = """internal proc move_plane(src:loan buffer<Real,8>, dst:edit buffer<Real,8>)->u32
uses [fp,read(src),read(dst),write(dst)]
ensures [result==0,all k in 0..8 limit 8 {equal_or_both_nan(dst[k],src[k])}] {
    for i in 0..8 invariant [all k in 0..i {equal_or_both_nan(dst[k],src[k])}] {
        dst[i]=src[i];
    }
    return 0;
}
proc apply(a:loan buffer<Real,8>,b:edit buffer<Real,8>)->u32 uses[fp, read(a),read(b),write(b)]
ensures [all j in 0..8 {equal_or_both_nan(b[j],a[j])}] {
    return move_plane(&a,&mut b);
}"""
REQUIRE = """fn zero(x:Real)->Real uses[fp] requires[equal_or_both_nan(x,0.0)]
ensures [equal_or_both_nan(result,0.0)]=x;
proc use_zero()->Real uses[fp] {return zero(-0.0);}"""
BOUNDS = """proc head(a:loan buffer<Real,8>,n:u32)->Real uses[fp,read(a)]
ensures[n<8=>equal_or_both_nan(result,a[n])] {
    guard n<8 else return 0.0;
    return a[n];
}"""
STATIC_OOB = MOVE.replace('b[j],a[j]', 'b[j],a[j+1]')
DYNAMIC_OOB = MOVE.replace('apply(a:', 'apply(n:u32,a:').replace(
    'equal_or_both_nan(b[j],a[j])', '(j==7 && n>=8)=>equal_or_both_nan(b[j],a[n])'
)


def cases():
    for ty in ('f32', 'f64'):
        pre = f'use {ty} as Real;\n'
        base = pre + COPY
        for item in (COPY, MOVE, REQUIRE, BOUNDS, IDENTITY):
            yield pre + item, 'OK'
        yield pre + SIGN, 'E72'
        yield pre + INACTIVE, 'E72'
        yield pre + INACTIVE.replace('is_inf(result)', 'result==1.0'), 'OK'
        yield pre + SIGN.replace('result>0.0', '!is_finite(result) && !is_nan(result)'), 'OK'
        yield pre + SIGN.replace('=-0.0;', '=0.0;'), 'E72'
        yield base.replace(EQUAL + '(result,x)', FULL), 'OK'
        yield base.replace(EQUAL + '(result,x)', 'result==x'), 'E72'
        yield base.replace('return x;', 'return -x;'), 'E72'
        yield base.replace('result,x', 'result'), 'E02'
        yield base.replace('result,x', 'result,x,x'), 'E02'
        yield base.replace('result,x', 'x==x,x==x'), 'E71'
        yield base.replace('result,x', '1,0'), 'E71'
        yield pre + MOVE.replace('dst[i]=src[i]', 'dst[i]=src[0]'), 'E88'
        yield pre + STATIC_OOB, 'E24'
        yield pre + DYNAMIC_OOB, 'E72'
        yield (
            pre
            + MOVE.replace(
                'return move_plane(&a,&mut b);', 'let r=move_plane(&a,&mut b);b[7]=3.0;return r;'
            ),
            'E72',
        )
        yield pre + REQUIRE.replace('zero(-0.0)', 'zero(1.0)'), 'E76'
        yield pre + BOUNDS.replace('n<8=>', ''), 'E72'
        yield pre + BOUNDS.replace('n<8=>', 'n>=8 => !'), 'E72'
        yield pre + BOUNDS.replace('n<8=>', '!(n<8 && !').replace('a[n])]', 'a[n]))]'), 'OK'
        yield pre + BOUNDS.replace('n<8=>', 'n>=8 || '), 'OK'
        yield pre + BOUNDS.replace('result,a[n]', 'result,old(a[n])'), 'OK'
        yield pre + COPY.replace('result,x', '0.0,-0.0'), 'OK'
        yield pre + COPY.replace('result,x', '0.0/0.0,0.0/0.0'), 'OK'
        yield pre + COPY.replace('result,x', '0.0/0.0,1.0'), 'E72'
        yield pre + COPY.replace('result,x', '-1.0/0.0,1.0/0.0'), 'E72'
        yield pre + COPY.replace('result,x', '1.0/0.0,1.0/0.0'), 'OK'
    yield 'proc f(x:f32,y:f64)->u32 uses[fp] ensures[equal_or_both_nan(x,y)] {return 0;}', 'E71'
    yield 'proc f(x:u32)->u32 uses[] ensures[equal_or_both_nan(x,x)]{return x;}', 'E18'
    yield 'proc f(x:u32)->u32 uses[fp] ensures[equal_or_both_nan(x,x)]{return x;}', 'E71'
    yield 'proc f(x:f32)->u32 uses[fp]{ if equal_or_both_nan(x,x){return 1;} return 0;}', 'E78'
    yield 'fn equal_or_both_nan(n:u32)->u32=n; proc f()->u32 uses[] {return equal_or_both_nan(7);}', 'OK'
    yield (
        'value class equal_or_both_nan(u32);proc f()->equal_or_both_nan uses[] ensures[result==equal_or_both_nan(1)]{return equal_or_both_nan(1);}',
        'OK',
    )
    yield (
        'module image {pub proc select(x:f64)->f64 uses[fp] ensures[equal_or_both_nan(x,result)]{return x;}}',
        'OK',
    )


class NanClass(unittest.TestCase):
    def test_grouped_positions_keep_each_failure_and_replay_the_same_question(self):
        source = 'use f64 as Real;\n' + MOVE
        with group_claims(8):
            _, (_, proof) = compile_with_proofs(source)
            self.assertEqual(proof.query.count('(check-sat'), 1)
            failure = '(or ' + ' '.join(f'(not claim{i})' for i in range(8)) + ')'
            self.assertIn(f'(assert {failure})', proof.query)
            self.assertIn(solver.FP_MEMBER_CHECK, proof.query)
            for i in range(8):
                broken = source.replace(
                    'return move_plane(&a,&mut b);', f'let ok=move_plane(&a,&mut b);b[{i}]=3.0;return ok;'
                )
                with self.assertRaises(AidError) as err:
                    compile_source(broken)
                self.assertEqual(err.exception.code, 'E72')
                self.assertEqual(err.exception.counterexample['condition'], i + 1)
                self.assertEqual(err.exception.counterexample['family'], dict(binder='j', index=i))
            with self.assertRaises(AidError) as err:
                compile_source('use f64 as Real;\n' + DYNAMIC_OOB)
            self.assertEqual(err.exception.code, 'E72')
            self.assertEqual(err.exception.counterexample['condition'], 8)
            self.assertEqual(err.exception.counterexample['cause'], 'undefined')
        # A diagnostic transcript can be replayed, never promoted. Reject a
        # noncanonical group that repeats one position and drops another.
        raw = (
            unknown_profile.HEADER
            + '\n; procedure apply phase ensures_group query 1 timeout_ms 5000\n'
            + proof.query
        ).encode()
        _, _, command, members = unknown_profile.context(raw)
        self.assertEqual((command, members), (solver.FP_MEMBER_CHECK, list(range(8))))
        with self.assertRaises(ValueError):
            unknown_profile.context(raw.replace(b'(not claim7)', b'(not claim6)'))

    def test_failure_disjunction_is_exact_for_all_group_sizes(self):
        for size in range(1, 9):
            before = '(not ' + solver.selector(0, size) + ')'
            after = solver.refutation(0, size, solver.FP_MEMBER_CHECK, False)
            definitions = '\n'.join(f'(declare-const claim{i} Bool)' for i in range(size))
            src = (
                f'(set-logic QF_BV)\n(set-option :timeout {solver.TIMEOUT_MS})\n'
                f'(declare-const x (_ BitVec 32))\n{definitions}\n'
                f'(define-fun claim{size} () Bool (= {before} {after}))\n'
            )
            self.assertIsNone(solver.solve_span(src, size, size + 1, ['x']))

    def test_numeric_zero_contract_does_not_determine_reciprocal_sign(self):
        for w in (32, 64):
            for literal, want in [('-0.0', '-inf'), ('0.0', 'inf')]:
                source = f'use f{w} as Real;\n' + SIGN.replace('=-0.0;', f'={literal};')
                with self.assertRaises(AidError) as err:
                    compile_source(source)
                self.assertEqual(err.exception.code, 'E72')
                self.assertTrue(err.exception.counterexample['modular'])
                body = compile_source(source.replace('ensures[result>0.0]', ''))
                self.assertEqual(run(body, 'reciprocal', [])['result'], want)

    def test_decisions(self):
        for text, want in cases():
            with self.subTest(text=text):
                try:
                    compile_source(text)
                except AidError as ex:
                    self.assertEqual(ex.code, want, str(ex))
                else:
                    self.assertEqual(want, 'OK')

    def test_exact_ieee_equivalence_for_arbitrary_encodings(self):
        for w in (32, 64):
            rule = fp.equal_or_both_nan('x', 'y', w)
            ieee = fp.term('==', w, 'x', 'y')
            both_nan = f'(and {fp.term("is_nan", w, "x")} {fp.term("is_nan", w, "y")})'
            program = (
                '\n'.join(
                    [
                        '(set-logic QF_FPBV)',
                        f'(set-option :timeout {solver.TIMEOUT_MS})',
                        f'(declare-const x (_ BitVec {w}))',
                        f'(declare-const y (_ BitVec {w}))',
                        f'(define-fun claim0 () Bool (= {rule} (or {ieee} {both_nan})))',
                    ]
                )
                + '\n'
            )
            for i, word in enumerate((0, 1 << (w - 1)), 1):
                literal = f'(_ bv{word} {w})'
                pair = fp.zero_alternatives('x', literal, w)
                self.assertEqual(pair, fp.zero_alternatives(literal, 'x', w))
                equal = fp.term('==', w, 'x', literal)
                program += f'(define-fun claim{i} () Bool (= (or {pair[0]} {pair[1]}) {equal}))\n'
            self.assertIsNone(solver.solve(program, 3, ['x', 'y']))

    def test_equality_does_not_change_bits_or_runtime_comparison(self):
        for w in (32, 64):
            head = f'use f{w} as Real;\n'
            short = compile_source(head + COPY)
            long = compile_source(head + COPY.replace(EQUAL + '(result,x)', FULL))
            self.assertEqual(short.ir, long.ir)
            proc = short.procs['same']
            self.assertEqual(render_clause(proc.ensures[0], proc), 'equal_or_both_nan(result, x)')
            self.assertNotIn(EQUAL, short.ir)
            self.assertEqual(fm.pack(run(short, 'same', [-0.0])['result'], w), 1 << (w - 1))
            signal = compile_source(head + 'proc cmp(x:Real)->u32 uses[fp]{if x==x{return 1;}return 0;}')
            self.assertEqual(run(signal, 'cmp', ['nan'])['result'], 0)
            self.assertEqual(run(signal, 'cmp', [-0.0])['result'], 1)

    def test_undefined_read_is_still_checked(self):
        for size in (1, 8):
            with group_claims(size), self.assertRaises(AidError) as err:
                compile_source('use f32 as Real;\n' + BOUNDS.replace('n<8=>', ''))
            self.assertEqual(err.exception.code, 'E72')
            self.assertEqual(err.exception.counterexample['cause'], 'undefined')
