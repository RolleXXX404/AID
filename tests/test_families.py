"""Independent claims in finite, source-bound postcondition families."""

from pathlib import Path
import unittest

from check import compile_source, compile_with_proofs
from model import run
from mutation_sites import Body
from postcheck import render_clause
from specialize import specialize
from syntax import AidError, Parser
from test_history import without_contracts
from test_specialize import TEMPLATE

FIXTURES = Path(__file__).resolve().parents[1] / 'verification/families'
COPY = (FIXTURES / 'copy.aid').read_text('ascii')
PREFIX = (FIXTURES / 'prefix.aid').read_text('ascii')
CLAIM = 'all k in 0..4 { result == x && k <= 3 }'
BASIC = f'proc f(x:u32)->u32 uses[] ensures [result==x, {CLAIM}, result==x] {{return x;}}'
LIBRARY = """module hw {
    pub const WIDTH:u32=4;
    pub const all:u32=23;
}
module io {
    use hw::WIDTH as END;
    use hw::all;
    pub proc get(x:u32)->u32 uses []
        ensures [all i in 0..END { i < hw::WIDTH }, all == 23, result == x] {return x;}
}"""


def family_cases():
    for src in [BASIC, COPY, PREFIX, LIBRARY]:
        yield src, 'OK'
    yield PREFIX.replace('stamp == 0', 'stamp != 0'), 'E72'
    yield PREFIX.replace('stamp == 0', 'stamp != stamp'), 'E72'
    yield PREFIX.replace('stamp == 0', 'stamp == stamp'), 'E72'
    yield (
        PREFIX.replace(
            'let value = acquire(data);\n    let confirm = acquire(meta);',
            'let confirm = acquire(meta);\n    let value = acquire(data);',
        ),
        'E72',
    )
    yield COPY.replace('i - PREFIX', 'i - 5'), 'E16'
    yield COPY.replace('i - PREFIX', 'i - 3'), 'E24'
    yield COPY.replace('i - PREFIX', 'i - i'), 'E02'
    yield COPY.replace('0..PREFIX', '0..5'), 'E72'
    yield COPY.replace('read(dst), ', ''), 'E21'
    yield BASIC.replace('x', 'all'), 'OK'
    yield 'proc f(all:u32,in:u32)->u32 uses[] ensures [all==in => result==in] {return all;}', 'OK'
    yield BASIC.replace('all k', 'all x'), 'E11'
    yield LIBRARY.replace('all i', 'all END'), 'E87'
    yield LIBRARY.replace('all i', 'all result'), 'E11'
    yield (
        'module a {enum T:u32{X=0;} pub proc f()->u32 uses[] ensures [all i in 0..2 {i<2},code(T.X)==0]{return 0;}}',
        'E86',
    )
    yield (
        'module a {pub const before:u32=7; pub proc f(s:signal<u32>)->u32 uses[acquire(s)] ensures [all i in 0..2 {i<2},before(s,0,s,1)]{let x=acquire(s);return acquire(s);}}',
        'OK',
    )
    for old, new, code in [
        ('k <= 3', 'k <= 2', 'E72'),
        ('k <= 3', 'k - 1 <= 3', 'E72'),
        ('k <= 3', 'k == 0 || k - 1 <= 3', 'OK'),
        ('0..4', '0..257', 'E80'),
        ('0..4', '9..8', 'E80'),
        ('0..4', '0..x', 'E02'),
        ('0..4', '0..0', 'OK'),
        ('0..4', '0..0xffff_ffff_ffff_ffff', 'E80'),
        ('0..4', '3..3', 'OK'),
        ('all k', 'all old', 'E11'),
        ('all k', 'all observed', 'E11'),
        ('all k', 'all before', 'E11'),
        ('all k', 'all result', 'E11'),
        ('result==x]', 'k==0]', 'E70'),
        (CLAIM, 'all i in 0..0 { result + 1 == result }', 'OK'),
        (CLAIM, 'all i in 0..0 { missing == i }', 'E70'),
        (CLAIM, 'all i in 0..0 { x }', 'E71'),
        (CLAIM, 'all i in 0..2 { all j in 0..2 {j==i} }', 'E02'),
        (CLAIM, 'all i in 0..1 { acquire(x) == i }', 'E70'),
        (CLAIM, 'all i in 0..4 { bits(result, i, 1) == bits(x, i, 1) }', 'OK'),
        (CLAIM, 'all i in 0..256 { result == x && i < 256 }', 'OK'),
        (CLAIM, ','.join(['all i in 0..256 { i < 256 }'] * 17), 'E81'),
        (CLAIM, 'all i in 0..256 { ' + ' && '.join(['i==i'] * 140) + ' }', 'E81'),
    ]:
        yield BASIC.replace(old, new), code
    yield 'const k:u32=4;' + BASIC, 'E11'
    yield 'enum T:u32{N=4;}const N:T=T.N;' + BASIC.replace('0..4', '0..N'), 'E55'
    yield 'fn g(x:u32)->u32 requires [all k in 0..3 {x==k}] = x;', 'E02'
    yield (
        'fn g(x:u32)->u32 ensures [all i in 0..2 {result==x}] = x;proc p(y:u32)->u32 uses[] ensures [result==y] {return g(y);}',
        'OK',
    )
    yield (
        'fn g(x:u32)->u32 ensures [all i in 0..0 {result<=3}] = x;proc p(y:u32)->u32 uses[] {return g(y)+1;}',
        'E16',
    )
    yield (
        'proc f(s:signal<u32>)->u32 uses[acquire(s)] ensures [all i in 0..3 {observed(s,i)==result}] {return acquire(s);}',
        'E72',
    )


class FamilyTests(unittest.TestCase):
    def test_specialization_proves_original_and_both_expanded_clauses(self):
        specialized = specialize(TEMPLATE, 'x', 9, proc='f')
        proc, proofs = compile_with_proofs(specialized)
        self.assertEqual(len(proc.exports['f__x_9'].ensures), 2)
        self.assertEqual([proof.conditions for proof in proofs], [2])
        self.assertEqual(run(proc, 'f__x_9', [[9, 8]])['result'], 9)
        # The selected x=9 cannot be used to hide a false source claim.
        with self.assertRaisesRegex(AidError, 'E72'):
            specialize(TEMPLATE.replace('result==x', 'result==9'), 'x', 9, proc='f')

    def test_many_ordered_selections_bound_only_preprocessing(self):
        import solver_bridge as solver

        marker = '; aid: event order\n'
        element = '(ite a b c)\n'
        self.assertEqual(solver.check_command(element * 64), '(check-sat)')
        self.assertEqual(solver.check_command(marker + element * 63), solver.check_command(marker))
        self.assertEqual(solver.check_command(marker + element * 64), solver.BOUNDED_CONTEXT)

    def test_examples(self):
        for i, (src, code) in enumerate(family_cases()):
            with self.subTest(case=i):
                try:
                    compile_source(src)
                except AidError as ex:
                    self.assertEqual(ex.code, code, str(ex))
                else:
                    self.assertEqual(code, 'OK')

    def test_matches_claims_and_code(self):
        manual = COPY.replace(
            'all i in 0..PREFIX { dst[i] == old(dst[i]) }',
            ','.join(f'dst[{i}] == old(dst[{i}])' for i in range(4)),
        ).replace(
            'all i in PREFIX..WORDS { dst[i] == src[i - PREFIX] }',
            ','.join(f'dst[{i}] == src[{i - 4}]' for i in range(4, 64)),
        )
        a, pa = compile_with_proofs(COPY)
        b, pb = compile_with_proofs(manual)
        self.assertEqual(pa[0].conditions, 65)
        self.assertEqual(pa[0].query, pb[0].query)
        self.assertEqual(a.ir, compile_source(without_contracts(COPY)).ir)
        self.assertEqual(a.ir, b.ir)
        for left, right in zip(a.procs['copy'].ensures, b.procs['copy'].ensures, strict=True):
            self.assertEqual(render_clause(left, a.procs['copy']), render_clause(right, b.procs['copy']))

    def test_exact_failing_index_and_lazy_definedness(self):
        for src, cause, binder, i, n in [
            (BASIC.replace('k <= 3', 'k <= 2'), 'false', 'k', 3, 5),
            (BASIC.replace('k <= 3', 'k - 1 <= 3'), 'undefined', 'k', 0, 2),
            (COPY.replace('0..PREFIX', '0..5'), 'false', 'i', 4, 5),
            (list(family_cases())[-1][0], 'undefined', 'i', 1, 2),
        ]:
            with self.assertRaises(AidError) as failed:
                compile_source(src)
            err = failed.exception
            self.assertEqual(err.code, 'E72')
            self.assertIn(f'({binder}={i})', str(err))
            self.assertEqual(err.counterexample['condition'], n)
            self.assertEqual(err.counterexample['family'], dict(binder=binder, index=i))
            self.assertEqual(err.counterexample['cause'], cause)

    def test_no_variable_capture_or_edits_in_spec(self):
        src = PREFIX.replace('i in 0', 'k in 0').replace('i + 2', 'k + 2').replace('meta, i', 'meta, k')
        proc = Parser(src).module()[0]
        self.assertEqual(proc.families[9], ('k', 3))
        with self.assertRaises(TypeError):
            proc.families[9] = ('z', 3)
        body = Body(src, compile_source(src), 'sample')
        self.assertIn('let mut stamp', src[body.start : body.end])
        self.assertNotIn('ensures', body.interpreted_source(src))
        candidates = list(body.generate())
        self.assertGreater(len(candidates), 5)
        for c in candidates:
            self.assertTrue(body.apply(c).startswith(src[: body.start]))

    def test_confirmation_is_separate(self):
        mod = compile_source(PREFIX)
        for history, expected in [
            ([1, 1], 0),
            ([0, 0, 0, 7, 7], 0),
            ([0, 0, 0, 0], 1),
            ([0, 0, 0, 7, 0], 2),
        ]:
            out = run(mod, 'sample', [{'reads': history}, {'reads': [81]}])
            self.assertEqual(out['result'], expected)

    def test_callee_empty_range_cannot_authorize_false_postcondition(self):
        src = 'fn g(x:u32)->u32 ensures [all i in 3..3 { result==0 }] = x;proc p(y:u32)->u32 uses[] ensures [result==0] {return g(y);}'
        with self.assertRaisesRegex(AidError, 'E72'):
            compile_source(src)
