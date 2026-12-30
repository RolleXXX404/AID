"""A quantified specification checked at a shared, independent free position."""

from pathlib import Path
import unittest
from unittest.mock import patch

from abi import describe, interface
from check import compile_source, compile_with_proofs
from flow import render
from model import run
from mutation_model import Inconclusive, confirm_violation, arguments
from mutation_sites import Body
from postcheck import group_claims
from syntax import AidError
import solver_bridge

EXAMPLES = Path(__file__).resolve().parents[1] / 'examples/systems'
COPY = (EXAMPLES / 'copy_prefix.aid').read_text('ascii')
HISTORY = (EXAMPLES / 'observed_prefix.aid').read_text('ascii')
WRONG = COPY.replace('dst[i] = src[i];', 'if i == 65535 {dst[i]=src[0];} else {dst[i]=src[i];}')
CONSTANT = 'proc f(n:u32)->u32 uses[] ensures [all j in 0..4 limit 4 {j<4}] {return n;}'
DYNAMIC = """proc f(n:u64)->u32 uses[] ensures [
    n<=65536=>all j in 0..n limit 65536 { j<65536 }
    ] {return 1;}"""
ATOM = """proc event(s:signal<u32>,n:u32)->u32 uses[acquire(s)]
    ensures[reads(s)>0=>all j in 0..(reads(s)-1) limit 2 {observed(s,j)==0}]{
        guard n!=0 else return 1;
        let x=acquire(s);guard x==0 else return 1;
        return acquire(s);
    }"""
CALL = """internal proc fill(a:edit buffer<u32,1024>,v:u32)->u32 uses[read(a),write(a)]
    ensures[result==0,all k in 0..1024 limit 1024 {a[k]==v}] {
        for i in 0..1024 invariant[all j in 0..i {a[j]==v}] {a[i]=v;}
        return 0;
    }
proc issue(d:edit buffer<u32,1024>,val:u32)->u32 uses[read(d),write(d)]
    ensures[result==0,all p in 0..1024 limit 1024 {d[p]==val}] {
        return fill(&mut d,val);
    }"""
BLOCK = """record Pair{lo:u32; hi:u64;}
proc patch(a:edit buffer<Pair,8>,n:u32)->u32 uses[read(a),write(a)]
    ensures[
      all p in 0..8 limit 8 {a[p].hi==old(a[p].hi)},
      n<=8=>all p in 0..n limit 8 {a[p].lo==p}
    ] {
        guard n<=8 else return 1;
        for i in 0..n limit 8 invariant[
            all k in 0..8 limit 8 {a[k].hi==old(a[k].hi)},
            all j in 0..i {a[j].lo==j}
        ] { a[i].lo=i; }
        return 0;
    }"""
FP = """proc scale(a:edit buffer<f32,32>,v:f32)->u32 uses[fp, read(a),write(a)]
    ensures[all p in 0..32 limit 32 {a[p]==v||(is_nan(a[p])&&is_nan(v))}]{
    for i in 0..32 invariant[all j in 0..i {a[j]==v||(is_nan(a[j])&&is_nan(v))}] {a[i]=v;}
    return 0;
}"""


def law(predicate):
    return CONSTANT.replace('all j in 0..4 limit 4 {j<4}', predicate)


def cases():
    for text in (COPY, HISTORY, DYNAMIC, CONSTANT, ATOM, CALL, BLOCK, FP):
        yield text, 'OK'
    for n in (1, 2, 4, 16, 64, 256, 576, 36864, 65536):
        fixture = COPY.replace('65536', str(n))
        yield fixture, 'OK'
        yield fixture.replace('dst[i] = src[i];', f'if i!={n - 1}{{dst[i]=src[i];}}'), 'E88'
        yield (
            fixture.replace('all j in 0..i { dst[j] == src[j] }', 'i<=CAPACITY'),
            'E72',
        )
        yield law(f'all k in 0..{n} limit {n} {{ k < {n} }}'), 'OK'
        yield law(f'all k in 0..{n} limit {n} {{ k < {n - 1} }}'), 'E72'
    for expr, code in [
        ('all k in 0..0 limit 0 { k-1==0 }', 'OK'),
        ('all k in 0..0 limit 0 { missing==k }', 'E70'),
        ('all k in 0..0 limit 0 { k }', 'E71'),
        ('all k in 0..4 limit 4 { k==0 || k-1 < k }', 'OK'),
        ('all k in 0..4 limit 4 { k>0 => k-1 < k }', 'OK'),
        ('all k in 0..4 limit 4 { k-1 < k }', 'E72'),
        ('all k in 0..4 limit 3 { k<4 }', 'E72'),
        ('all k in 0..n limit 0 { k==k }', 'E72'),
        ('n==0=>all k in 0..n limit 0 {k!=k}', 'OK'),
        ('n>0=>n<=4=>all k in 0..(n-1) limit 3 {k<3}', 'OK'),
        ('n<=4=>all k in 0..(n-1) limit 4 {k<4}', 'E72'),
        ('all k in 0..(n==1) limit 2 {k<2}', 'E71'),
        ('all k in 0..4 limit 65537 {k<4}', 'E80'),
        ('all k in 1..4 limit 4 {k<4}', 'E80'),
        ('all n in 0..4 limit 4 {n<4}', 'E11'),
        ('all result in 0..4 limit 4 {result<4}', 'E11'),
        ('all k in 0..k limit 4 {k<4}', 'E70'),
        ('all k in 0..4 limit 4 {k<4},k==0', 'E70'),
        ('all k in 0..4 limit 4 {all j in 0..4 limit 4 {j==k}}', 'E70'),
        ('all k in 0..4 {all j in 0..4 limit 4 {j==k}}', 'E02'),
        ('!(all k in 0..4 limit 4 { k==0 })', 'E70'),
        ('(all k in 0..4 limit 4 {k==0}) => 1==2', 'E70'),
        ('(all k in 0..2 limit 2 {k==0}) || (all j in 0..2 limit 2 {j==1})', 'E70'),
        ('1==1 && (all k in 0..2 limit 2 {k<2})', 'E70'),
    ]:
        yield law(expr), code
    yield 'proc f()->u32 uses[] ensures all k in 0..4 limit 4 {k<4}; {return 1;}', 'E70'
    yield WRONG, 'E88'
    yield COPY.replace('all j in 0..i {', 'all i in 0..i {'), 'E11'
    yield COPY.replace('all j in 0..i {', 'all j in 0..count {'), 'E80'
    yield COPY.replace('all j in 0..i {', 'all j in 0..(i+1) limit CAPACITY {'), 'E88'
    yield COPY.replace('guard count', 'let j:u32=0; guard count'), 'E11'
    yield COPY.replace('read(dst), ', ''), 'E21'
    yield COPY.replace('i <= count,', 'i <= count, all k in 0..i {dst[k]==old(dst[k])},'), 'E88'
    yield COPY.replace('k >= count =>', 'k <= count =>'), 'E72'
    yield DYNAMIC.replace('n<=65536=>', ''), 'E72'
    yield DYNAMIC.replace('n<=65536=>', 'n==4294967296=>'), 'E72'
    yield HISTORY.replace('when current == 0', 'when current != 0'), 'E72'
    yield HISTORY.replace('observed(ready, prior)', 'observed(ready, prior+1)'), 'E72'
    yield HISTORY.replace('observed(ready, prior)', 'observed(ready, reads(ready))'), 'E72'
    yield ATOM.replace('reads(s)>0=>', ''), 'E72'
    yield ATOM.replace('observed(s,j)', 'observed(s,j+2)'), 'E72'
    yield ATOM.replace('s:signal<u32>', 's:signal<u64>').replace('->u32', '->u64'), 'OK'
    yield CALL.replace('a[i]=v;', 'a[i]=0;'), 'E88'
    yield CALL.replace('d[p]==val', 'd[p]==3'), 'E72'
    yield BLOCK.replace('a[i].lo=i;', 'a[i].lo=i;a[i].hi=0;'), 'E88'
    yield FP.replace('a[i]=v;', 'a[i]=-v;'), 'E88'
    yield (
        COPY.replace('const CAPACITY', 'module a {pub const CAPACITY').replace(
            'proc copy_prefix', 'pub proc copy_prefix'
        )
        + '}',
        'OK',
    )
    yield 'module hw{pub const N:u32=4;}use hw::N as Q;' + CONSTANT.replace('limit 4', 'limit Q'), 'OK'


class PrefixAllTests(unittest.TestCase):
    def test_decisions(self):
        for text, expected in cases():
            with self.subTest(want=expected, src=text[:90]):
                try:
                    compile_source(text)
                except AidError as ex:
                    self.assertEqual(ex.code, expected, (str(ex), text))
                else:
                    self.assertEqual(expected, 'OK', text)

    def test_first_and_last_positions_share_a_single_proof_input(self):
        m, (proof,) = compile_with_proofs(COPY)
        self.assertEqual((proof.invariant_checks, proof.conditions), (4, 9))
        self.assertEqual(proof.query.count('(declare-const ordinal '), 1)
        self.assertNotIn('forall', proof.query)
        self.assertNotIn('Array', proof.query)
        self.assertNotIn('ordinal', m.ir)
        self.assertEqual(len(describe(m)['procedures'][0]['arguments']), 3)
        self.assertNotIn('ordinal', interface(m, 'target-c'))
        self.assertIn('all j in 0..i', render(m.procs['copy_prefix'], m.graphs['copy_prefix']))
        for size in (1, 8):
            with self.assertRaises(AidError) as err, group_claims(size):
                compile_source(WRONG)
            model = err.exception.counterexample
            self.assertEqual(
                (err.exception.code, model['phase'], model['iteration']), ('E88', 'invariant_step', '65535')
            )
            self.assertEqual(model['family'], dict(binder='j', index=65535))
            self.assertNotEqual(model['inputs']['src[0]'], model['inputs']['src[65535]'])
            self.assertNotIn('all.index', model['inputs'])

    def test_bad_bound_has_no_element_and_failed_predicate_has_one(self):
        for text, cause, member in [
            (law('all k in 0..4 limit 3 {k<4}'), 'undefined', None),
            (law('all k in 0..4 limit 4 {k-1<k}'), 'undefined', 0),
            (law('all k in 0..4 limit 4 {k<3}'), 'false', 3),
            (law('n-1<n => all k in 0..4 limit 4 {k<4}'), 'undefined', None),
            (DYNAMIC.replace('n<=65536=>', 'n==4294967296=>'), 'undefined', None),
        ]:
            with self.assertRaises(AidError) as err:
                compile_source(text)
            c = err.exception.counterexample
            self.assertEqual((err.exception.code, c['cause']), ('E72', cause))
            self.assertEqual(c.get('family'), None if member is None else dict(binder='k', index=member))

    def test_replay_checks_exact_member(self):
        text = law('all k in 0..4 limit 4 {k<3}')
        with self.assertRaises(AidError) as err:
            compile_source(text)
        plain = compile_source('proc f(n:u32)->u32 uses[]{return n;}')
        evidence = err.exception
        args = arguments(plain.procs['f'], evidence.counterexample['inputs'], {})
        confirm_violation(text, plain, 'f', evidence, args)
        for substitute in [0, 4, True]:
            evidence.counterexample['family']['index'] = substitute
            with self.assertRaises(Inconclusive):
                confirm_violation(text, plain, 'f', evidence, args)

    def test_observations_do_not_reexecute_and_empty_range_is_lazy(self):
        m = compile_source(HISTORY)
        for seq, expected in [([1], 0), ([0, 2], 0), ([0, 0, 0, 1], 0), ([0, 0, 0, 0], 1)]:
            response = run(m, 'wait_ready', [{'reads': seq}])
            self.assertEqual(response['result'], expected)
            self.assertEqual(len(response['events']), len(seq))
        self.assertEqual(m.ir.count('load atomic'), 4)
        src = HISTORY.replace('when current == 0', 'when current != 0')
        with self.assertRaises(AidError) as err:
            compile_source(src)
        self.assertEqual(err.exception.code, 'E72')
        self.assertEqual(err.exception.counterexample['condition'], 2)

    def test_large_history_still_keeps_the_symbolic_candidates(self):
        source = HISTORY.replace('u32 = 4;', 'u32 = 16;')
        _, (p,) = compile_with_proofs(source)
        self.assertIn('; aid: indexed history', p.query)
        self.assertEqual(p.query.count('(check-sat-using qfbv)'), 4)
        self.assertEqual(p.query.count('(declare-const ordinal '), 1)
        for n in (0, 7, 14):
            change = source.replace(
                'observed(ready, prior) == 0', f'prior != {n} || observed(ready, prior) != 0'
            )
            with self.assertRaises(AidError) as err:
                compile_source(change)
            self.assertEqual(err.exception.code, 'E72')
            model = err.exception.counterexample
            self.assertEqual(model['family'], dict(binder='prior', index=n))
            self.assertGreater(len(model['observations']['ready']), n + 1)

    def test_scoped_annotation_and_unknown(self):
        m = compile_source(COPY)
        body = Body(COPY, m, 'copy_prefix')
        ((a, b),) = body.contracts
        self.assertIn('all j', COPY[a:b])
        self.assertTrue(all(COPY[a:b] in body.apply(job) for job in body.generate()))
        with patch('solver_bridge.solve', side_effect=solver_bridge.Unknown(2, 'timeout')) as solver:
            with self.assertRaises(AidError) as err:
                compile_source(COPY)
        solver.assert_called_once()
        self.assertEqual(err.exception.code, 'E74')
        self.assertEqual(err.exception.proof['phase'], 'invariant_step')
