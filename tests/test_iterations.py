"""Finite expansion, scalar joins and resource identity through loop exits."""

from dataclasses import replace
from pathlib import Path
import unittest

from abi import describe
from check import compile_source, compile_with_proofs
from flow import Graph, ScalarPhi, Ref
from flowcheck import InvalidGraph, verify_graph
from model import run
import solver_bridge
from syntax import AidError

EXAMPLES = Path(__file__).resolve().parents[1] / 'examples/systems'
LOOPS = (EXAMPLES / 'loops.aid').read_text(encoding='ascii')
MAX = (1 << 64) - 1
FIXED = 'proc f()->u32 uses[]{let mut x:u32=0; for i in 0..4 { x += i; } return x;}'
DYNAMIC = (
    'proc f(n:u32)->u32 uses[]{let mut x:u32=0; for i in 0..n limit 4 { x += 1; } else return 9; return x;}'
)
CAPTURE = 'proc f(s:signal<u32>)->u32 uses[acquire(s)]{let mut x:u32=0; for i in 0..acquire(s) limit 4 {x += 1;} else return 9; return x;}'


def shared_selections(count=12):
    return (
        f'proc f(x:u32)->u32 uses[] ensures [result<={count}]'
        f'{{let mut n:u32=0; for i in 0..{count} {{if (x & 1)==0 {{n+=1;}}}}return n;}}'
    )


LAST_BIT = (
    'proc top(x:u32)->u32 uses[] ensures [result<=22,'
    '(x & 4194303)==0 => result==0, (x & 2097152)!=0 => result==22]'
    '{let mut last:u32=0; for i in 0..22 {if (x & (1 << i))!=0 {last=i+1;}} return last;}'
)
MIN_PRODUCT = (
    'proc floor_word(x:u32,a:loan view<u32,16>)->u32 uses[read(a)] ensures [result<=9] '
    '{let mut low:u32=10;for i in 0..16 {let p=(x & 3)*(a[i] & 3);if p<low {low=p;}}return low;}'
)


def loop_cases():
    yield MIN_PRODUCT, 'OK'
    yield MIN_PRODUCT.replace('result<=9', 'result<=8'), 'E72'
    yield MIN_PRODUCT.replace('result<=9', 'result-10==0'), 'E72'
    yield shared_selections(), 'OK'
    yield shared_selections().replace('<=12', '<=11'), 'E72'
    yield LAST_BIT, 'OK'
    yield LAST_BIT.replace('<=22', '<=21'), 'E72'
    yield LAST_BIT.replace('result==22', '(result-23)==0'), 'E72'
    # Literal, named and unrolled indices must select the current version of
    # the cell. Even a statically small index with effects still executes.
    for width in (32, 64):
        fixed = (
            f'const LAST:u64=63; proc f(a:loan view<u{width},64>)->u{width} uses[read(a)]'
            'ensures [result==a[63]] {return a[LAST];}'
        )
        yield fixed, 'OK'
        yield fixed.replace('return a[LAST]', 'return a[62]'), 'E72'
        yield fixed.replace('LAST:u64=63', 'LAST:u64=4294967296'), 'E24'
        edit = (
            f'proc f(a:edit view<u{width},64>,x:u{width})->u{width} uses[read(a),write(a)]'
            'ensures [result==x] {edit a as w {w[63]=x;} loan a as r {return r[63];}}'
        )
        yield edit, 'OK'
        yield edit.replace('result==x', 'result==old(a[63])'), 'E72'
        dynamic = (
            f'proc f(a:view<u{width},64>,s:signal<u64>)->u{width} uses[read(a),acquire(s)] '
            'ensures [reads(s)==1, result==a[0]] {return a[acquire(s)&0];}'
        )
        yield dynamic, 'OK'
        yield dynamic.replace('&0', '&63'), 'E72'
        yield dynamic.replace('&0', '&127'), 'E24'
    row = (
        'proc f(a:receipt<u32,64>)->u32 uses[read(a),consume(a) on 0] '
        'ensures [consumed(a)] {for i in 0..64 {let x=a[i];} consume a->0;}'
    )
    yield row, 'OK'
    yield row.replace('0..64', '0..63'), 'E38'
    yield FIXED, 'OK'
    yield DYNAMIC, 'OK'
    yield CAPTURE, 'OK'
    yield DYNAMIC.replace(' limit 4', ''), 'E80'
    yield DYNAMIC.replace(' else return 9;', ''), 'E83'
    yield (
        DYNAMIC.replace(' else return 9;', '').replace('let mut', 'guard n<=4 else return 9; let mut'),
        'OK',
    )
    yield (
        DYNAMIC.replace(' else return 9;', '').replace('let mut', 'guard n<=5 else return 9; let mut'),
        'E83',
    )
    yield DYNAMIC.replace('x += 1;', 'if i==2 {return 8;} x+=1;'), 'OK'
    yield DYNAMIC.replace('x += 1;', 'x=0xffffffff; x+=1;'), 'E16'
    yield FIXED.replace('0..4', '0..0'), 'OK'
    yield FIXED.replace('0..4', '4..1'), 'E80'
    yield FIXED.replace('0..4', '0..257'), 'E80'
    yield FIXED.replace('0..4', '0..256'), 'OK'
    yield FIXED.replace('0..4', '0..0').replace('x += i;', 'x=missing;'), 'E13'
    yield FIXED.replace('let mut', 'let'), 'E82'
    yield FIXED.replace('let mut x:u32=0', 'let mut x=1==1'), 'E82'
    yield FIXED.replace('x += i', 'i = 1'), 'E82'
    yield FIXED.replace('x += i', 'let i=1'), 'E11'
    yield FIXED.replace('x += i', 'let v:u32=i; x+=v'), 'OK'
    yield FIXED.replace('x += i', 'let v:u32=i; x+=v').replace('return x', 'return v'), 'E13'
    yield FIXED.replace('x += i', 'for j in 0..i { x+=j; } x+=i'), 'OK'
    yield FIXED.replace('x += i', 'for j in 0..20 { for k in 0..64 { x += 1; } } x+=i'), 'E81'
    yield FIXED.replace('x += i', 'for i in 0..2 { x+=1; } x+=i'), 'E11'
    yield 'proc f(x:u32)->u32 uses[]{x=1;return x;}', 'E82'
    yield 'proc f()->u64 uses[]{let mut x:u64=3; x<<=2; x^=4; x-=1;return x;}', 'E16'
    yield 'proc f()->u64 uses[]{let mut x:u64=3; x<<=2; x^=4; x-%=1;return x;}', 'OK'
    yield LOOPS.replace('total +%= data[i]', 'total +%= data[0]'), 'E72'
    yield LOOPS.replace('0..WORDS {', '1..WORDS {'), 'E32'
    yield LOOPS.replace('stage dst[i]', 'stage dst[0]'), 'E35'
    yield LOOPS.replace('dst[i] = src[i]', 'dst[i] = src[0]'), 'E38'
    yield LOOPS.replace('0..WORDS {', '0..5 {'), 'E24'
    yield (
        'proc f(q:slot<u32,2>, n:u32)->u32 uses[publish(q) on 0]{for i in 0..n limit 2 {stage q[i]=i;} else cancel q->1; publish q->0;}',
        'E37',
    )
    yield (
        'proc f(q:slot<u32,2>)->u32 uses[publish(q) on 0]{for i in 0..2 {stage q[i]=i;guard i<1 else cancel q->1;}publish q->0;}',
        'OK',
    )
    yield (
        'proc f(a:receipt<u32,1>,n:u32)->u32 uses[read(a),consume(a) on 0]{for i in 0..n limit 1 {let x=a[i];} else retain a->1; consume a->0;}',
        'E38',
    )
    yield (
        'proc f(x:u32)->u32 uses[]{let mut sum:u32=0; if x==0{sum=7;}else if x==1{sum=8;}else{sum=9;} return sum;}',
        'OK',
    )
    yield 'proc f(x:u32)->u32 uses[]{let mut v=3; if x<4{v=6;} else return 1; return 2;}', 'E02'
    yield 'proc f(x:u32)->u32 uses[]{let mut y:u32=0; if x==0{y=1;}else{return 9;}return y;}', 'OK'
    yield (
        'fn g(x:u32)->u32 requires [x<4] ensures [result==x] = x;proc f(n:u32)->u32 uses[]{let mut total:u32=0;for i in 0..n limit 4 {total+%=g(i);}else return 0;return total;}',
        'OK',
    )
    yield (
        'fn g(x:u32)->u32 requires [x<3] = x;proc f(n:u32)->u32 uses[]{let mut total:u32=0;for i in 0..n limit 4 {total+%=g(i);}else return 0;return total;}',
        'E76',
    )
    yield (
        'proc f(n:u32)->u32 uses[]{let mut x:u32=0;let mut y:u32=0; if n==0{x=1;y=2;}else{x=2;y=1;}return x+y;}',
        'OK',
    )


class IterationTests(unittest.TestCase):
    def test_product_joins_keep_definedness_and_replay_both_kinds_of_rejection(self):
        module, (proof,) = compile_with_proofs(MIN_PRODUCT)
        self.assertIn(solver_bridge.PRODUCT_JOINS, proof.query)
        self.assertIn('(set-option :timeout 5000)', proof.query)
        self.assertEqual(proof.query.count('(assert (not claim0))'), 1)
        for condition, cause in [('result<=8', 'false'), ('result-10==0', 'undefined')]:
            with self.assertRaises(AidError) as failed:
                compile_source(MIN_PRODUCT.replace('result<=9', condition))
            self.assertEqual(failed.exception.code, 'E72')
            model = failed.exception.counterexample
            self.assertEqual(model['cause'], cause)
            inputs = model['inputs']
            args = [int(inputs['x']), [int(inputs[f'a[{i}]']) for i in range(16)]]
            actual = run(module, 'floor_word', args)['result']
            self.assertEqual(actual, int(model['result']))
            self.assertTrue(actual > 8 if cause == 'false' else actual < 10)

    def test_product_strategy_distinguishes_independent_joins_and_other_proof_classes(self):
        marker = '; aid: scalar joins\n'
        product = '(define-fun y () (_ BitVec 32) (bvmul x x))\n'
        disjoint = ''.join(f'(define-fun u{i} () Bool (or f g))\n' for i in range(32))
        query = marker + product + disjoint
        self.assertEqual(solver_bridge.check_command(query), solver_bridge.PRODUCT_JOINS)
        for other in [
            query.replace('(or f g)', 'f', 1),
            query.replace(marker, ''),
            query.replace(product, ''),
            query + '; aid: symbolic product\n',
            query + '; aid: indexed history\n',
        ]:
            self.assertNotEqual(solver_bridge.check_command(other), solver_bridge.PRODUCT_JOINS)

    def test_reconverging_paths_preserve_values_and_definedness(self):
        module, (proof,) = compile_with_proofs(LAST_BIT)
        self.assertEqual(proof.query.count(solver_bridge.BOUNDED_CONTEXT), 3)
        self.assertEqual(proof.query.count('(assert (not claim'), 3)
        self.assertIn('(set-option :timeout 5000)', proof.query)
        for i in range(32):
            self.assertEqual(run(module, 'top', [1 << i])['result'], i + 1 if i < 22 else 0)
        for change, cause in [(('<=22', '<=21'), 'false'), (('result==22', '(result-23)==0'), 'undefined')]:
            with self.assertRaises(AidError) as failed:
                compile_source(LAST_BIT.replace(*change))
            self.assertEqual(failed.exception.code, 'E72')
            witness = failed.exception.counterexample
            self.assertEqual(witness['cause'], cause)
            self.assertEqual(run(module, 'top', [int(witness['inputs']['x'])])['result'], 22)

    def test_join_budget_counts_logical_or_and_keeps_bitvector_or_distinct(self):
        # Ten doublings contain 1023 inlined joins, without a single ite.
        term = '(define-fun a0 () Bool true)\n'
        for i in range(10):
            term += f'(define-fun a{i + 1} () Bool (or a{i} a{i}))\n'
        small = term + '(define-fun b () Bool (or a10 true))\n'
        over = small + '(define-fun c () Bool (or false b))\n'
        self.assertFalse(solver_bridge.large_context(small))
        self.assertTrue(solver_bridge.large_context(over))
        self.assertFalse(solver_bridge.large_context(over.replace('(or ', '(bvor ')))
        self.assertEqual(solver_bridge.check_command(over), '(check-sat)')
        for marker in ('; aid: scalar joins\n', '; aid: event order\n'):
            self.assertEqual(solver_bridge.check_command(marker + over), solver_bridge.BOUNDED_CONTEXT)

    def test_bounded_context_keeps_the_claim_and_counterexample(self):
        source = shared_selections()
        module, (proof,) = compile_with_proofs(source)
        self.assertIn(solver_bridge.BOUNDED_CONTEXT, proof.query)
        self.assertIn('(set-option :timeout 5000)', proof.query)
        self.assertEqual(proof.query.count('(assert (not claim0))'), 1)
        self.assertEqual(module.ir, compile_source(source.replace('ensures [result<=12]', '')).ir)
        with self.assertRaises(AidError) as failed:
            compile_source(source.replace('<=12', '<=11'))
        self.assertEqual(failed.exception.code, 'E72')
        witness = failed.exception.counterexample
        self.assertEqual(witness['cause'], 'false')
        self.assertEqual(run(module, 'f', [int(witness['inputs']['x'])])['result'], 12)

    def test_context_weight_counts_repeated_use_only_for_contextual_queries(self):
        term = '(define-fun a0 () Bool (ite true false true))\n'
        for i in range(10):
            term += f'(define-fun a{i + 1} () Bool (or a{i} a{i}))\n'
        for marker in ('; aid: scalar joins\n', '; aid: event order\n'):
            self.assertEqual(solver_bridge.check_command(marker + term), solver_bridge.check_command(marker))
            over = term + '(define-fun a11 () Bool (and a0 a10))\n'
            self.assertEqual(solver_bridge.check_command(marker + over), solver_bridge.BOUNDED_CONTEXT)
            self.assertEqual(solver_bridge.check_command(over), '(check-sat)')

    def test_controls(self):
        for i, (src, status) in enumerate(loop_cases()):
            with self.subTest(case=i):
                try:
                    m = compile_source(src)
                    _ = m.ir
                except AidError as ex:
                    self.assertEqual(ex.code, status, ex)
                else:
                    self.assertEqual(status, 'OK', src)

    def test_fixed_and_nested(self):
        self.assertEqual(run(compile_source(FIXED), 'f', [])['result'], 6)
        self.assertEqual(run(compile_source(FIXED.replace('0..4', '0..0')), 'f', [])['result'], 0)
        nested = FIXED.replace('x += i;', 'for j in 0..i { x += j; }')
        self.assertEqual(run(compile_source(nested), 'f', [])['result'], 4)

    def test_prefix_and_model_trace(self):
        m = compile_source(LOOPS)
        self.assertEqual(m.ir.count('phi i64'), 4)
        self.assertEqual(describe(m)['procedures'][0]['loops'][0]['maximum_iterations'], 4)
        row = [MAX, 1, 7, 9]
        for n in (0, 1, 2, 3, 4, 5, 0xFFFF_FFFF):
            got = run(m, 'sum_prefix', [row, n])
            k = n if n <= 4 else 0
            self.assertEqual(got['result'], sum(row[:k]) & MAX)
            self.assertEqual(got['events'], [['read', 'data', i] for i in range(k)])
        src = dict(row=row, head=0xFFFF_FFFF, next=0)
        dst = dict(row=[0] * 4, tail=17, next=18)
        out = run(m, 'copy_words', [src, dst])
        self.assertEqual(out['slots']['dst']['row'], row)
        self.assertEqual(out['events'][-2:], [['release', 'dst', 18], ['release', 'src', 0]])

    def test_bound_is_evaluated_once(self):
        mod = compile_source(CAPTURE)
        self.assertEqual(mod.ir.count('load atomic'), 1)
        for n in (0, 1, 4, 5):
            out = run(mod, 'f', [n])
            self.assertEqual(out['events'], [['acquire', 's']])
            self.assertEqual(out['result'], n if n <= 4 else 9)

    def test_bad_phi_and_limit_in_graph(self):
        m = compile_source(DYNAMIC)
        g = m.graphs['f']
        for k, b in enumerate(g.blocks):
            if b.instructions and isinstance(b.instructions[0], ScalarPhi):
                for invalid in [
                    replace(b.instructions[0], incoming=()),
                    replace(b.instructions[0], result=Ref('t300', 64)),
                ]:
                    bad = replace(b, instructions=(invalid, *b.instructions[1:]))
                    with self.assertRaises(InvalidGraph):
                        verify_graph(
                            m.procs['f'], Graph((*g.blocks[:k], bad, *g.blocks[k + 1 :])), m.target
                        )
                break
        else:
            self.fail('no scalar phi')
        src = DYNAMIC.replace(' else return 9;', '').replace('let mut', 'guard n<=4 else return 9; let mut')
        m = compile_source(src)
        blocks = []
        for b in m.graphs['f'].blocks:
            ins = tuple(
                replace(x, args=(x.args[0], Ref(2, 32))) if getattr(x, 'op', '') == 'limit' else x
                for x in b.instructions
            )
            blocks.append(replace(b, instructions=ins))
        with self.assertRaisesRegex(InvalidGraph, 'limit'):
            verify_graph(m.procs['f'], Graph(tuple(blocks)), m.target)
