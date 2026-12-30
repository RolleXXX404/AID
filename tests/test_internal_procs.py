"""Effects, pre-state, post-state and exclusive call borrows."""

from dataclasses import replace
from pathlib import Path
import unittest

from abi import describe, interface
from check import compile_source, compile_with_proofs
from flow import Compute, Graph, render
from flowcheck import InvalidGraph, verify_graph
from model import run
from postcheck import group_claims
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
PAIR = (ROOT / 'examples/systems/composition.aid').read_text('ascii')
NORMALIZE = (ROOT / 'examples/arithmetic/normalize.aid').read_text('ascii')

SET = """internal proc put(dst:edit view<u32,1>, v:u32)->u32
uses[read(dst),write(dst)] ensures[result==0,dst[0]==v,!unwritten(dst)] {
    dst[0]=v; return 0;
} """
STEP = """proc step(p:edit view<u32,1>, x:u32)->u32 uses[read(p),write(p)]
ensures[result==0,p[0]==x,!unwritten(p)]{return put(&mut p,x);}"""
TRANSFER = """internal proc transfer(src:loan view<u32,1>,dst:edit view<u32,1>)->u32
uses[read(src),read(dst),write(dst)] ensures[dst[0]==src[0],result==0] {
    dst[0]=src[0]; return 0;
}
proc copy(a:edit view<u32,1>,b:edit view<u32,1>)->u32
uses[read(a),read(b),write(a),write(b)] ensures[b[0]==old(a[0]),unwritten(a)] {
    return transfer(&a,&mut b);
}"""
RESTORE = """internal proc maybe(p:edit view<u32,1>, x:u32)->u32 uses[read(p),write(p)]
ensures[result==x, x==0=>unwritten(p), x!=0=>!unwritten(p),p[0]==old(p[0])] {
    if x==0 {return 0;}
    let v=p[0]; p[0]=1; p[0]=v;
    return x;
}
proc check(dst:edit view<u32,1>, k:u32)->u32 uses[read(dst),write(dst)]
ensures[result==k,k==0=>unwritten(dst),k!=0=>!unwritten(dst),dst[0]==old(dst[0])] {
    let a=maybe(&mut dst,k); return a;
}"""
CHOOSE = (
    SET
    + """proc maybe_set(p:edit view<u32,1>,k:u32)->u32 uses[read(p),write(p)]
ensures[k==0=>unwritten(p)&&p[0]==old(p[0]), k!=0=>!unwritten(p)&&p[0]==42] {
    if k!=0 { let r=put(&mut p,42); }
    return 0;
}"""
)
MOVE = (
    SET
    + """proc move_it(p:own view<u32,1>)->u32 uses[read(p),write(p)]
ensures[p[0]==8,!unwritten(p)] {
    let next=move p;
    edit next as w {let done=put(&mut w,8);}
    drop next;
    return 0;
}"""
)
FORWARD = (
    SET
    + """proc batch(p:edit view<u32,1>)->u32 uses[read(p),write(p)]
ensures[p[0]==4,!unwritten(p),result==0] {
    let mut rc:u32=0;
    for i in 0..5 {rc=put(&mut p,i);}
    return rc;
}"""
)
SIGNAL = (
    SET
    + """proc take(p:edit view<u32,1>,s:signal<u32>)->u32
uses[read(p),write(p),acquire(s)]
ensures[reads(s)==1,p[0]==observed(s,0),result==0] {return put(&mut p,acquire(s));}"""
)
SWAP = """internal proc swap(a:edit view<u32,1>, b:edit view<u32,1>)->u32
uses[read(a),read(b),write(a),write(b)] ensures[a[0]==old(b[0]),b[0]==old(a[0])]{
    let t=a[0];a[0]=b[0];b[0]=t;return 0;
}
proc reverse(p:edit view<u32,1>,q:edit view<u32,1>)->u32
uses[read(p),read(q),write(p),write(q)] ensures[p[0]==old(q[0]),q[0]==old(p[0])]{
    return swap(&mut q,&mut p);
}"""
MODULE = 'module hw {pub ' + SET + '} use hw::put as set; ' + STEP.replace('put(', 'set(')
PRESERVED = (
    SET
    + """proc sample(p:edit view<u32,1>,a:loan view<u32,4>)->u32
uses[read(p),write(p),read(a)] {
    guard p[0]<4 else return 0;
    let saved=p[0];
    let rc=put(&mut p,42);
    return a[saved];
}"""
)
SEQUENCED = (
    SET
    + """fn head(r:loan view<u32,1>)->u32 uses[read(r)]
requires[r[0]<4] ensures[result==r[0]] = r[0];
proc f(v:edit view<u32,1>)->u32 uses[read(v),write(v)] ensures[result==3] {
    let rc=put(&mut v,3);
    return head(&v);
}"""
)


def cases():
    for src in (
        NORMALIZE,
        NORMALIZE.replace('f32', 'f64'),
        SET + STEP,
        TRANSFER,
        RESTORE,
        CHOOSE,
        MOVE,
        FORWARD,
        SIGNAL,
        SWAP,
        MODULE,
        PRESERVED,
        SEQUENCED,
    ):
        yield src, 'OK'
    for old, new, code in (
        ('state.iteration < 999 else', 'state.iteration <= 999 else', 'E76'),
        ('s.iteration < 999]', 's.iteration <= 999]', 'E76'),
        ('tag == 4', 'tag == 5', 'E72'),
        ('s.iteration < 1000]', 's.iteration < 1000 && s.iteration > 1001]', 'E75'),
        ('requires [s.iteration < 1000]', '', 'E16'),
        ('requires [s.iteration < 1000]', 'requires [tag == 4 => s.iteration < 1000]', 'E16'),
        ('requires [s.iteration < 1000]', 'requires [s.tag < 1000]', 'E16'),
        ('s.iteration < 1000]', '1000 > s.iteration]', 'OK'),
        ('write(state)', 'write(state),write(state)', 'E23'),
        ('advance(&mut s, 3)', 'twice(&mut s)', 'E78'),
    ):
        yield PAIR.replace(old, new, 1), code
    for old, new, code in (
        ('&mut p', '&p', 'E77'),
        ('&mut p', 'p', 'E77'),
        ('edit', 'loan', 'E98'),
        ('write(p)', 'read(p)', 'E23'),
        ('read(p),write(p)', 'read(p)', 'E21'),
        ('read(p),write(p)', 'write(p)', 'E21'),
        ('view<u32,1>', 'view<u32,2>', 'E77'),
        ('return put(&mut p,x);', 'return put(&mut p,x)+%1;', 'E77'),
        ('return put(&mut p,x);', 'p[0]=put(&mut p,x);return 0;', 'E77'),
        ('return put(&mut p,x);', 'loan p as alias {return put(&mut p,x);}', 'E95'),
        ('return put(&mut p,x);', 'loan p as alias {return put(&mut alias,x);}', 'E95'),
        ('return put(&mut p,x);', 'return put(&mut p,&p);', 'E77'),
    ):
        yield SET + STEP.replace(old, new), code
    for ty in ('slot<u32,1>', 'receipt<u32,1>', 'signal<u32>', 'own view<u32,1>', 'view<u64,1>'):
        yield f'internal proc bad(a:{ty})->u32 uses[]{{return 0;}}', 'E77'
    yield SET.replace('internal proc', 'fn') + STEP, 'E77'
    yield SET.replace('internal proc', 'proc') + STEP, 'E78'
    yield SET.replace('dst[0]==v', 'dst[0]==old(dst[0])') + STEP, 'E72'
    yield SET.replace('dst[0]==v,', '') + STEP, 'E72'
    yield SET.replace(',!unwritten(dst)', '') + STEP, 'E72'
    yield SET.replace('!unwritten(dst)', 'unwritten(dst)') + STEP, 'E72'
    yield SET + STEP.replace('edit', 'loan').replace(',write(p)', ''), 'E95'
    yield SET + STEP.replace('v:', 'q:').replace('put(&mut p,x)', 'put(&mut p,put(&mut p,x))'), 'E77'
    yield TRANSFER.replace('&mut b', '&mut a'), 'E95'
    yield TRANSFER.replace('&a,&mut b', '&b,&mut b'), 'E95'
    yield TRANSFER.replace('&a,&mut b', '&mut a,&mut b'), 'E77'
    yield SWAP.replace('&mut q,&mut p', '&mut p,&mut p'), 'E95'
    yield SWAP.replace('&mut q,&mut p', '&mut q,&q'), 'E77'
    yield MOVE.replace('&mut w', '&mut next'), 'E95'
    yield MOVE.replace('&mut w', '&mut p'), 'E94'
    yield MOVE.replace('drop next;', ''), 'E96'
    yield MODULE.replace('pub internal', 'internal'), 'E86'
    yield PRESERVED.replace('a[saved]', 'a[p[0]]'), 'E24'
    yield SEQUENCED.replace('put(&mut v,3)', 'put(&mut v,4)'), 'E76'
    yield RESTORE.replace('x==0=>unwritten(p),', ''), 'E72'
    yield RESTORE.replace('if x==0 {return 0;}', 'if x==0 {p[0]=p[0];return 0;}'), 'E72'
    yield CHOOSE.replace('p[0]==42', 'p[0]==43'), 'E72'
    yield SIGNAL.replace('reads(s)==1', 'reads(s)==2'), 'E72'
    for width in (32, 64):
        body = f"""internal proc set_index(data:edit view<u{width},2>)->u32
        uses [read(data),write(data)] ensures [data[1]<4] {{data[1]=2; return 0;}}
        proc get(buf:edit view<u{width},2>, numbers:loan view<u32,4>)->u32
        uses [read(numbers), read(buf), write(buf)] {{
            let code=set_index(&mut buf);
            return numbers[buf[1]];
        }}"""
        yield body, 'OK'
        yield body.replace('data[1]<4', '3>=data[1]'), 'OK'
        yield body.replace('data[1]<4', 'result==0=>data[1]<4'), 'E24'
        yield body.replace('data[1]<4', 'data[1]<5'), 'E24'
        yield body.replace('data[1]<4', 'data[1]==2'), 'OK'
        yield body.replace('buf[1]]', 'buf[0]]'), 'E24'
        yield body.replace('return numbers', 'buf[1]=5;return numbers'), 'E24'
        yield body.replace('data[1]=2', 'data[1]=6'), 'E72'
        yield body.replace('data[1]<4', 'data[1]<4 || data[1]>=4'), 'E24'
        yield body.replace('data[1]<4', 'old(data[1])<4'), 'E72'
        yield (
            body.replace('let code=', 'if buf[0]==0 {let code=').replace(
                'return numbers', '}return numbers'
            ),
            'E24',
        )
    yield (
        NORMALIZE.replace(
            'uses [fp, read(data), write(data)]\n    ensures [result == 0, !unwritten(data)] {\n    let status',
            'uses [read(data), write(data)] {\n    let status',
        ),
        'E18',
    )
    yield 'internal proc inner()->u32 uses[]{return 0;} fn outer()->u32=inner();', 'E77'
    yield 'internal proc loop_()->u32 uses[]{return loop_();}', 'E78'
    yield 'internal fn bad()->u32=0;', 'E02'
    yield 'internal proc bad()->u32 {return 0;}', 'E02'
    yield 'internal proc bad()->u32 uses[]=0;', 'E02'
    yield (
        'fn head(a:loan view<u32,1>)->u32 uses[read(a)]=a[0]; proc p(mut:loan view<u32,1>)->u32 uses[read(mut)]{return head(&mut);}',
        'OK',
    )


class InternalTests(unittest.TestCase):
    def test_scoped_borrows_inside_helpers_preserve_the_external_trace(self):
        source = """internal proc f(v:edit view<u32,1>)->u32 uses[read(v),write(v)] {
            edit v as slot1 {slot1[0]=17;}
            loan v as frozen {return frozen[0];}
        }
        fn check_value(v:loan view<u32,1>)->u32 uses[read(v)]{loan v as tmp{return tmp[0];}}
        proc g(dst:edit view<u32,1>)->u32 uses[read(dst),write(dst)]{
            let status=f(&mut dst);return check_value(&dst);
        }"""
        output = run(compile_source(source), 'g', [[0]], store_values=True)
        self.assertEqual(output['result'], 17)
        self.assertEqual(
            output['events'], [['store', 'dst', 0, 17], ['read', 'dst', 0], ['read', 'dst', 0]]
        )

    def test_examples_and_failures(self):
        for number, (text, expected) in enumerate(cases()):
            with self.subTest(case=number):
                try:
                    compile_source(text)
                except AidError as ex:
                    self.assertEqual(ex.code, expected, str(ex))
                else:
                    self.assertEqual(expected, 'OK')

    def test_nested_state_and_old(self):
        m, proofs = compile_with_proofs(PAIR)
        self.assertEqual([p.call_checks for p in proofs], [0, 2, 1])
        self.assertEqual([p.conditions for p in proofs], [4, 6, 5])
        self.assertEqual(list(m.exports), ['step_pair'])
        with self.assertRaises(ValueError):
            run(m, 'advance', [{'iteration': 0, 'tag': 0}, 3])
        self.assertNotIn('twice(', interface(m, 'c'))
        self.assertNotIn('fn advance', interface(m, 'rust'))
        info = describe(m)
        (exported,) = info['procedures']
        self.assertEqual((exported['call_depth'], exported['call_limit']), (2, 3))
        self.assertTrue(all(f['effectful'] for f in info['functions']))
        self.assertIn('call twice(&mut state)', render(m.procs['step_pair'], m.graphs['step_pair']))
        for i in [0, 3, 998, 999, 1000, 2**32 - 1]:
            initial = {'iteration': i, 'tag': 9}
            reply = run(m, 'step_pair', [initial], store_values=True)
            self.assertEqual(initial, {'iteration': i, 'tag': 9})
            self.assertEqual(reply['result'], int(i >= 999))
            want = initial if i >= 999 else {'iteration': i + 2, 'tag': 4}
            self.assertEqual(reply['objects']['state'], want)
            stores = [e for e in reply['events'] if e[0] == 'store']
            self.assertEqual(
                stores,
                []
                if i >= 999
                else [
                    ['store', 'state', 'iteration', i + 1],
                    ['store', 'state', 'tag', 3],
                    ['store', 'state', 'iteration', i + 2],
                    ['store', 'state', 'tag', 4],
                ],
            )

    def test_second_requirement_sees_the_first_write(self):
        code = PAIR.replace('s.iteration < 999]', 's.iteration <= 999]')
        for group in (1, 8):
            with group_claims(group), self.assertRaises(AidError) as err:
                compile_source(code)
            self.assertEqual(err.exception.code, 'E76')
            trace = err.exception.counterexample
            self.assertEqual(trace['inputs']['s.iteration'], '999')
            self.assertEqual(trace['arguments'], {'s.iteration': '1000', 's.tag': '3', 'tag': '4'})
            self.assertEqual(trace['callee'], 'advance')

    def test_no_hidden_implementation_facts_or_synthetic_input(self):
        for remove in ('dst[0]==v,', ',!unwritten(dst)'):
            with self.assertRaises(AidError) as err:
                compile_source(SET.replace(remove, '') + STEP)
            ex = err.exception
            self.assertEqual(ex.code, 'E72')
            self.assertTrue(ex.counterexample['modular'])
            self.assertEqual(set(ex.counterexample['inputs']), {'x', 'p[0]'})
        # The input snapshot at a call is not necessarily the caller's entry state.
        source = RESTORE.replace('let a=maybe', 'dst[0]=42; let a=maybe').replace(
            'k==0=>unwritten(dst),k!=0=>!unwritten(dst),dst[0]==old(dst[0])', '!unwritten(dst),dst[0]==42'
        )
        m = compile_source(source)
        self.assertEqual(run(m, 'check', [[12], 0])['objects']['dst'], [42])

    def test_conditional_effect_and_writeback(self):
        for k in (0, 1, 77):
            result = run(compile_source(RESTORE), 'check', [[19], k])
            self.assertEqual(result['objects']['dst'], [19])
            self.assertEqual(len(result['events']), 0 if k == 0 else 3)
            reply = run(compile_source(CHOOSE), 'maybe_set', [[19], k])
            self.assertEqual(reply['objects']['p'], [42 if k else 19])
            self.assertEqual(reply['events'], [['store', 'p', 0]] if k else [])

    def test_exact_arguments_and_read_order(self):
        packet = {'reads': [39, 41]}
        result = run(compile_source(SIGNAL), 'take', [[9], packet])
        self.assertEqual(result['objects']['p'], [39])
        self.assertEqual(len(result['events']), 2)
        self.assertEqual(result['events'][0][0:2], ['acquire', 's'])
        self.assertEqual(result['events'][1], ['store', 'p', 0])
        self.assertEqual(run(compile_source(MOVE), 'move_it', [[3]])['objects']['p'], [8])
        reverse = compile_source(SWAP)
        self.assertEqual(run(reverse, 'reverse', [[4], [5]])['objects'], {'p': [5], 'q': [4]})
        same = [1]
        with self.assertRaisesRegex(ValueError, 'aliases'):
            run(reverse, 'reverse', [same, same])

    def test_cfg_verifies_exclusivity_and_effects_independently(self):
        m = compile_source(SWAP)
        f = m.procs['reverse']
        earlier = {'swap': verify_graph(m.procs['swap'], m.graphs['swap'], m.target)}
        (block,) = m.graphs['reverse'].blocks
        (inst,) = block.instructions
        self.assertIsInstance(inst, Compute)
        a, b = inst.args
        for args in [
            (a, a),
            (replace(a, mutable=False), b),
            (replace(a, mutable=1), b),
            (replace(a, resource='p'), b),
        ]:
            graph = Graph((replace(block, instructions=(replace(inst, args=args),)),))
            with self.assertRaises(InvalidGraph):
                verify_graph(f, graph, m.target, earlier)
        for i in range(len(f.effects)):
            bad = replace(f, effects=f.effects[:i] + f.effects[i + 1 :])
            with self.assertRaises(InvalidGraph):
                verify_graph(bad, m.graphs['reverse'], m.target, earlier)

    def test_verified_callee_and_memory_summary(self):
        m = compile_source(SET + STEP)
        entry = m.procs['step']
        declaration = m.procs['put']
        with self.assertRaises(InvalidGraph):
            verify_graph(entry, m.graphs['step'], m.target, {'put': declaration})
        with self.assertRaises(InvalidGraph):
            verify_graph(replace(declaration, effectful=False), m.graphs['put'], m.target)
        # A caller cannot repurpose a verified object after editing a contract.
        m.procs['put'] = replace(declaration, ensures=())
        with self.assertRaises(ValueError):
            m.for_build((SET + STEP).encode())
        with self.assertRaises(AidError) as err:
            _ = m.ir
        self.assertEqual(err.exception.code, 'E72')

    def test_loop_and_precision(self):
        for loops in ('expand', 'keep', '2', 'auto'):
            for width in ('f32', 'f64'):
                m = compile_source(NORMALIZE.replace('f32', width), loops=loops)
                data = list(range(64))
                actual = run(m, 'process', [data])
                self.assertEqual(actual['objects']['data'], [x / 2 for x in data])
                self.assertEqual(len(actual['events']), 128)
                self.assertIn('@aid.fn.normalize', m.llvm_ir(loops=loops))
            m = compile_source(FORWARD, loops=loops)
            self.assertEqual(run(m, 'batch', [[7]])['objects']['p'], [4])
            self.assertIn('call i32 @aid.fn.put', m.llvm_ir(loops=loops))
