"""Inductive base, arbitrary step, early return, zero trip, exit and independent CFG checks."""

from dataclasses import replace
from pathlib import Path
import unittest
from unittest.mock import patch

from abi import describe
from bundle import generate
from check import compile_source, compile_with_proofs
from flow import Ref, Step, Walk, Repeat, render
from flowcheck import verify_graph, InvalidGraph
from model import run
from postcheck import group_claims
from proof_profile import Session
from syntax import AidError
from test_unknown_profile import snapshot
import unknown_profile
import solver_bridge

FILL = (Path(__file__).resolve().parents[1] / 'examples/systems/invariant.aid').read_text('ascii')
COUNT = """proc count(n:u32) -> u32 uses []
    ensures [n <= 65536 => result == n, n>65536 => result==0] {
    guard n <= 65536 else return 0;
    let mut x:u32=0;
    for i in 0..n limit 65536 invariant [i<=n,x==i] {
        x = x+1;
    }
    return x;
}"""
EMPTY = """proc zero()->u32 uses[] ensures[result==0]{
    let mut x:u32=0;
    for i in 0..0 invariant[x==i] { x=7; }
    return x;
}"""
BASE = """proc f(n:u32)->u32 uses[]{
    for i in 0..n limit 65536 invariant[i<=n] {} else return 1;
    return 0;
}"""
CAPTURE = """proc f(n:u32,capacity:u32)->u32 uses[] ensures[n<=capacity && capacity<=65536=>result==n] {
    guard capacity<=65536 else return 0;
    guard n<=capacity else return 0;
    let length=n;
    let mut done:u32=0;
    for i in 0..length limit 65536 invariant[i<=length,length<=capacity,i==done] {
        done+=1;
    }
    return done;
}"""
FROZEN = """proc f(n:u32)->u32 uses[] ensures[n<=8=>result==n,n>8=>result==9]{
    let mut end=n;
    let mut x:u32=0;
    for i in 0..end limit 8 invariant[i<=n,x==i] { x+=1; end=7; } else return 9;
    return x;
}"""
EARLY = """proc stop(n:u32,cut:u32)->u32 uses[]
    ensures[n>65536=>result==0,n<=65536&&cut<n=>result==cut,n<=65536&&cut>=n=>result==n]{
    let mut done:u32=0;
    for i in 0..n limit 65536 invariant[done==i,i<=cut]{
        guard i!=cut else return done;
        done+=1;
    }else return 0;
    return done;
}"""
CALL = """fn next(k:u32)->u32 requires[k<65536] ensures[result==k+1]=k+1;
proc run(n:u32)->u32 uses[] ensures[n<=65536=>result==n,n>65536=>result==0]{
    let mut done:u32=0;
    for i in 0..n limit 65536 invariant[i<=n,done==i]{
        done=next(done);
    }else return 0;
    return done;
}"""
RECORD = """record Progress {done:u32; tag:u64;}
proc advance(s:edit Progress, count:u32) -> u32 uses [read(s), write(s)]
    ensures[count<=65536=>s.done==count, s.tag==old(s.tag), count>65536=>unwritten(s)]{
    guard count<=65536 else return 1;
    s.done=0;
    for i in 0..count limit 65536 invariant[i<=count, s.done==i,s.tag==old(s.tag)]{
        s.done=i+1;
    }
    return 0;
}"""
NESTED = """proc f(n:u32,m:u32)->u32 uses[] ensures[n<=8&&m<=8=>result==n]{
    guard n<=8 else return 0;
    guard m<=8 else return 0;
    let mut x:u32=0;
    for i in 0..n limit 8 invariant[i<=n,x==i]{
        let mut y:u32=0;
        for j in 0..m limit 8 invariant[j<=m,y==j,x==i,i<8]{
            y+=1;
        }
        x+=1;
    }
    return x;
}"""
STATIC = """proc looped()->u32 uses[] ensures[result==65536]{
  let mut x:u32=0;
  for i in 0..65536 invariant[x==i]{x+=1;}
  return x;
}"""
PAIR = """proc f(d:edit buffer<u32,8>, probe:u32)->u32 uses[read(d),write(d)]
  ensures[probe<8=>d[probe]==probe]{
  for i in 0..8 invariant[probe<i=>d[probe]==probe] { d[i]=i; }
  return 0;
}"""
UNKNOWN = """proc f(n:u32)->u32 uses[] ensures[result<=8,result<=9]{
    let mut x:u32=0;
    for i in 0..n limit 8 invariant[x==i] {x+=1;} else return 0;
    return x;
}"""


def cases():
    for text in [
        COUNT,
        FILL,
        EMPTY,
        BASE,
        CAPTURE,
        EARLY,
        FROZEN,
        CALL,
        RECORD,
        NESTED,
        STATIC,
        PAIR,
        UNKNOWN,
    ]:
        yield text, 'OK'
    for k in (0, 1, 2, 4, 16, 63, 64, 256, 576, 4096, 65535, 65536):
        yield STATIC.replace('65536', str(k)), 'OK'
        yield STATIC.replace('65536', str(k)).replace('x:u32=0', 'x:u32=1'), 'E88'
        if k:
            yield STATIC.replace('65536', str(k)).replace('x+=1;', f'if i!={k - 1}{{x+=1;}}'), 'E88'
    for old, new, code in [
        ('i<=n,x==i', 'i>n,x==i', 'E88'),
        ('i<=n,x==i', 'i<n,x==i', 'E88'),
        ('i<=n,x==i', 'x==i && i<=n', 'OK'),
        ('i<=n,x==i', 'i<=n,x<=i', 'E72'),
        ('i<=n,x==i', 'i<=n', 'E16'),
        ('i<=n,x==i', 'x==i,result==0', 'E70'),
        ('i<=n,x==i', 'x==i,unknown==0', 'E70'),
        ('i<=n,x==i', 'x==i,i', 'E71'),
        ('i<=n,x==i', 'x==i,i==0=>i-1==0', 'E88'),
        ('i<=n,x==i', 'x==i,i>0=>i-1<i', 'OK'),
        ('i<=n,x==i', 'x==i,i==0 || i-1<i', 'OK'),
        ('i<=n,x==i', 'x==i,i!=0 && i-1<i', 'E88'),
        ('i<=n,x==i', '', 'E70'),
        ('limit 65536', 'limit 65537', 'E80'),
        ('limit 65536', 'limit 65535', 'E83'),
        ('guard n <= 65536 else return 0;', '', 'E83'),
        ('0..n', '1..n', 'E80'),
        ('x = x+1;', 'x=x+2;', 'E88'),
        ('x = x+1;', 'return x;', 'E80'),
        ('x = x+1;', 'i=4;', 'E82'),
        ('return x;', 'return i;', 'E13'),
        ('return x;', 'return 65536;', 'E72'),
    ]:
        yield COUNT.replace(old, new), code
    yield BASE.replace('i<=n', 'i!=3'), 'E88'
    for bound in ('-1', '-7', '-256'):
        yield EMPTY.replace('0..0', f'0..{bound}'), 'E80'
        yield 'proc f()->u32 uses[]{for i in 0..' + bound + ' {} return 0;}', 'E80'
    yield EMPTY.replace('0..0', '0..-0'), 'OK'
    yield BASE.replace('n:u32', 'n:u64'), 'E83'
    yield EMPTY.replace('x==i', 'x!=i'), 'E88'
    yield EMPTY.replace('x==i', '1/i==0'), 'E88'
    yield FROZEN.replace('end=7;', 'end=4294967295;'), 'OK'
    yield EARLY.replace('i<=cut', 'i<=n'), 'E72'
    yield EARLY.replace('else return done', 'else return 2'), 'E72'
    yield CALL.replace('k<65536', 'k<65536 && k!=17'), 'E76'
    yield CALL.replace('result==k+1', 'result<=65536'), 'E88'
    yield RECORD.replace('s.done=i+1;', 's.done=i;'), 'E88'
    yield RECORD.replace('s.done=i+1;', 's.tag=0;s.done=i+1;'), 'E88'
    yield RECORD.replace('s.done=0;', ''), 'E88'
    # The direct store touches only done. Keep the postcondition on tag
    # and remove just the redundant invariant, then violate the frame.
    framed = RECORD.replace(',s.tag==old(s.tag)', '')
    yield framed, 'OK'
    yield framed.replace('s.done=i+1;', 'if i==0 {s.tag=0;}s.done=i+1;'), 'E72'
    yield PAIR.replace('d[i]=i;', 'd[i]=7;'), 'E88'
    yield PAIR.replace('probe<i=>d[probe]==probe', 'i<=8'), 'E72'
    yield FILL.replace('data[i] = value;', 'data[i] = value; data[65535]=value;'), 'E72'
    yield FILL.replace('data[i] = value;', 'data[i] = 0;'), 'E88'
    yield FILL.replace('data[i] = value;', ''), 'E88'
    yield FILL.replace('i > 0 => !unwritten(data),', ''), 'E72'
    yield FILL.replace('probe < i => data[probe] == value', 'data[i] == value'), 'E88'
    yield (
        FILL.replace(
            'probe < i => data[probe] == value',
            'probe < i => data[probe] == value, i==65536=>data[i]==value',
        ),
        'E88',
    )
    yield NESTED.replace('y+=1;', 'y+=2;'), 'E88'
    yield NESTED.replace('y+=1;', 'x=0;y+=1;'), 'E88'
    yield NESTED.replace('i<8', 'i<5'), 'E88'
    yield 'proc f(n:u32)->u32 uses[]{let invariant=n;return invariant;}', 'OK'
    yield 'module jobs {pub ' + COUNT + '}', 'OK'
    yield (
        """proc f(n:u32,s:signal<u32>)->u32 uses[acquire(s)]{
        for i in 0..4 invariant[i<=4]{let w=acquire(s);}return n;}""",
        'E80',
    )


class InductiveTests(unittest.TestCase):
    def test_programs(self):
        for text, code in cases():
            with self.subTest(want=code, src=text[:48]):
                try:
                    compile_source(text)
                except AidError as ex:
                    self.assertEqual(code, ex.code, (str(ex), text))
                else:
                    self.assertEqual(code, 'OK', text)

    def test_obligations_are_separated_and_profiled(self):
        with Session() as session, group_claims(8):
            module, (p,) = compile_with_proofs(FILL)
            self.assertIn('br label %b', module.ir)
            profile = session.report(module, [p])
        self.assertEqual((p.conditions, p.invariant_checks, p.summary()['solver_queries']), (16, 10, 11))
        self.assertEqual(
            [x['phase'] for x in profile['passes'][0]['checks']],
            ['invariant_base'] * 5 + ['invariant_step'] * 5 + ['ensures_group'],
        )
        self.assertNotIn(
            'unrolled 65536', render(module.procs['fill_prefix'], module.graphs['fill_prefix'])
        )
        self.assertNotIn('forall', p.query)
        self.assertNotIn('Array', p.query)
        self.assertLess(len(p.query), 30000)
        raw, report = generate(module, FILL.encode(), 1, False)
        self.assertIn('phi i32', raw['raw.ll'].decode())
        self.assertEqual(report['loops']['decisions'][0]['kind'], 'induction')
        with group_claims(8):
            m, proofs = compile_with_proofs(CALL)
        self.assertEqual(describe(m)['procedures'][0]['call_limit'], 65536)
        self.assertEqual(proofs[-1].call_checks, 1)
        self.assertEqual(proofs[-1].invariant_checks, 4)

    def test_counterexamples_locate_the_failed_phase(self):
        for size in (1, 8):
            for src, phase, k, reason in [
                (EMPTY.replace('x==i', 'x!=i'), 'invariant_base', '0', 'false'),
                (STATIC.replace('x+=1;', 'if i!=65535 {x+=1;}'), 'invariant_step', '65535', 'false'),
                (BASE.replace('i<=n', 'i!=3'), 'invariant_step', '2', 'false'),
                (EMPTY.replace('x==i', '1/i==0'), 'invariant_base', '0', 'undefined'),
                (
                    PAIR.replace('probe<i=>d[probe]==probe', 'i<=8 && (i==8=>d[i]==0)'),
                    'invariant_step',
                    '7',
                    'undefined',
                ),
            ]:
                with self.assertRaises(AidError) as caught, group_claims(size):
                    compile_source(src)
                ex = caught.exception
                self.assertEqual(ex.code, 'E88')
                item = ex.counterexample
                self.assertEqual((item['phase'], item['iteration'], item['cause']), (phase, k, reason))
                self.assertNotIn('exit_line', item)

    def test_unknown_does_not_authorize_output(self):
        for i, phase in enumerate(('invariant_base', 'invariant_step', 'ensures_group')):
            context = unknown_profile.context(snapshot(UNKNOWN, index=i))
            self.assertEqual(context[0]['phase'], phase)
        with patch('solver_bridge.solve', side_effect=solver_bridge.Unknown(1, 'budget')) as solver:
            with self.assertRaises(AidError) as caught:
                compile_source(BASE)
        solver.assert_called_once()
        self.assertEqual(caught.exception.code, 'E74')
        self.assertEqual(caught.exception.proof['phase'], 'invariant_step')

    def test_mutation_never_edits_the_loop_contract(self):
        from mutation_sites import Body
        from semantic_verify import analyze

        body = Body(FILL, compile_source(FILL), 'fill_prefix')
        ((start, stop),) = body.contracts
        self.assertTrue(FILL[start:stop].startswith('invariant ['))
        self.assertIn('data[probe]', FILL[start:stop])
        edits = list(body.generate())
        self.assertGreater(len(edits), 2)
        for candidate in edits:
            self.assertIn(FILL[start:stop], body.apply(candidate))
        report = analyze(BASE, operators=('limit',))
        self.assertEqual(report['status'], 'UNKNOWN')
        self.assertGreater(len(report['mutations']), 0)

    def test_no_forged_test_bound_latch_or_capture(self):
        m = compile_source(CAPTURE)
        graph = m.graphs['f']
        proc = m.procs['f']
        (head,) = [b for b in graph.blocks if b.instructions and isinstance(b.instructions[0], Walk)]
        (latch,) = [b for b in graph.blocks if isinstance(b.end, Step)]
        entry, test = head.instructions

        def verify(original, replacement):
            broken = replace(
                graph, blocks=tuple(b if b is not original else replacement for b in graph.blocks)
            )
            with self.assertRaises(InvalidGraph):
                verify_graph(proc, broken, m.target)

        for change in (
            replace(test, op='<='),
            replace(test, args=test.args[::-1]),
            replace(test, args=(entry.result, Ref(1, 32))),
        ):
            verify(head, replace(head, instructions=(entry, change)))
        for change in (
            replace(entry, count=Ref(65537, 32)),
            replace(entry, captures=(('done', Ref(0, 32)),)),
            replace(entry, captures=(('bad', Ref('t9876', 32)),)),
            replace(entry, invariants=()),
        ):
            verify(head, replace(head, instructions=(change, test)))
        verify(head, replace(head, end=replace(head.end, yes=head.end.no, no=head.end.yes)))
        verify(
            latch, replace(latch, end=Repeat(latch.end.token, 'b100', latch.end.header, latch.end.updated))
        )
        verify(latch, replace(latch, end=replace(latch.end, updated=())))

    def test_interpreter_zero_bound_early_exit_and_frozen_length(self):
        for source in (EARLY, FROZEN, NESTED):
            m = compile_source(source)
            for n in (0, 1, 7, 8, 9, 65535, 65536, 65537, 2**32 - 1):
                if source == EARLY:
                    for cut in (0, 1, 7, 8, 100):
                        self.assertEqual(
                            run(m, 'stop', [n, cut])['result'], min(cut, n) if n <= 65536 else 0
                        )
                elif source == FROZEN:
                    self.assertEqual(run(m, 'f', [n])['result'], n if n <= 8 else 9)
                else:
                    for j in (0, 1, 7, 8, 9):
                        self.assertEqual(run(m, 'f', [n, j])['result'], n if max(n, j) <= 8 else 0)
        self.assertEqual(run(compile_source(STATIC), 'looped', [])['result'], 65536)
