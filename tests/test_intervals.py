"""Executable range tests and the independent source, CFG and proof obligations."""

from dataclasses import replace
from pathlib import Path
import unittest

from abi import interface
from check import compile_source, compile_with_proofs
from flow import Compute, Ref, render
from flowcheck import InvalidGraph, verify_graph
from model import run
from postcheck import group_claims
from syntax import AidError

EXAMPLE = Path(__file__).resolve().parents[1] / 'examples/systems/interval.aid'
SPEC = EXAMPLE.read_text(encoding='ascii')
FETCH = """proc choose(n:u32,data:loan buffer<u32,4>)->u32 uses[read(data)]
    ensures[n in 1..5 => result==data[n-1], n !in 1..5 => result==0]{
    guard n in 1..5 else return 0;
    return data[n-1];
}"""
FIELD = """record S { x:u32; mark:u32; }
proc fetch(s:edit S,a:loan view<u32,4>)->u32 uses[read(s),write(s),read(a)]{
    guard s.x in 1..=4 else return 0;
    s.mark=7;
    return a[s.x-1];
}"""
EDIT = """record S{ x:u32; }
internal proc fill(s:edit S,n:u32)->u32 uses[read(s),write(s)]
    requires [n in 0..4] ensures [s.x in 0..4]{
    s.x=n;return 0;
}
proc f(s:edit S,n:u32,a:loan view<u32,4>)->u32 uses[read(s),read(a),write(s)]{
    guard n in 0..4 else return 0;
    let rc=fill(&mut s,n);
    return a[s.x];
}"""
READ = """proc f(s:signal<u32>)->u32 uses[acquire(s)]
    ensures[reads(s)==1,observed(s,0) in 10..=20 => result==5,
            observed(s,0) !in 10..=20 => result==0]{
    guard acquire(s) in 10..=20 else return 0;
    return 5;
}"""
RETRY = """proc sample(s:signal<u32>,a:loan view<u32,4>)->u32 uses[acquire(s),read(a)]
    ensures[reads(s) in 1..=4,
    reads(s)>1=>all j in 0..(reads(s)-1) limit 4 { observed(s,j) !in 1..5 },
    observed(s,reads(s)-1) !in 1..5=>reads(s)==4&&result==7]{
    let mut x:u32=0;
    do { x=acquire(s); } when x !in 1..5 limit 4 exhausted return 7;
    return a[x-1];
}"""
DIV = """fn denominator(x:i32)->i32 ensures [result !in -1..=0] {
    guard x !in -1..=0 else return 1;
    return x;
}
proc divide(n:i32,x:i32)->i32 uses[] {
    let v=denominator(x);
    return n/v;
}"""
RECEIPT = """record R { k:u64; }
proc take_one(r:receipt<R>)->u32 uses[read(r),consume(r) on 0]
    ensures[r.k in 2..6=>consumed(r),r.k !in 2..6=>retained(r)] {
    guard r.k in 2..6 else retain r->1;
    consume r->0;
}"""
WINDOW = """proc sel(x:u32)->u32 uses[]{ if x in 2..6 {return 1;} return 0;}"""
BOOLEAN = """proc pick(n:u32,a:loan view<u32,4>)->u32 uses[read(a)]{
    return when {n in 0..4 -> a[n];else -> 0;};
}"""
MEMBER = """proc f(a:loan view<u32,2>,b:loan view<u32,3>)->u32 uses[read(a),read(b)]{
    if a[0] !in 1..4 {return 0;}
    return b[a[0]-1];
}"""
SIGNED = """const LOW:int=-4;const END:i32=4;
proc shifted(i:int)->int uses[] ensures[i in LOW..END => result in 0..8]{
    guard (i in LOW..END) else return 0;
    return i+4;
}"""
INDEXED = """proc g(n:u32)->u32 uses[] ensures [result in 0..=4] {
    guard n in 0..=4 else return 0;
    let mut x:u32=0;
    for i in 0..n limit 4 invariant [i<=n,x==i,x in 0..=4] {
        x+=1;
    }
    return x;
}"""
LAZY = """proc f(s:signal<u32>,n:u32)->u32 uses[acquire(s)]
ensures [reads(s)==0 || observed(s,0) in 0..=4294967295]{
    if n==0 {return 0;}
    return acquire(s);
}"""
JOIN = """proc j(n:u32,side:u32,a:loan view<u32,5>)->u32 uses[read(a)] {
    if side==0 {guard n in 0..3 else return 0;}
    else {guard n in 2..5 else return 0;}
    return a[n];
}"""
OLDSTYLE = """proc same(x:u32)->u32 uses[] {
    return when (x) {0 -> 9
        in 1..4 -> 4
        else -> 5};
}"""
UINT = 'proc f(x:u32)->u32 uses[] {guard x in 0..4 else return 0; return x+1;}'


def variants():
    for text in (
        SPEC,
        FETCH,
        FIELD,
        EDIT,
        READ,
        RETRY,
        DIV,
        RECEIPT,
        WINDOW,
        BOOLEAN,
        MEMBER,
        SIGNED,
        INDEXED,
        LAZY,
        JOIN,
        OLDSTYLE,
        UINT,
    ):
        yield text, 'OK'
    yield FETCH.replace('guard n in 1..5', 'guard n in 1..6'), 'E24'
    yield FETCH.replace('guard n in 1..5', 'guard n in 0..5'), 'E16'
    yield FETCH.replace('guard n in 1..5', 'guard n in 2..5'), 'E72'
    yield FETCH.replace('guard n in 1..5', 'guard n !in 0..=0'), 'E24'
    yield FETCH.replace('guard n in 1..5', 'guard n !in 5..=4294967295'), 'E16'
    yield (
        FETCH.replace('guard n in 1..5 else return 0;', 'guard n !in 1..5 else return data[n-1];').replace(
            'return data[n-1];\n}', 'return 0;\n}'
        ),
        'OK',
    )
    yield FIELD.replace('s.mark=7', 's.x=7'), 'E16'
    yield FIELD.replace('s.mark=7;', 'edit s as b {b.x=7;}'), 'E16'
    yield (
        FIELD.replace('s.mark=7;', 'let rc=write_x(&mut s);').replace(
            'proc fetch', 'internal proc write_x(m:edit S)->u32 uses[write(m)]{ m.x=8;return 0;} proc fetch'
        ),
        'E16',
    )
    yield EDIT.replace('guard n in 0..4', 'guard n in 0..5'), 'E76'
    yield EDIT.replace('s.x=n;', 's.x=4;'), 'E72'
    yield EDIT.replace('ensures [s.x in 0..4]', 'ensures [s.x in 0..5]'), 'E24'
    yield JOIN.replace('n in 2..5', 'n in 2..6'), 'E24'
    yield JOIN.replace('guard n in 2..5', 'guard n !in 0..3'), 'E24'
    yield READ.replace('guard acquire(s) in', 'guard acquire(s) !in'), 'E72'
    yield READ.replace('reads(s)==1', 'reads(s)==2'), 'E72'
    yield RECEIPT.replace('guard r.k in 2..6', 'guard r.k in 2..=6'), 'E72'
    yield RETRY.replace('return a[x-1];', 'return a[acquire(s)];'), 'E24'
    yield RETRY.replace('return a[x-1];', 'x=acquire(s);return a[x-1];'), 'E16'
    yield RETRY.replace('when x !in', 'when x in'), 'E16'
    yield RETRY.replace('when x !in 1..5', 'when x !in 1..=5'), 'E24'
    yield LAZY.replace('reads(s)==0 || ', ''), 'E72'
    yield LAZY.replace('0..=4294967295', '0..=4294967296'), 'E71'
    yield INDEXED.replace('x+=1', 'x+=2'), 'E88'
    yield DIV.replace('result !in -1..=0', 'result!=0, result!= -1'), 'OK'
    yield DIV.replace('result !in -1..=0', 'result!=0'), 'E16'
    yield DIV.replace('result !in -1..=0', 'result!= -1'), 'E17'
    yield DIV.replace('result !in -1..=0', 'x>4=>result !in -1..=0'), 'E17'
    yield DIV.replace('guard x !in -1..=0', 'guard x !in 0..=0'), 'E72'
    yield DIV.replace('let v=denominator(x);', 'let mut v=denominator(x);v=x;'), 'E17'
    yield DIV.replace('let v=denominator(x);', 'let mut v=denominator(x);if n==0{v=x;}'), 'E17'
    yield DIV.replace('i32', 'i64'), 'OK'
    yield WINDOW.replace('x in 2..6', '(x !in 1..4)'), 'OK'
    yield WINDOW.replace('x in 2..6', '(x ! in 1..=3)'), 'OK'
    yield WINDOW.replace('x:u32', 'x:float').replace('uses[]', 'uses[fp]'), 'E12'
    yield WINDOW.replace('x in', '(x==1) in'), 'E12'
    yield 'enum Kind:u32 { A=0; B=1; }' + WINDOW.replace('x:u32', 'x:Kind'), 'E55'
    yield 'address P:u32;' + WINDOW.replace('x:u32', 'x:P'), 'E55'
    yield WINDOW.replace('2..6', 'x..6'), 'E02'
    for bits in (32, 64):
        for signed in (False, True):
            ty = ('i' if signed else 'u') + str(bits)
            low = -(1 << (bits - 1)) if signed else 0
            high = (1 << (bits - int(signed))) - 1
            base = WINDOW.replace('x:u32', 'x:' + ty)
            for span in (
                f'{low}..={high}',
                f'{low}..={low}',
                f'{high}..={high}',
                f'{low}..{high}',
                f'{high - 1}..={high}',
            ):
                yield base.replace('2..6', span), 'OK'
                yield base.replace('2..6', span).replace('x in', 'x !in'), 'OK'
            for span in ('1..1', '1..=0', '0..0', '-1..-1'):
                yield base.replace('2..6', span), 'E92'
            yield base.replace('2..6', f'{low - 1}..=0'), 'E10'
            if high < 2**64 - 1:
                yield base.replace('2..6', f'0..{high + 1}'), 'OK'
                yield base.replace('2..6', f'0..={high + 1}'), 'E10'
            else:
                yield base.replace('2..6', f'0..={high + 1}'), 'E10'


MONO = """proc f(n:u32)->u32 uses[]{
    guard n in 1..5 else return 0;
    return n-1;
}"""
RETRY_EXIT = """proc f(n:u32,a:loan view<u32,4>)->u32 uses[read(a)]{
    do limit 2 {} when n in 0..4 exhausted return a[n];
    return n-4;
}"""
SHIFT = """proc f(i:i32)->i32 uses[] {
    guard i in -4..4 else return 0;
    return i*2;
}"""
WRAP = """value class Lane(u32) in 0..4;
proc get(n:u32)->u32 uses[]{
    guard n in 0..4 else return 0;
    let k=Lane(n);
    return k.value;
}"""
STATIC = """proc count(x:u32)->u32 uses[] {
    let mut n:u32=0;
    for i in 0..3 {
        if x in i..=4 { n +%= 1; }
    }
    return n;
}"""
MOD = """module bounds {
    pub const FIRST:u32=1;
    pub const AFTER:u32=5;
}
use bounds::FIRST as START;
proc get(x:u32)->u32 uses[]{
    guard x in START..bounds::AFTER else return 11;
    return x-1;
}"""
ORDER = """proc check(a:signal<u32>,b:signal<u32>)->u32 uses[acquire(a),acquire(b)]
   ensures[reads(a)==1,reads(b)==1,before(a,0,b,0),
           result==0=>observed(a,0)+%observed(b,0) in 4..8] {
    guard acquire(a)+%acquire(b) in 4..8 else return 1;
    return 0;
}"""
MANY = """proc many(a:loan buffer<u32,8>,n:u32)->u32 uses[read(a)]
ensures [all j in 0..8 limit 8 { j in 1..5 => a[j] in 0..=4294967295 }]{
    if n in 1..5 {return a[n];}
    return 0;
}"""
CHECKED = """fn good(n:u32)->u32 ensures[result in 0..4] = n & 3;
proc p(a:loan view<u32,4>,x:u32)->u32 uses[read(a)] {
    let i=good(x);
    return a[i];
}"""


def controls():
    yield from variants()
    for example in (MONO, RETRY_EXIT, SHIFT, WRAP, STATIC, MOD, ORDER, MANY, CHECKED):
        yield example, 'OK'
    yield MONO.replace('1..5', '1..=5'), 'OK'
    yield RETRY_EXIT.replace('0..4', '0..5'), 'E24'
    yield RETRY_EXIT.replace('return n-4;', 'return n-5;'), 'E16'
    yield SHIFT.replace('i*2', 'i*2147483647'), 'E16'
    yield WRAP.replace('0..4 else', '0..5 else'), 'E91'
    yield CHECKED.replace('0..4', '0..5'), 'E24'
    yield CHECKED.replace('n & 3', 'n & 7'), 'E72'
    yield 'fn test(x:u32)->u32 requires[x in 1..5,x !in 0..6] = 4;', 'E75'
    yield 'proc f(x:u32)->u32 uses[] ensures [result in 5..5]{return x;}', 'E92'
    yield 'proc f(x:f32)->u32 uses[fp] ensures [x in 0..4]{return 0;}', 'E71'
    yield 'proc f(x:u32)->u32 uses[] ensures[x in 0..4 => result in 0..4]{return x;}', 'OK'
    yield 'proc f(x:u32)->u32 uses[] ensures [x !in 0..4 || result in 0..4] {return x;}', 'OK'
    yield (
        'proc f(n:u32)->u32 uses[]{ if n in 0..2 {return 1;} else if n in 2..5 {return 2;}return 0;}',
        'OK',
    )
    yield 'proc f(x:u32)->u32 uses[]{ if x in 0..2 {return 1;} return x-2;}', 'OK'
    yield 'proc f(x:u32)->u32 uses[]{ guard x !in 1..=4294967295 else return 0; return x+1;}', 'OK'
    yield 'proc f(x:u32)->u32 uses[]{ guard x !in 7..9 else return 0; return x+1;}', 'E16'
    yield 'proc f(x:u32)->u32 uses[]{ let mut k=x;guard k in 0..4 else return 0;k=x;return k+1;}', 'E16'
    yield 'proc f(x:u32)->u32 uses[]{guard x in 0..4 else return 0;let k=x;return k+1;}', 'OK'
    yield 'proc f(x:u32)->u32 uses[]{guard x in 1..5 else return 0;return x-2;}', 'E16'
    yield 'proc f(x:u32)->u32 uses[]{guard x in 1..=4294967295 else return 0;return 12/x;}', 'OK'
    yield 'proc f(x:i32)->i32 uses[]{guard x !in -3..2 else return 0;return -2147483648/x;}', 'OK'
    yield 'proc f(x:i32)->i32 uses[]{guard x !in -4..0 else return 0;return 1/x;}', 'E17'
    for k in (1, 4, 16, 64, 256):
        yield RETRY_EXIT.replace('limit 2', f'limit {k}'), 'OK'


class Intervals(unittest.TestCase):
    def test_decisions(self):
        for i, (src, want) in enumerate(controls()):
            with self.subTest(case=i):
                try:
                    compile_source(src)
                except AidError as ex:
                    self.assertEqual(ex.code, want, str(ex))
                else:
                    self.assertEqual(want, 'OK')

    def test_harbor_index_and_signed_endpoints(self):
        m = compile_source(SPEC)
        self.assertIn('s.head in 1..=4', interface(m, 'c'))
        for head in [0, 1, 2, 3, 4, 5, 6, 2**32 - 1]:
            actual = run(m, 'lookup', [dict(head=head, flags=7), [11, 22, 33, 44]])
            self.assertEqual(actual['result'], 11 * head if 1 <= head <= 4 else 0)
        for k in [-(1 << 31), -5, -4, -1, 0, 3, 4, (1 << 31) - 1]:
            self.assertEqual(run(m, 'translate', [k])['result'], k + 4 if -4 <= k < 4 else -1)
        self.assertIn('in 1..=4', render(m.procs['lookup'], m.graphs['lookup']))
        self.assertEqual(run(compile_source(STATIC), 'count', [1])['result'], 2)

    def test_signal_and_volatile_receipt_are_read_once(self):
        m = compile_source(READ)
        self.assertEqual(m.ir.count('load atomic i32'), 1)
        for x in [9, 10, 19, 20, 21, 2**32 - 1]:
            y = run(m, 'f', [dict(reads=[x, 0])])
            self.assertEqual(y['result'], 5 if 10 <= x <= 20 else 0)
            self.assertEqual(y['events'], [['acquire', 's']])
        m = compile_source(ORDER)
        r = run(m, 'check', [2, 3])
        self.assertEqual(r['result'], 0)
        self.assertEqual(r['events'], [['acquire', 'a'], ['acquire', 'b']])
        m = compile_source(RECEIPT)
        self.assertEqual(m.ir.count('load volatile i64'), 1)
        for ticket in (0, 1, 2, 5, 6, 2**64 - 1):
            r = run(m, 'take_one', [dict(row={'k': ticket}, head=5, next=6)])
            self.assertEqual(r['result'], int(not 2 <= ticket < 6))

    def test_retry_history_and_definedness(self):
        m, ps = compile_with_proofs(RETRY)
        self.assertEqual(m.ir.count('load atomic i32'), 4)
        self.assertEqual(ps[0].conditions, 3)
        for seq, expected in [([1], 11), ([5, 2], 22), ([0, 5, 8, 4], 44), ([0, 5, 6, 7], 7)]:
            x = run(m, 'sample', [dict(reads=seq), [11, 22, 33, 44]])
            self.assertEqual(x['result'], expected)
            self.assertEqual(sum(event[0] == 'acquire' for event in x['events']), len(seq))
        for group in (1, 8):
            with group_claims(group), self.assertRaises(AidError) as err:
                compile_source(LAZY.replace('reads(s)==0 || ', ''))
            self.assertEqual(err.exception.counterexample['cause'], 'undefined')

    def test_nonzero_and_overflow_exclusions_are_attached_to_the_return_version(self):
        for src in [DIV, DIV.replace('result !in -1..=0', 'result!=0 && result!= -1')]:
            m = compile_source(src)
            for x in (-2, -1, 0, 1, 2):
                k = 1 if x in (-1, 0) else x
                result = run(m, 'divide', [-(1 << 31), x])
                self.assertEqual(result['result'], -(1 << 31) // k)
        cfg = compile_source(DIV)
        f = verify_graph(cfg.procs['denominator'], cfg.graphs['denominator'], cfg.target)
        self.assertEqual(f.result_excluded, 3)
        # The independent verifier cannot assume an undocumented exclusion.
        body = compile_source(DIV.replace('result !in -1..=0', 'result!=0').split('proc divide')[0])
        prior = verify_graph(body.procs['denominator'], body.graphs['denominator'], body.target)
        with self.assertRaises(InvalidGraph):
            verify_graph(cfg.procs['divide'], cfg.graphs['divide'], cfg.target, {'denominator': prior})
        # Python 3.13 reports non-init fields as TypeError. Older supported
        # dataclasses implementations use ValueError for the same refusal.
        with self.assertRaisesRegex((TypeError, ValueError), 'result_excluded.*init=False'):
            replace(prior, result_excluded=3)
        with self.assertRaisesRegex((TypeError, ValueError), 'bounds.*init=False'):
            replace(prior, bounds=(1, 1))
        with self.assertRaises(InvalidGraph):
            replace(f, proof=None)
        no_contract = replace(f, procedure=replace(f.procedure, ensures=()))
        self.assertEqual(no_contract.result_excluded, 0)
        self.assertEqual(no_contract.bounds, (-(1 << 31), (1 << 31) - 1))

    def test_cfg_verifies_actual_word_and_both_limits(self):
        m = compile_source(MONO)
        original = m.graphs['f']

        def tamper(change):
            return replace(
                original,
                blocks=tuple(
                    replace(
                        b,
                        instructions=tuple(
                            change(i) if isinstance(i, Compute) and i.op == 'in' else i
                            for i in b.instructions
                        ),
                    )
                    for b in original.blocks
                ),
            )

        edits = [
            lambda i: replace(i, args=(i.args[0], Ref(0, 32), i.args[2])),
            lambda i: replace(i, args=(Ref(2, 32), *i.args[1:])),
            lambda i: replace(i, args=(i.args[0], i.args[0], i.args[2])),
            lambda i: replace(i, args=(i.args[0], Ref(-1, 32), i.args[2])),
            lambda i: replace(i, args=(i.args[0], Ref(5, 32), i.args[2])),
            lambda i: replace(i, args=(i.args[0], i.args[1], Ref(2, 64))),
            lambda i: replace(i, args=i.args[:2]),
            lambda i: replace(i, op='!in'),
        ]
        for change in edits:
            with self.subTest(change=change), self.assertRaises(InvalidGraph):
                verify_graph(m.procs['f'], tamper(change), m.target)

    def test_mutations_change_only_executable_tests(self):
        from mutation_sites import Body
        from semantic_verify import analyze, replay

        for txt in (WINDOW, WINDOW.replace('x in', 'x!in'), WINDOW.replace('x in', 'x ! in'), SIGNED, MOD):
            body = Body(txt, compile_source(txt), next(iter(compile_source(txt).exports)))
            edits = list(body.generate(['invert', 'boundary']))
            self.assertEqual(len(edits), 6)
            for edit in edits:
                changed = body.apply(edit)
                self.assertEqual(txt[: body.opening], changed[: body.opening])
                self.assertNotEqual(changed, txt)
        report = analyze(WINDOW, operators=['invert', 'boundary'])
        self.assertEqual(report['counts']['different'], 6)
        for row in report['mutations']:
            self.assertTrue(replay(report, row['id'])['verified'])
        for txt in (STATIC, OLDSTYLE, INDEXED):
            body = Body(txt, compile_source(txt), next(iter(compile_source(txt).exports)))
            self.assertFalse(
                any(
                    'for i !in' in body.apply(m) or 'all j !in' in body.apply(m)
                    for m in body.generate(['invert', 'boundary'])
                )
            )
