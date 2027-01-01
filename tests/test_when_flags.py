"""Implications of a boolean result returned by an exhaustive when."""

from dataclasses import replace
from itertools import product
import re
import unittest

from check import compile_source
from flow import Branch, Compute, Ref, ScalarPhi
from flowcheck import InvalidGraph, verify_graph
from model import run
from syntax import AidError

HEAD = 'proc f(n:u32,b:bool,t:loan view<u32,4>)->u32 uses[read(t)]{'
FORMS = (
    'guard @ else return 9;return t[n];',
    'let keep=@;guard keep else return 9;return t[n];',
    'let keep=@;if !keep{return 9;}return t[n];',
    'return when(val ok=@){true->t[n];false->9;};',
    'guard b && (@) else return 9;return t[n];',
)
VALID = {
    'when(b){true->n<4;false->false;}': lambda n, b: b and n < 4,
    'when (n<4){true->true;false->false;}': lambda n, b: n < 4,
    'when(n) {in 0..4 -> true;else -> false;}': lambda n, b: n < 4,
    'when(n){3,0,in 1..3->true;else->false;}': lambda n, b: n < 4,
    'when(n){0,1,3->true;else->false;}': lambda n, b: n in (0, 1, 3),
    'when(n){3->true;else->false;}': lambda n, b: n == 3,
    'when(val ok=n<4){true->ok;false->false;}': lambda n, b: n < 4,
    'when(val ok=n<4){false->false;true->when(b){true->ok;false->false;};}': lambda n, b: n < 4 and b,
    'when{n>=4->false;else->true;}': lambda n, b: n < 4,
    'when{n>3->false;n==0->false;else->true;}': lambda n, b: 0 < n < 4,
    'when{n&4294967292==0->b;else->false;}': lambda n, b: n < 4 and b,
    '!when(b){true->n>=4;false->true;}': lambda n, b: n < 4 and b,
    'when(n<4){true->when{b->true;else->false;};else->false;}': lambda n, b: n < 4 and b,
}
INVALID = (
    'when(b){true->true;false->n<4;}',
    'when(n){in 0..5->true;else->false;}',
    'when(n){3,0,in 1..3,4->true;else->false;}',
    'when(n){4->true;else->false;}',
    'when(val accepted=n<4){true->accepted;false->true;}',
    'when{n>=4->b;else->true;}',
    'when(b){true->n<4;false->n==8;}',
)
SIGN = """proc f(n:i32,d:i32)->i32 uses[]{
    let valid=when(d){0,-1->false;else->true;};
    guard valid else return 0;
    return n/d;
}"""
LANE = """value class Lane(val index:u32) in 0..4;
proc f(n:u32,b:bool,t:loan view<u32,4>)->u32 uses[read(t)]{
    let valid=when(n){is Lane -> b;else -> false;};
    guard valid else return 0;
    return t[n.index];
}"""
SNAPSHOT = """proc f(s:signal<u32>,ready:signal<u32>,t:loan view<u32,4>)->u32
    uses[acquire(s),acquire(ready),read(t)]
    ensures[reads(s)==1,reads(ready)<=1,
            observed(s,0)<4=>reads(ready)==1 && before(s,0,ready,0),
            observed(s,0)>=4=>reads(ready)==0 && result==9]{
    let n=acquire(s);
    let valid=when (val ok=n<4) {
        true -> acquire(ready)!=0 && ok
        false -> false
    };
    guard valid else return 9;
    return t[n];
}"""
SHARED = """proc f(x:u32,y:u32,b:bool)->u32 uses[]{
    let safe=when(val valid=x!=0){true->valid;false->false;}
          && when(val valid=y<4){true->valid;false->false;};
    guard safe else return 7;
    return (y+1)/x;
}"""
SAME = """proc f(n:u32,s:signal<u32>,b:bool,t:loan view<u32,4>)->u32
    uses[acquire(s),read(t)] ensures[reads(s)==1,n>=4=>result==9]{
    let safe=n<4;
    let valid=when(acquire(s)){0->safe;else->safe;};
    guard valid else return 9;
    return t[n];
}"""
STALE = """proc f(x:u32,y:u32,b:bool,t:loan view<u32,4>)->u32 uses[read(t)]{
    let mut n=x;
    let valid=when (n){0,1,2,3->true;else->false;};
    if b{n=y;}
    guard valid else return 9;
    return t[n];
}"""


def program(form, expr):
    return HEAD + form.replace('@', expr) + '}'


def nested(depth):
    expr = 'n<4'
    for i in range(depth):
        expr = f'when(val ok{i}={expr}){{true->ok{i} && !!ok{i};else->false;}}'
    return program(FORMS[1], expr)


def cases():
    for form in FORMS:
        for expr in VALID:
            yield program(form, expr), 'OK'
        for expr in INVALID:
            yield program(form, expr), 'E24'
    for text in (SIGN, LANE, SNAPSHOT, SHARED, SAME, nested(8)):
        yield text, 'OK'
    yield nested(9), 'E92'
    yield SAME.replace('else->safe', 'else->b'), 'E24'
    yield SAME.replace('reads(s)==1', 'reads(s)==0'), 'E72'
    yield SIGN.replace('0,-1', '0,1'), 'E16'
    yield SIGN.replace('0,-1', '1,-1'), 'E17'
    yield LANE.replace('is Lane', '!is Lane'), 'E91'
    yield SNAPSHOT.replace('return t[n]', 'return t[acquire(s)]'), 'E24'
    yield SNAPSHOT.replace('return t[n]', 'return t[acquire(ready)]'), 'E24'
    yield SNAPSHOT.replace('true -> acquire(ready)!=0 && ok', 'true -> ok'), 'E72'
    yield SHARED.replace('x!=0', 'x<4'), 'E17'
    yield SHARED.replace('y<4', 'x<4'), 'E16'
    yield STALE, 'E24'
    yield STALE.replace('if b{n=y;}', 'if b{let n2=y;}'), 'OK'
    yield program(FORMS[0], 'when (b){true->false;false->n<4;}'), 'OK'
    yield program(FORMS[0], 'when (false){true->n<4;false->false;}'), 'E24'
    yield program(FORMS[0], 'when (n<4){true->b;false->b;}'), 'E24'


class WhenFlags(unittest.TestCase):
    def test_decisions(self):
        for text, expected in cases():
            with self.subTest(source=text):
                if expected == 'OK':
                    compile_source(text)
                else:
                    with self.assertRaises(AidError) as err:
                        compile_source(text)
                    self.assertEqual(err.exception.code, expected)

    def test_lookup_and_skip(self):
        table = [0, 71, 13, 22]
        for form, (expr, op) in product(FORMS, VALID.items()):
            m = compile_source(program(form, expr))
            for n, b in product((0, 1, 2, 3, 4, 8, 2**32 - 1), (True, False)):
                take = op(n, b) and (b if 'guard b &&' in form else True)
                r = run(m, 'f', [n, b, table])
                self.assertEqual(r['result'], table[n] if take else 9)
                self.assertEqual(len(r['events']), int(take))

    def test_saved_index_and_order(self):
        m = compile_source(SNAPSHOT)
        self.assertEqual(m.ir.count('load atomic i32'), 2)
        table = [0, 71, 13, 22]
        for n, b in product((0, 1, 2, 3, 4, 8, 2**32 - 1), (0, 1)):
            data = [dict(reads=[n]), dict(reads=[b] if n < 4 else []), table]
            r = run(m, 'f', data)
            self.assertEqual(r['result'], table[n] if n < 4 and b else 9)
            self.assertEqual(
                [k for op, k, *_ in r['events'] if op == 'acquire'], ['s', 'ready'] if n < 4 else ['s']
            )

    def test_equal_arms_keep_the_selector_and_do_not_use_its_polarity(self):
        module = compile_source(SAME)
        self.assertEqual(module.ir.count('load atomic i32'), 1)
        table = [7, 11, 13, 22]
        for n, s, b in product((0, 3, 4, 2**32 - 1), (0, 1), (False, True)):
            out = run(module, 'f', [n, dict(reads=[s]), b, table])
            self.assertEqual(out['result'], table[n] if n < 4 else 9)
            self.assertEqual(out['events'].count(['acquire', 's']), 1)

    def test_contract_erasure_and_acquire_counts(self):
        from aidllvm import emit_bundle

        for src, expected in ((SAME, 1), (SNAPSHOT, 2)):
            bare, count = re.subn(r'\s+ensures\s*\[[^]]+\]', '', src)
            self.assertEqual(count, 1)
            for target in ('aarch64', 'riscv64', 'x86_64'):
                ir, other = (compile_source(text, target).ir for text in (src, bare))
                self.assertEqual(ir, other)
                for level in range(4):
                    with self.subTest(target=target, level=level, source=src):
                        full = emit_bundle(ir, target, level, no_builtins=True)
                        self.assertEqual(full, emit_bundle(other, target, level, no_builtins=True))
                        self.assertEqual(full['ir'].count(b'load atomic i32'), expected)
                        if target == 'aarch64':
                            self.assertEqual(full['asm'].count(b'ldar\t'), expected)

    def test_lexical_captures_expand_once_per_polarity(self):
        module = compile_source(nested(8))
        proof = [b.end.proof_uses for b in module.graphs['f'].blocks if getattr(b.end, 'proof_uses', ())]
        self.assertTrue(proof)
        self.assertTrue(all(len(row) == 1 for row in proof))
        self.assertEqual(module.ir.count('icmp ult'), 1)
        self.assertEqual(run(module, 'f', [3, False, [1, 2, 3, 4]])['result'], 4)

    def test_sibling_binders_and_signed_exclusions(self):
        m = compile_source(SHARED)
        for x, y in product((0, 1, 5, 2**32 - 1), repeat=2):
            out = run(m, 'f', [x, y, False])
            self.assertEqual(out['result'], (y + 1) // x if x and y < 4 else 7)
        m = compile_source(SIGN)
        for d in (-4, -1, 0, 1, 4):
            self.assertEqual(run(m, 'f', [-(2**31), d])['result'], 0 if d in (-1, 0) else (-(2**31)) // d)

    def test_proof_depends_on_real_arm_and_bound(self):
        text = program(FORMS[1], 'when(n){0,1,in 2..4->true;else->false;}')
        m = compile_source(text)
        g = m.graphs['f']
        for field in ('arm', 'bound', 'cond'):
            altered = 0

            def change(op):
                nonlocal altered
                if field == 'arm' and isinstance(op, ScalarPhi) and op.result.width == 1:
                    (a, x), (b, y) = op.incoming
                    altered += 1
                    return replace(op, incoming=((a, x), (b, Ref(1, 1))))
                if field == 'bound' and isinstance(op, Compute) and op.op == 'in':
                    altered += 1
                    return replace(op, args=(*op.args[:-1], Ref(4, 32)))
                return op

            blocks = []
            for block in g.blocks:
                end = block.end
                if field == 'cond' and isinstance(end, Branch) and not end.proof_uses:
                    altered += 1
                    end = replace(end, yes=end.no, no=end.yes)
                blocks.append(
                    replace(block, instructions=tuple(change(i) for i in block.instructions), end=end)
                )
            self.assertEqual(altered, 1)
            with self.assertRaises(InvalidGraph):
                verify_graph(m.procs['f'], replace(g, blocks=tuple(blocks)), m.target)
