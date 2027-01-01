"""Equivalent boolean captures must use the same value and the same CFG tests."""

from dataclasses import replace
from itertools import product
import unittest
from unittest.mock import patch

from check import compile_source
from flow import Branch, Compute, Ref, ScalarPhi
from flowcheck import InvalidGraph, verify_graph
from model import run
from syntax import AidError

HEAD = 'proc f(n:u32,b:bool,t:loan view<u32,4>)->u32 uses[read(t)]{'
LOOKUP = 'return when(@){true->t[n];false->9;};'
FORMS = (
    LOOKUP,
    'return when(val ok=@){false->9;true->t[n];};',
    'guard (@)==true else return 9;return t[n];',
    'if false!=(@) {return t[n];}return 9;',
    'let keep=@;guard keep else return 9;return t[n];',
)
TESTS = {
    'n<4': lambda n, b: n < 4,
    '!(n>=4)': lambda n, b: n < 4,
    'n in 0..4': lambda n, b: n < 4,
    'n&4294967292==0': lambda n, b: n < 4,
    'n<4 && b': lambda n, b: n < 4 and b,
    '(n>=4 || b)==false': lambda n, b: n < 4 and not b,
    'false!=(n<4 && !b)': lambda n, b: n < 4 and not b,
    'n<4 || false': lambda n, b: n < 4,
    'false || n<4': lambda n, b: n < 4,
    '!(n>=4 && true)': lambda n, b: n < 4,
    '!(true && n>=4)': lambda n, b: n < 4,
    'false || (b && n<4)': lambda n, b: n < 4 and b,
}
UNSAFE = (
    'n>=4',
    'n<4 || b',
    'b || n<4',
    '(n<4 && b)==false',
    'true || n<4',
    '!(false && n>=4)',
    'n<4 || true',
    'n<4 && false',
)
POLL = """proc f(s:signal<u32>,ready:signal<u32>,t:loan view<u32,4>)->u32
    uses[acquire(s),acquire(ready),read(t)]
    ensures[reads(s)==1, observed(s,0)>=4 => reads(ready)==0,
            observed(s,0)<4 => reads(ready)==1 && before(s,0,ready,0)]{
    let n=acquire(s);
    return when(val hit=(n<4 && acquire(ready)!=0)==true){
        true->t[n]; false->9;
    };
}"""
RETRY = """proc f(s:signal<u32>,b:bool)->u32 uses[acquire(s)] {
    let mut x:u32=0;
    do {x=acquire(s);} when ((x>6 || !b)==true) limit 4 exhausted return 7;
    return x+1;
}"""
CAST = """value class Lane(val index:u32) in 0..4;
proc f(n:u32,t:loan view<u32,4>)->u32 uses[read(t)]{
    return when (n is Lane) {true->t[n.index];false->9;};
}"""
DIVISION = """proc f(x:i32,d:i32)->i32 uses[]{
    return when(d==0 || d== -1){true->0;false->x/d;};
}"""
NESTED = """proc f(n:u32)->u32 uses[]{
    let low=(true && n<=8) || false;
    guard !low else return 7;
    return n-1;
}"""
CONTRADICTION = """proc f(n:u32,d:u32)->u32 uses[]{
    let impossible=n!=0 && n==0;
    guard d>0 || impossible else return 7;
    return 1/d;
}"""
RETIRE = """proc f(x:u32,a:view<u32,4>)->u32 uses[read(a)]{
    let n=x;
    let impossible=n==0 && n !in 0..4;
    guard n<8 else return 7;
    guard impossible || x<4 else return 7;
    return a[x];
}"""
EXCESS = """proc f(n:u32,d:u32,b:bool)->u32 uses[]{
    let step=(b && false) || (d!=0 && b);
    guard step && d==0 else return 7;
    return n+d;
}"""


def program(form, expr):
    return HEAD + form.replace('@', expr) + '}'


def cases():
    for form in FORMS:
        for expr in TESTS:
            yield program(form, expr), 'OK'
        for expr in UNSAFE:
            yield program(form, expr), 'E24'
    for source in (POLL, RETRY, CAST, DIVISION, NESTED, CONTRADICTION, RETIRE, EXCESS):
        yield source, 'OK'
    yield CONTRADICTION.replace('n==0', 'n==1'), 'E17'
    yield RETIRE.replace('n !in', 'n in'), 'E24'
    yield EXCESS.replace('d==0', 'd!=0'), 'E16'
    yield NESTED.replace('true &&', 'false &&'), 'E16'
    yield CAST.replace('n is Lane', 'n !is Lane'), 'E91'
    yield DIVISION.replace('d== -1', 'd==1'), 'E16'
    yield DIVISION.replace('d==0', 'd==1'), 'E17'
    yield 'const OFF:bool=false;' + program(LOOKUP, 'OFF || n<4'), 'OK'
    yield 'const ON:boolean=true;' + program(LOOKUP, 'ON || n<4'), 'E24'
    yield RETRY.replace('==true', '==false'), 'E16'
    yield POLL.replace('t[n]', 't[acquire(s)]'), 'E24'
    yield POLL.replace('true->t[n]', 'true->t[acquire(ready)]'), 'E24'
    yield HEAD + 'let mut x=n;let ok=x<4;x=4;return when(ok){true->t[x];false->9;};}', 'E24'
    yield HEAD + 'let ok=n<4;let unused=when(val valid=ok){true->1;false->0;};return t[n];}', 'E24'
    yield (
        HEAD
        + 'let unused=when(val ok=n<4){true->1;false->0;};let ok=b;guard ok else return 9;return t[n];}',
        'E24',
    )


class CapturedConditions(unittest.TestCase):
    def test_decisions(self):
        for text, code in cases():
            with self.subTest(source=text):
                if code == 'OK':
                    compile_source(text)
                else:
                    with self.assertRaises(AidError) as err:
                        compile_source(text)
                    self.assertEqual(err.exception.code, code)

    def test_table_selection(self):
        table = [17, 77, 12, 0]
        for form, (expr, predicate) in product(FORMS, TESTS.items()):
            m = compile_source(program(form, expr))
            for n, b in product((0, 1, 2, 3, 4, 5, 2**32 - 1), (False, True)):
                result = run(m, 'f', [n, b, table])
                self.assertEqual(result['result'], table[n] if predicate(n, b) else 9)
                self.assertEqual(len(result['events']), int(predicate(n, b)))

    def test_no_second_acquire(self):
        module = compile_source(POLL)
        self.assertEqual(module.ir.count('load atomic i32'), 2)
        table = [17, 77, 12, 0]
        for n, ready in product((0, 3, 4, 2**32 - 1), (0, 1)):
            data = [dict(reads=[n]), dict(reads=[ready] if n < 4 else []), table]
            out = run(module, 'f', data)
            reads = [key for op, key, *_ in out['events'] if op == 'acquire']
            self.assertEqual(reads, ['s', 'ready'] if n < 4 else ['s'])
            self.assertEqual(out['result'], table[n] if n < 4 and ready else 9)
        retry = compile_source(RETRY)
        for enabled, words, expected in [(True, [7, 4], 5), (True, [8] * 4, 7), (False, [0] * 4, 7)]:
            out = run(retry, 'f', [dict(reads=words), enabled])
            self.assertEqual(out['result'], expected)
            self.assertEqual(len(out['events']), len(words))

    def test_last_proof_use_can_follow_the_last_runtime_use(self):
        table = [7, 9, 0, 5]
        for src in (CONTRADICTION, RETIRE, EXCESS):
            module = compile_source(src)
            graph = module.graphs['f']
            with patch('flowcheck.last_scalar_uses', return_value=None):
                verify_graph(module.procs['f'], graph, module.target)
                self.assertEqual(module.ir, compile_source(src).ir)
            for n, d in product((0, 1, 3, 4, 8, 2**32 - 1), (0, 1, 2, 2**32 - 1)):
                if src == CONTRADICTION:
                    self.assertEqual(run(module, 'f', [n, d])['result'], 1 // d if d else 7)
                elif src == RETIRE:
                    self.assertEqual(run(module, 'f', [n, table])['result'], table[n] if n < 4 else 7)
                else:
                    for flag in (True, False):
                        self.assertEqual(run(module, 'f', [n, d, flag])['result'], 7)

    def test_requested_uses_cannot_create_a_predicate(self):
        module = compile_source(CONTRADICTION)
        graph = module.graphs['f']
        (branch,) = [b for b in graph.blocks if getattr(b.end, 'proof_uses', ())]
        first, second = branch.end.proof_uses
        self.assertEqual(first[1], second[1])
        for uses in (
            (),
            (first,),
            (second,),
            (first, first),
            ((first[0], Ref('p1', 32)), second),
            ((Ref('unknown', 1), first[1]), second),
            ((Ref(True, 1), first[1]), second),
            ((first[0], Ref('p0', 32.0)), second),
            (second, False),
        ):
            end = replace(branch.end, proof_uses=uses)
            bad = replace(
                graph, blocks=tuple(replace(b, end=end) if b is branch else b for b in graph.blocks)
            )
            with self.subTest(uses=uses), self.assertRaises(InvalidGraph):
                verify_graph(module.procs['f'], bad, module.target)

    def test_explicit_and_implicit_captures_emit_the_same_code(self):
        from aidllvm import emit_bundle

        # A local flag was the workaround before direct captures carried facts.
        pairs = (
            (
                POLL,
                POLL.replace(
                    'return when(val hit=(n<4 && acquire(ready)!=0)==true)',
                    'let hit=(n<4 && acquire(ready)!=0)==true;return when(hit)',
                ),
            ),
            (CAST, CAST.replace('return when (n is Lane)', 'let hit=n is Lane;return when(hit)')),
            (
                DIVISION,
                DIVISION.replace('return when(d==0 || d== -1)', 'let hit=d==0 || d== -1;return when(hit)'),
            ),
            (
                program(LOOKUP, 'n<4 && b'),
                HEAD + 'let hit=n<4 && b;return when(hit){true->t[n];false->9;};}',
            ),
            (RETRY, RETRY.replace('((x>6 || !b)==true)', 'x>6 || !b')),
        )
        for target in ('aarch64', 'riscv64', 'x86_64'):
            for direct, prior in pairs:
                self.assertNotEqual(direct, prior)
                raw, other = (compile_source(s, target).ir for s in (direct, prior))
                # The last pair also adds an explicit equality with true.
                if direct != RETRY:
                    self.assertEqual(raw, other)
                for level in range(4):
                    with self.subTest(target=target, level=level, source=direct):
                        left, right = (
                            emit_bundle(ir, target, level, no_builtins=True) for ir in (raw, other)
                        )
                        self.assertEqual(
                            left['ir'].count(b'load atomic'), right['ir'].count(b'load atomic')
                        )
                        if direct != RETRY or level:
                            self.assertEqual(left['obj'], right['obj'])
                            self.assertEqual(left['asm'], right['asm'])

    def test_graph_uses_actual_branch_and_capture(self):
        for expr, mutation in [
            ('false || n<4', 'literal'),
            ('(n<4 || false) && true', 'nested'),
            ('n<4 && b', 'skip'),
            ('n<4', 'predicate'),
        ]:
            m = compile_source(program(LOOKUP, expr))
            graph = m.graphs['f']
            count = 0

            def instruction(op):
                nonlocal count
                if mutation == 'skip' and isinstance(op, ScalarPhi) and op.result.width == 1:
                    (a, x), (c, y) = op.incoming
                    self.assertEqual(y, Ref(0, 1))
                    count += 1
                    return replace(op, incoming=((a, x), (c, Ref(1, 1))))
                if mutation == 'predicate' and isinstance(op, Compute) and op.op == '<':
                    count += 1
                    return replace(op, op='>=')
                return op

            blocks = []
            for block in graph.blocks:
                end = block.end
                if mutation == 'literal' and isinstance(end, Branch) and end.condition == Ref(0, 1):
                    end = replace(end, condition=Ref(1, 1))
                    count += 1
                if mutation == 'nested' and isinstance(end, Branch) and end.condition == Ref(0, 1):
                    end = replace(end, yes=end.no, no=end.yes)
                    count += 1
                blocks.append(
                    replace(block, end=end, instructions=tuple(map(instruction, block.instructions)))
                )
            self.assertEqual(count, 1)
            with self.assertRaises(InvalidGraph):
                verify_graph(m.procs['f'], replace(graph, blocks=tuple(blocks)), m.target)
