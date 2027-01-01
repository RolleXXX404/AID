"""One scalar read can stand for a repeated flag, never for two observations."""

from itertools import product
import unittest

from check import compile_source
from loopir import POLICIES
from model import run
from syntax import AidError
from verification.arithmetic.logic import IDENTITIES, POLL

VALUE = 'proc f(b:bool)->bool uses[] ensures[result==b]{return @;}'
CONDITION = 'proc f(b:boolean)->u32 uses[]{if @ {return 1;}return 0;}'
BOUND = """proc f(n:u32,t:loan view<u32,4>)->u32 uses[read(t)]{
    let b=n<4;
    let valid=@;
    guard valid else return 9;
    return t[n];
}"""
CALLEE = """fn check(b:bool)->bool ensures[result==b]=@;
proc f(a:bool)->bool uses[] ensures[result==a]{return check(a);}"""
REPEATED = """proc f(s:signal<u32>)->bool uses[acquire(s)]
    ensures[reads(s)>0,reads(s)<=2]{
    return acquire(s)!=0 @ acquire(s)!=0;
}"""


def cases():
    for expr in IDENTITIES:
        for source in (VALUE, CONDITION, BOUND, CALLEE, POLL):
            yield source.replace('@', expr), 'OK'
        yield VALUE.replace('b:bool', 'b:u32').replace('@', expr).replace(' ensures[result==b]', ''), 'E12'
        yield VALUE.replace('@', expr).replace('result==b', 'result!=b'), 'E72'
        yield BOUND.replace('let b=n<4;', 'let mut b=n<4;b=true;').replace('@', expr), 'E24'
    for name, value, op in [('ON', 'true', '&&'), ('OFF', 'false', '||')]:
        for expr in (f'b {op} {name}', f'{name} {op} b'):
            yield f'const {name}:bool={value};' + VALUE.replace('@', expr), 'OK'
    for op in ('&&', '||'):
        yield REPEATED.replace('@', op), 'OK'
    for expr in ('b && false', 'false && b', 'true || b', 'b || true', '!b'):
        yield VALUE.replace('@', expr), 'E72'


class FlagIdentities(unittest.TestCase):
    def test_decisions(self):
        for text, expected in cases():
            with self.subTest(source=text):
                if expected == 'OK':
                    compile_source(text)
                else:
                    with self.assertRaises(AidError) as err:
                        compile_source(text)
                    self.assertEqual(err.exception.code, expected)

    def test_identical_ir_for_plain_condition_and_result(self):
        for src in (VALUE, CONDITION, BOUND, CALLEE):
            bare = compile_source(src.replace('@', 'b'))
            for expr in IDENTITIES:
                module = compile_source(src.replace('@', expr))
                self.assertEqual(module.ir, bare.ir)
                args = (
                    ([n, [1, 3, 7, 9]] for n in (0, 1, 3, 4, 2**32 - 1))
                    if src == BOUND
                    else ([True], [False])
                )
                for row in args:
                    self.assertEqual(run(module, 'f', row), run(bare, 'f', row))

    def test_repeat_limit_and_order_survive(self):
        bare = compile_source(POLL.replace('@', 'b'))
        for expr in IDENTITIES:
            module = compile_source(POLL.replace('@', expr))
            for policy in POLICIES:
                with self.subTest(form=expr, policy=policy):
                    plain = bare.llvm_ir(loops=policy)
                    raw = module.llvm_ir(loops=policy)
                    self.assertEqual(plain, raw)
            for words in ([0], [9, 0], [7, 7, 7, 5], [7] * 4):
                args = [dict(reads=words)]
                result = run(module, 'f', args)
                self.assertEqual(result, run(bare, 'f', args))
                self.assertEqual(len(result['events']), len(words))

    def test_independent_acquire_is_never_an_identity(self):
        for op in ('&&', '||'):
            module = compile_source(REPEATED.replace('@', op))
            self.assertEqual(module.ir.count('load atomic i32'), 2)
            for x, y in product((0, 1), repeat=2):
                out = run(module, 'f', [dict(reads=[x, y])])
                self.assertIs(out['result'], bool((x and y) if op == '&&' else (x or y)))
                self.assertEqual(len(out['events']), 1 + int(bool(x) == (op == '&&')))

    def test_different_names_are_not_repeated_flags(self):
        for op in ('&&', '||'):
            module = compile_source('proc f(a:bool,b:bool)->bool uses[]{return a ' + op + ' b;}')
            for x, y in product((False, True), repeat=2):
                answer = (x and y) if op == '&&' else (x or y)
                self.assertIs(run(module, 'f', [x, y])['result'], answer)
