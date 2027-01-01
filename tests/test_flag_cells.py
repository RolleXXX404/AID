"""Memory exclusions and impossible boolean predecessors are independent."""

from dataclasses import replace
from itertools import product
import unittest

from check import compile_source
from flow import Branch, Compute, Ref
from flowcheck import InvalidGraph, verify_graph
from model import run
from syntax import AidError

TYPES = ('i32', 'i64', 'u32', 'u64')
VALID = (
    'false || i<4',
    '!(true && i>=4)',
    'when(b){true->i<4;false->false;}',
    'b && i<4',
)
UNSAFE = ('when(b){true->true;false->i<4;}', 'b || i<4')
DIVIDE = """proc f(n:i32, a:edit view<i32,1>, b:bool)->i32 uses[read(a),write(a)]{
    guard a[0]!=0 else return 7;
    guard a[0]!=-1 else return 7;
    let pick=when(b){true->true;false->false;};
    if pick{return n/a[0];} return n%a[0];
}"""


def lookup(ty, condition, expr):
    return (
        f'proc f(a:loan view<{ty},1>,b:bool,i:u32,t:loan view<u32,4>)->u32 uses[read(a),read(t)]{{'
        f'guard a[0]{condition} else return 99;let safe={expr};'
        'guard safe else return 9;return t[i];}'
    )


def mixed(expr):
    # One cell has a signed exclusion, the other has none. The order of
    # iteration over their shared keys can vary with PYTHONHASHSEED.
    return (
        lookup('i32', '!=0', expr)
        .replace('b:bool', 'c:loan view<u32,1>,b:bool')
        .replace('read(t)', 'read(c),read(t)')
        .replace('let safe=', 'guard c[0]>0 else return 77;let safe=')
    )


def cases():
    for ty in TYPES:
        probes = ('!=0', '>0', '<8', '==0', '!=8') + (('!=-1',) if ty.startswith('i') else ())
        for condition, expr in product(probes, VALID + UNSAFE):
            yield lookup(ty, condition, expr), 'OK' if expr in VALID else 'E24'
    for expr in VALID + UNSAFE:
        yield mixed(expr), 'OK' if expr in VALID else 'E24'
    for ty in ('i32', 'i64'):
        source = DIVIDE.replace('i32', ty)
        yield source, 'OK'
        for write in ('a[0]=0;', 'a[0]=-1;', 'if b{a[0]=0;}', 'if b{a[0]=-1;}'):
            yield source.replace('let pick', write + 'let pick'), 'E17'
        for body in ('return b && x;', 'let mut ok=b; if x{ok=false;}return ok;'):
            yield (
                f'proc f(a:loan view<{ty},1>,b:bool,x:bool)->bool uses[read(a)]'
                '{guard a[0]!=0 else return false;' + body + '}',
                'OK',
            )


class FlagCells(unittest.TestCase):
    def test_decisions(self):
        for source, code in cases():
            with self.subTest(source=source):
                if code == 'OK':
                    compile_source(source)
                else:
                    with self.assertRaises(AidError) as err:
                        compile_source(source)
                    self.assertEqual(err.exception.code, code)

    def test_lookup_and_first_failure(self):
        t = [31, 29, 11, 42]
        for ty, expr in product(TYPES, VALID):
            module = compile_source(lookup(ty, '!=0', expr))
            for a, b, i in product((0, 1, 8), (False, True), (0, 3, 4, 2**32 - 1)):
                response = run(module, 'f', [[a], b, i, t])
                take = a != 0 and i < 4 and (b or expr in VALID[:2])
                self.assertEqual(response['result'], t[i] if take else 9 if a else 99)
                self.assertEqual(len(response['events']), 1 + int(take))

    def test_cells_with_distinct_exclusions(self):
        table = [7, 11, 13, 17]
        for expr in VALID:
            module = compile_source(mixed(expr))
            for a, c, b, i in product((-1, 0, 1), (0, 1), (False, True), (3, 4)):
                response = run(module, 'f', [[a], [c], b, i, table])
                take = a != 0 and c != 0 and i < 4 and (b or expr in VALID[:2])
                answer = 99 if not a else 77 if not c else table[i] if take else 9
                self.assertEqual(response['result'], answer)
                self.assertEqual(len(response['events']), 1 + int(a != 0) + int(take))

    def test_signed_holes_survive_boolean_joins(self):
        for width in (32, 64):
            module = compile_source(DIVIDE.replace('i32', f'i{width}'))
            edge = 1 << (width - 1)
            for n, d, b in product((-edge, -7, 0, 7, edge - 1), (-edge, -2, -1, 0, 1, 3), (False, True)):
                answer = 7
                if d not in (0, -1):
                    q = abs(n) // abs(d) * (-1 if (n < 0) != (d < 0) else 1)
                    answer = q if b else n - q * d
                self.assertEqual(run(module, 'f', [n, [d], b])['result'], answer)

    def test_cfg_rechecks_the_literal_predecessor(self):
        for ty in TYPES:
            module = compile_source(lookup(ty, '!=0', VALID[0]))
            graph = module.graphs['f']
            blocks = list(graph.blocks)
            (index,) = (
                i
                for i, block in enumerate(blocks)
                if isinstance(block.end, Branch) and block.end.condition == Ref(0, 1)
            )
            # A real input can now bypass the bound. The original proof-use
            # metadata must not allow the unchecked load on that path.
            block = blocks[index]
            blocks[index] = replace(block, end=replace(block.end, condition=Ref('p1', 1)))
            with self.assertRaisesRegex(InvalidGraph, 'unproven index'):
                verify_graph(module.procs['f'], replace(graph, blocks=tuple(blocks)), module.target)

    def test_cfg_rechecks_both_divisor_exclusions(self):
        module = compile_source(DIVIDE)
        graph = module.graphs['f']
        for value, cause in ((-1, 'nonzero'), (0, 'minimum')):

            def change(op):
                if isinstance(op, Compute) and op.op == '!=':
                    ref, k = op.args
                    return replace(op, args=(ref, replace(k, key=value)))
                return op

            blocks = tuple(
                replace(block, instructions=tuple(map(change, block.instructions)))
                for block in graph.blocks
            )
            with self.assertRaisesRegex(InvalidGraph, cause):
                verify_graph(module.procs['f'], replace(graph, blocks=blocks), module.target)
