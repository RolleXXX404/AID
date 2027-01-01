"""Common consequences of saved flags follow the subject's scalar version."""

from dataclasses import replace
from itertools import product
import unittest

from check import compile_source
from flow import Compute, Ref, ScalarPhi
from flowcheck import InvalidGraph, verify_graph
from model import run
from syntax import AidError
from verification.arithmetic.flag_choice import SOURCE as SAMPLE, uncontracted

START = """proc f(x:u32,y:u32,b:bool,p:bool,q:bool,t:loan view<u32,4>)->u32 uses[read(t)]{
    let mut i=x;
    let safe=i<4;
    let left=safe && p;
    let right=q && safe;
    let other=y<4;
"""
END = 'guard ok else return 9;return t[i];}'
GOOD = {
    'let ok=when(b){true->left;false->right;};': lambda b, p, q: p if b else q,
    'let ok=when(b){true->safe && p;else->q && safe;};': lambda b, p, q: p if b else q,
    'let ok=left || right;': lambda b, p, q: p or q,
    'let ok=(safe && p) || (q && safe);': lambda b, p, q: p or q,
    'let ok=(left || right) && b;': lambda b, p, q: b and (p or q),
    'let ok=((p && safe) || (q && safe)) && b;': lambda b, p, q: b and (p or q),
    'let ok=!((!left && !right) || !b);': lambda b, p, q: b and (p or q),
    'let ok=!((!safe || p) && (q || !safe));': lambda b, p, q: not (p and q),
    'let mut ok=left; if b{ok=right;}': lambda b, p, q: q if b else p,
    'let ok=when(b){true->right;else->false;};': lambda b, p, q: b and q,
    'let ok=when(b){true->false;else->left;};': lambda b, p, q: not b and p,
    'let mut ok=left; if b{ok=right;}else{ok=safe;}': lambda b, p, q: q if b else True,
    'let mut ok=left; if b{ok=right;} if p{ok=safe;}': lambda b, p, q: p or (b and q),
    'let mut ok=false; do{ok=safe;} when b limit 2 exhausted return 9;': lambda b, p, q: not b,
}
BAD = (
    'let ok=when(b){true->left;else->other;};',
    'let ok=when(b){true->left;else->!safe;};',
    'let ok=left || q;',
    'let ok=(p && safe) || (q && other);',
    'let ok=(p && safe) || (q && !safe);',
    'let ok=(left || q) && b;',
    'let ok=((p && safe) || (q && other)) && b;',
    'let ok=!((!left && right) || !b);',
    'let ok=!((!safe || p) && (q || safe));',
    'let mut ok=left; if b{ok=other;}',
    'let mut ok=left; if b{ok=!safe;}',
    'let mut ok=left; if b{ok=true;}',
    # A store of false does not itself carry the common index check.
    'let mut ok=false; if b{ok=right;}',
    'let mut ok=left; if b{ok=false;}',
    'let mut ok=left; if b{i=y;ok=false;}',
    'let mut ok=left; if b{ok=false;i=y;}',
    'let mut ok=false; if b{ok=right;}else{i=y;}',
    'let mut ok=false; if b{i=y;ok=i<4;}',
    'let mut ok=left; if b{i=y;ok=right;}',
    'let mut ok=left; if b{i=i;ok=right;}',
    'let ok=left || right; i=y;',
    'let ok=left || right; if b{i=y;}',
    'let mut ok=right; do{i=y;ok=safe;} when b limit 2 exhausted return 9;',
)
LANE = 'value class Lane(val index:u32) in 0..4;'
DIV = """proc f(x:i32,d:i32,b:bool,p:bool)->i32 uses[]{
    let valid=d!=0 && d!=-1;
    let one=valid && b;let two=valid && p;
    let ok=one || two;
    guard ok else return 7;
    return x/d;
}"""
NESTED = """proc f(n:u32)->u32 uses[]{
    let enabled=when(val z=true){true->z;else->false;};
    let ok=when(enabled){true->false;else->n>=4;};
    guard ok else return 9;
    return n-1;
}"""
FORCED = """proc f(n:u32,b:bool)->u32 uses[]{
    let disabled=false;
    let ok=!(b && disabled) && n<4;
    guard !ok && ok else return 7;
    return n+1;
}"""
DIRECT = """proc f(n:u32,d:u32,b:bool)->u32 uses[]{
    let mut valid=!((n<d || d!=0) || (!b && d>0));
    if b{valid=false;}
    let step=valid;
    guard step && d>0 else return 7;
    return 1/d;
}"""
EDGES = """proc f(n:u32,t:loan view<u32,4>)->u32 uses[read(t)]{
    let high=n>1;
    let ok=high || when(!high){true->false;else->true;};
    guard ok && !ok else return 9;
    return t[n];
}"""
NESTED_EDGES = """proc f(n:u32,d:u32)->u32 uses[]{
    let low=(n>=4)==false;
    let saved=low;
    let ok=(!saved || !saved) && d!=0;
    guard !ok && ok else return 9;
    return n-1;
}"""


def at_limit(count):
    flags = ''.join(f'let m{i}=m{i - 1} && i<{i + 4};' for i in range(1, count))
    both = f'let l=m{count - 1} && p;let r=q && m{count - 1};let ok=l || r;'
    return START + 'let m0=safe;' + flags + both + END


def cases():
    for expr in ('i<4', '(i&4294967292)==0', 'i in 0..4', 'i is Lane'):
        start = (LANE if expr.endswith('Lane') else '') + START.replace('i<4', expr)
        end = END.replace('t[i]', 't[i.index]') if expr.endswith('Lane') else END
        for definition in GOOD:
            yield start + definition + end, 'OK'
        for definition in BAD:
            yield start + definition + end, 'E91' if expr.endswith('Lane') else 'E24'
    yield SAMPLE, 'OK'
    yield SAMPLE.replace('return table[i]', 'return table[acquire(index)]'), 'E24'
    yield SAMPLE.replace('safe && acquire(backup)', 'true && acquire(backup)'), 'E24'
    yield SAMPLE.replace('before(primary,0,backup,0)', 'before(backup,0,primary,0)'), 'E72'
    yield SAMPLE.replace('return table[i]', 'return table[0]'), 'E72'
    yield NESTED, 'OK'
    yield NESTED.replace('n>=4', 'n>=0'), 'E16'
    yield FORCED, 'OK'
    yield FORCED.replace('n<4', 'n>4'), 'E16'
    yield DIRECT, 'OK'
    yield DIRECT.replace('step && d>0', 'step'), 'E17'
    yield EDGES, 'OK'
    yield EDGES.replace('n>1', 'n>4'), 'E24'
    yield NESTED_EDGES, 'OK'
    yield NESTED_EDGES.replace('!saved || !saved', '!saved || d==2'), 'E16'
    yield at_limit(128), 'OK'
    yield at_limit(129), 'E24'
    for width in (32, 64):
        source = DIV.replace('i32', f'i{width}')
        yield source, 'OK'
        yield source.replace('valid && p', 'p'), 'E17'
        # Zero is still excluded, but MIN / -1 would overflow.
        yield source.replace('d!=-1', 'd!=1'), 'E16'


class SharedFlags(unittest.TestCase):
    def test_decisions(self):
        for source, code in cases():
            with self.subTest(source=source):
                if code == 'OK':
                    compile_source(source)
                else:
                    with self.assertRaises(AidError) as err:
                        compile_source(source)
                    self.assertEqual(err.exception.code, code)

    def test_inputs(self):
        table = [7, 17, 27, 37]
        for definition, accept in GOOD.items():
            m = compile_source(START + definition + END)
            for n, b, p, q in product((0, 3, 4, 2**32 - 1), (False, True), (False, True), (False, True)):
                response = run(m, 'f', [n, 123, b, p, q, table])
                take = n < 4 and accept(b, p, q)
                self.assertEqual(response['result'], table[n] if take else 9)
                self.assertEqual(len(response['events']), int(take))

    def test_conditional_acquires_and_erasure(self):
        m = compile_source(SAMPLE)
        self.assertEqual(m.ir.count('load atomic i32'), 3)
        self.assertEqual(m.ir, compile_source(uncontracted(SAMPLE)).ir)
        table = [11, 12, 13, 14]
        for i, a, b in product((0, 2, 3, 4, 2**32 - 1), (0, 1, 7), (0, 1, 7)):
            args = [
                dict(reads=[i]),
                dict(reads=[a] if i < 4 else []),
                dict(reads=[b] if i < 4 and not a else []),
                table,
            ]
            response = run(m, 'read_enabled', args)
            self.assertEqual(response['result'], table[i] if i < 4 and (a or b) else 9)
            self.assertEqual(
                [name for op, name, *_ in response['events'] if op == 'acquire'],
                ['index'] if i >= 4 else ['index', 'primary'] if a else ['index', 'primary', 'backup'],
            )

    def test_cfg_mutating_one_input_loses_the_guarantee(self):
        for definition in ('let ok=when(b){true->left;else->right;};', 'let mut ok=left;if b{ok=right;}'):
            module = compile_source(START + definition + END)
            graph = module.graphs['f']
            blocks = list(graph.blocks)
            index = max(
                i
                for i, block in enumerate(blocks)
                if any(isinstance(step, ScalarPhi) for step in block.instructions)
            )
            block = blocks[index]
            phi, *rest = block.instructions
            self.assertIsInstance(phi, ScalarPhi)
            for k in (0, 1):
                incoming = list(phi.incoming)
                incoming[k] = (incoming[k][0], Ref('p3', 1))
                changed = replace(phi, incoming=tuple(incoming))
                blocks[index] = replace(block, instructions=(changed, *rest))
                with self.assertRaisesRegex(InvalidGraph, 'unproven index'):
                    verify_graph(module.procs['f'], replace(graph, blocks=tuple(blocks)), module.target)

    def test_only_the_requested_edge_uses_a_proved_predicate(self):
        module = compile_source(EDGES)
        requests = [
            b.end.proof_edges for b in module.graphs['f'].blocks if getattr(b.end, 'proof_uses', ())
        ]
        self.assertEqual(requests[-2:], [(((0, False),), ()), ((), ((0, False),))])
        for n in (0, 1, 2, 4, 2**32 - 1):
            out = run(module, 'f', [n, [11, 12, 13, 14]])
            self.assertEqual(out['result'], 9)
            self.assertFalse(out['events'])

    def test_an_edge_request_cannot_authorize_a_different_predicate_or_polarity(self):
        module = compile_source(START + 'let ok=left || right;' + END)
        graph = module.graphs['f']
        branch = next(b for b in reversed(graph.blocks) if getattr(b.end, 'proof_uses', ()))
        self.assertEqual(branch.end.proof_edges, ((), ((0, True),)))
        for requests in (
            (),
            ((),),
            ((), ()),
            ((), ((-1, True),)),
            ((), ((1, True),)),
            ((), ((0, 1),)),
            ((), ((False, True),)),
            ((), ((0, True), (0, True))),
            (((0, True),), ()),
            ((), ((0, False),)),
        ):
            end = replace(branch.end, proof_edges=requests)
            blocks = tuple(replace(block, end=end) if block is branch else block for block in graph.blocks)
            with self.subTest(requests=requests), self.assertRaises(InvalidGraph):
                verify_graph(module.procs['f'], replace(graph, blocks=blocks), module.target)

    def test_cfg_rechecks_the_common_producer(self):
        m = compile_source(START + 'let ok=left || right;' + END)
        graph = m.graphs['f']

        def change(op):
            if isinstance(op, Compute) and op.op == '<':
                return replace(op, args=(Ref('p1', 32), op.args[1]))
            return op

        blocks = tuple(
            replace(block, instructions=tuple(map(change, block.instructions))) for block in graph.blocks
        )
        with self.assertRaisesRegex(InvalidGraph, 'unproven index'):
            verify_graph(m.procs['f'], replace(graph, blocks=blocks), m.target)
