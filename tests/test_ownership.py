"""Unique ownership, lexical borrows, CFG joins and before/after memory."""

from dataclasses import replace
from itertools import product
from pathlib import Path
import unittest

from abi import describe, interface
from check import compile_source
from flow import Change, Graph, Store
from flowcheck import InvalidGraph, verify_graph
from model import run
from syntax import AidError

EXAMPLES = Path(__file__).resolve().parents[1] / 'examples/systems'
OWNER = (EXAMPLES / 'ownership.aid').read_text(encoding='ascii')
LOANS = (EXAMPLES / 'loans.aid').read_text(encoding='ascii')
BASE = 'record Cell{x:u32;} '
OWN = BASE + 'proc f(c:own Cell)->u32 uses[read(c),write(c)]{'
EXCLUSIVE = BASE + 'proc f(c:edit Cell)->u32 uses[read(c),write(c)]{'
SLOT = BASE + 'proc f(c:slot<Cell>)->u32 uses[publish(c) on 0]{'
READ = BASE + 'proc f(c:loan Cell)->u32 uses[read(c)]{'


def owner_cases():
    yield LOANS.replace('guard buffer.used <', 'guard buffer.used <='), 'E76'
    yield LOANS.replace('length(&buffer)', 'length(buffer)'), 'E77'
    yield LOANS.replace('p: loan', 'p: edit'), 'E77'
    yield LOANS.replace('p: loan', 'p: own'), 'E77'
    yield LOANS.replace('return length(&buffer);', 'return before;'), 'E72'
    fn = BASE + 'fn get(r:loan Cell)->u32 uses[read(r)] ensures [result==r.x]=r.x;'
    yield fn + 'proc f(c:loan Cell)->u32 uses[read(c)]{return get(&c);}', 'OK'
    yield fn + 'proc f(c:loan Cell)->u32 uses[]{return get(&c);}', 'E21'
    yield fn + 'proc f(c:view<u32,1>)->u32 uses[read(c)]{return get(&c);}', 'E77'
    yield fn + 'proc f(c:receipt<Cell>)->u32 uses[read(c),consume(c) on 0]{retain c->get(&c);}', 'E77'
    yield fn + 'proc f(c:edit Cell)->u32 uses[read(c)]{edit c as w{return get(&w);}}', 'E95'
    yield fn + 'proc f(c:own Cell)->u32 uses[read(c)]{let z=move c;let v=get(&c);drop z;return v;}', 'E94'
    yield fn + 'proc f(c:own Cell)->u32 uses[read(c)]{let z=move c;let v=get(&z);drop z;return v;}', 'OK'
    yield fn + 'proc f(c:loan Cell)->u32 uses[read(c)]{return &c;}', 'E77'
    yield fn + 'proc f(c:loan Cell)->u32 uses[read(c)]{loan c as t{return get(&t);}}', 'OK'
    yield (
        (
            'fn head(v:loan view<u32,2>)->u32 uses[read(v)] requires [v[1]<3] ensures [result==v[0]]=v[0];'
            'proc f(data:edit view<u32,2>)->u32 uses[read(data),write(data)] ensures [result==2]{data[0]=2;data[1]=0;return head(&data); }'
        ),
        'OK',
    )
    for body, status in [
        ('drop c;return 0;', 'OK'),
        ('return 0;', 'E96'),
        ('let a=move c;drop a;return 1;', 'OK'),
        ('let a=move c;drop c;return 0;', 'E94'),
        ('let a=move c;let v=c.x;drop a;return v;', 'E94'),
        ('let a=move c;let b=move c;drop b;return 0;', 'E94'),
        ('drop c;drop c;return 0;', 'E94'),
        ('drop c;c.x=0;return 0;', 'E94'),
        ('loan c as r{let v=r.x;}let y=r.x;drop c;return y;', 'E94'),
        ('loan c as r{let v=r.x;loan r as rr{let w=rr.x;}}drop c;return 0;', 'OK'),
        ('loan c as r{store c.x=3;}drop c;return 0;', 'E95'),
        ('loan c as r{let a=move c;}drop c;return 0;', 'E95'),
        ('loan c as r{drop r;}return 0;', 'E95'),
        ('edit c as w{let a=c.x;}drop c;return 0;', 'E95'),
        ('edit c as w{w.x=w.x+%1;}drop c;return 0;', 'OK'),
        ('let a=move c;let b=move a;b.x=3;drop b;return 0;', 'OK'),
        ('if c.x==0{drop c;}else{}return 0;', 'E97'),
        ('if c.x==0{let a=move c;}else{let b=move c;}return 0;', 'E97'),
        ('if c.x==0{let a=move c;}else{let a=move c;}drop a;return 0;', 'OK'),
        ('if c.x==0{drop c;return 0;}else{let a=move c;}drop a;return 1;', 'OK'),
        ('let v=add_checked(c.x,1) else return 1;drop c;return v;', 'E96'),
        ('for i in 0..2 {loan c as v{let t=v.x;}}drop c;return 0;', 'OK'),
    ]:
        yield OWN + body + '}', status
    yield READ + 'drop c;return 0;}', 'E96'
    yield READ + 'let y=move c;return 0;}', 'E94'
    yield READ + 'edit c as w{w.x=0;}return 0;}', 'E95'
    yield READ + 'c.x=0;return 0;}', 'E98'
    yield READ.replace('read(c)', 'write(c)') + 'return 0;}', 'E98'
    yield EXCLUSIVE.replace(',write(c)', '') + 'c.x=0;return 0;}', 'E98'
    yield EXCLUSIVE + 'let a=move c;return 0;}', 'E94'
    yield EXCLUSIVE + 'edit c as w{w.x=3;} return c.x;}', 'OK'
    yield EXCLUSIVE + 'edit c as w{w.x=3;}return w.x;}', 'E94'
    yield SLOT + 'let new=move c;stage new.x=2;publish new->0;}', 'OK'
    yield SLOT + 'let new=move c;stage c.x=2;publish new->0;}', 'E94'
    yield SLOT + 'let new=move c;stage new.x=2;publish c->0;}', 'E94'
    yield SLOT + 'edit c as w{stage w.x=1;publish w->0;}}', 'E95'
    yield SLOT + 'edit c as w{stage w.x=1;}publish c->0;}', 'OK'
    yield SLOT + 'loan c as r{}cancel c->1;}', 'E95'
    yield SLOT + 'drop c;return 1;}', 'E96'
    yield OWNER.replace('target.count = next', 'target.count = 0'), 'E72'
    yield OWNER.replace('row[0] +% 1;', 'row[0] +% 2;'), 'E72'
    yield OWNER.replace('counter.key == old(counter.key)', 'counter.count == old(counter.count)'), 'E72'
    yield OWNER.replace('input.count;', 'input.key;'), 'E38'
    yield OWNER.replace('ordered [dst, src]', 'ordered [src, dst]'), 'E61'
    yield OWNER.replace('consume ticket', 'consume src'), 'E94'
    yield 'proc f(x:own u32)->u32 uses[]{return x;}', 'E94'
    yield 'proc f(p:loan view<u32,2>)->u32 uses[read(p)]{return p[0];}', 'OK'
    yield 'proc f(p:edit view<u32,2>)->u32 uses[write(p)]{store p[2]=0;return 0;}', 'E24'
    yield 'proc f(p:edit view<u32,2>)->u32 uses[write(p)] ensures [p[0]==1]{p[0]=1;return 0;}', 'E21'
    yield (
        'proc f(p:edit view<u32,2>)->u32 uses[read(p),write(p)] ensures [p[0]==old(p[1]),p[1]==old(p[0])]{let t=p[0];p[0]=p[1];p[1]=t;return 0;}',
        'OK',
    )
    yield (
        'proc f(p:edit view<u32,2>,i:u32)->u32 uses[read(p),write(p)] ensures [i==0 => result==3,i==1 => result==4]{p[0]=3;p[1]=4;guard i<2 else return 0;return p[i];}',
        'OK',
    )


def borrow_matrix():
    # The independent oracle grants reads through any shared alias,
    # freezes the parent for edits and permits writes via the editor only.
    for outer, inner, parent, name, op in product(
        ('loan', 'edit'), ('loan', 'edit'), ('c', 'a'), ('c', 'a', 'b'), ('read', 'write', 'drop', 'move')
    ):
        body = {
            'read': f'let x={name}.x;',
            'write': f'{name}.x=1;',
            'drop': f'drop {name};',
            'move': f'let u=move {name};',
        }[op]
        src = OWN + f'{outer} c as a{{{inner} {parent} as b{{{body}}}}}drop c;return 0;}}'
        yield src, 'OK' if outer == inner == 'loan' and op == 'read' else 'E95'
    for mode, name, op in product(('loan', 'edit'), ('c', 'a'), ('read', 'write', 'drop', 'move')):
        body = {
            'read': f'let x={name}.x;',
            'write': f'{name}.x=1;',
            'drop': f'drop {name};',
            'move': f'let u=move {name};',
        }[op]
        src = OWN + f'{mode} c as a{{{body}}}drop c;return 0;}}'
        allowed = (mode == 'loan' and op == 'read') or (
            mode == 'edit' and name == 'a' and op in ('read', 'write')
        )
        yield src, 'OK' if allowed else 'E95'


class OwnershipTests(unittest.TestCase):
    def test_loans_observe_the_state_at_the_call(self):
        module = compile_source(LOANS)
        self.assertIn('call i32 @aid.fn.length(ptr %p0)', module.ir)
        for used in (0, 4095, 4096, 2**32 - 1):
            result = run(module, 'append_one', [dict(used=used, flags=7)])
            self.assertEqual(result['result'], used + 1 if used < 4096 else 0)
            self.assertEqual(result['objects']['buffer'], dict(used=used + int(used < 4096), flags=7))
            self.assertEqual(len(result['events']), 4 if used < 4096 else 1)
        with self.assertRaises(AidError) as err:
            compile_source(LOANS.replace('guard buffer.used <', 'guard buffer.used <='))
        witness = err.exception.counterexample
        self.assertEqual(witness['inputs']['buffer.used'], '4096')
        self.assertEqual(witness['arguments']['p.used'], '4097')

    def test_controls(self):
        for i, (src, status) in enumerate([*owner_cases(), *borrow_matrix()]):
            with self.subTest(case=i):
                try:
                    m = compile_source(src)
                    _ = m.ir
                except AidError as ex:
                    self.assertEqual(ex.code, status, ex)
                else:
                    self.assertEqual(status, 'OK', src)

    def test_update_snapshots_and_no_writes_on_failure(self):
        m = compile_source(OWNER)
        for tag, count, code in [(7, 42, 0), (8, 42, 1), (7, 2**64 - 1, 2)]:
            obj = dict(key=7, count=count)
            result = run(m, 'advance', [obj, tag])
            self.assertEqual(result['result'], code)
            self.assertEqual(result['objects']['counter']['count'], count + int(code == 0))
            self.assertEqual(obj['count'], count)
            self.assertEqual(result['events'][-1], ['drop', 'owned'])
            self.assertEqual(sum(event[0] == 'store' for event in result['events']), int(code == 0))
        for flag in (0, 1, 2**32 - 1):
            result = run(m, 'update_row', [[0xFFFF_FFFF, 7, 8, 9], flag])
            self.assertEqual(result['objects']['row'], [0 if flag else 0xFFFF_FFFF, 7, 8, 9])

    def test_alias_guard_and_abi(self):
        source = (
            BASE + 'proc f(a:loan Cell,b:edit Cell)->u32 uses[read(a),write(b)]{store b.x=a.x;return 0;}'
        )
        module = compile_source(source)
        shared = dict(x=42)
        with self.assertRaisesRegex(ValueError, 'aliases'):
            run(module, 'f', [shared, shared])
        self.assertIn('const Aid_Cell *p0, Aid_Cell *p1', interface(module, 'c'))
        self.assertIn('p0: *const Aid_Cell, p1: *mut Aid_Cell', interface(module, 'rust'))
        args = describe(module)['procedures'][0]['arguments']
        self.assertEqual([x['writable'] for x in args], [False, True])
        self.assertEqual(describe(module)['version'], 3)

    def test_erased_borrowing_matches_direct_access(self):
        one = compile_source(
            OWN + 'let holder=move c; edit holder as w {w.x=w.x+%1;} drop holder; return 0;}'
        )
        two = compile_source(EXCLUSIVE + 'c.x=c.x+%1;return 0;}')
        self.assertEqual(one.ir, two.ir)
        self.assertEqual(one.ir.count('store i32'), 1)

    def test_graph_replays_moves_drops_and_exclusivity(self):
        src = OWN + 'let holder=move c; edit holder as w {w.x=w.x+%1;} drop holder; return 0;}'
        for change in ('move', 'drop', 'end', 'alias'):
            m = compile_source(src)
            graph = m.graphs['f']
            (b,) = graph.blocks
            new = []
            for inst in b.instructions:
                if isinstance(inst, Change) and inst.op == change:
                    continue
                if isinstance(inst, Store) and change == 'alias':
                    inst = replace(inst, via='holder')
                new.append(inst)
            m.graphs['f'] = replace(graph, blocks=(replace(b, instructions=tuple(new)),))
            with self.assertRaises(InvalidGraph):
                _ = m.ir

    def test_graph_joins_require_the_same_borrow_stack(self):
        source = (
            'proc f(c:view<u32,1>, n:u32)->u32 uses[]{ if n==0 {} else {} '
            'loan c as a {loan c as b {}} return 0;}'
        )
        module = compile_source(source)
        head, left, right, join = module.graphs['f'].blocks
        a, b, end_b, end_a = join.instructions

        def verify(first, second, ends):
            graph = Graph((
                head,
                replace(left, instructions=first),
                replace(right, instructions=second),
                replace(join, instructions=ends),
            ))
            verify_graph(module.procs['f'], graph, module.target)

        # Close the stack in the order required by the first predecessor.
        # Neither the label order nor that predecessor may choose for both.
        for first, second, ends in (((a, b), (b, a), (end_b, end_a)), ((b, a), (a, b), (end_a, end_b))):
            verify(first, first, ends)
            with self.assertRaisesRegex(InvalidGraph, 'ownership mismatch'):
                verify(first, second, ends)
