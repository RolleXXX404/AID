"""Flag implications must stay attached to the exact scalar that was tested."""

from dataclasses import replace
from itertools import product
import unittest

from check import compile_source
from flow import Compute, Ref, ScalarPhi
from flowcheck import InvalidGraph, Verifier, verify_graph
from model import run
from syntax import AidError

INDEX = """proc f(n:u32,t:view<u32,4>)->u32 uses[read(t)]{
    let safe=n<4;
    guard safe else return 9;
    return t[n];
}"""
MUTABLE = """proc f(x:u32,b:bool,t:view<u32,4>)->u32 uses[read(t)]{
    let mut n=x;
    let mut safe=n<4;
    guard safe else return 9;
    return t[n];
}"""
SAVED = """proc f(s:signal<u32>,t:view<u32,4>)->u32 uses[acquire(s),read(t)]
    ensures[reads(s)==1, observed(s,0)>=4 => result==9]{
    let n=acquire(s);
    let valid=n in 0..4;
    guard valid else return 9;
    return t[n];
}"""
MASK = """proc f(x:u32,b:bool,t:view<u32,4>)->u32 uses[read(t)]{
    let valid=b && x&4294967292==0;
    guard valid else return 9;
    return t[x];
}"""
INTERVAL = """proc f(n:u32,k:bool,t:view<u32,4>)->u32 uses[read(t)]{
    let valid=n>0 && k && n<=4;
    guard valid else return 9;
    return t[n-1];
}"""
SUBJECTS = """proc f(x:u32,y:u32,b:bool)->u32 uses[]{
    let mut n=x;
    let mut d=y;
    let valid=n<4 && d!=0;
    if b{n=y;}
    guard valid else return 9;
    return n/d;
}"""
SIGN = """proc f(d:i32,x:i32)->i32 uses[]{
    let invalid=d==0 || d== -1;
    let valid=!invalid;
    guard valid else return 7;
    return x/d;
}"""
CAST = """value class I(val k:u32) in 0..4;
proc f(x:u32,t:view<u32,4>)->u32 uses[read(t)]{
    let safe=x is I;
    guard safe else return 9;
    return t[x.k];
}"""
ALIAS = """proc f(x:u32,y:u32,t:view<u32,4>)->u32 uses[read(t)]{
    let safe=x<4;
    let saved=safe;
    guard saved else return 9;
    return t[x];
}"""
LOOP = """proc f(x:u32,t:view<u32,4>)->u32 uses[read(t)]{
    let mut n=x;
    let valid=n<4;
    for i in 0..2 {n=x;}
    guard valid else return 9;
    return t[n];
}"""
PROJECTION = """proc f(x:u32,d:u32,t:view<u32,4>)->u32 uses[read(t)]{
    let reject=x!=0 || (x&4294967292==0 || d>0);
    let check=reject;
    guard !check else return 7;
    return t[d];
}"""


def cases():
    for src in (INDEX, MUTABLE, SAVED, MASK, INTERVAL, SUBJECTS, SIGN, CAST, ALIAS, PROJECTION):
        yield src, 'OK'
    for condition in (
        '4>n',
        'n<=3',
        '!(n>=4)',
        'n in 0..4',
        'n !in 4..=4294967295',
        'n&4294967292==0',
        'bits(n,2,30)==0',
        'n<4 && true',
        'n<4 && n+1!=0',
    ):
        yield INDEX.replace('n<4', condition), 'OK'
    for use in ('safe==true', 'true==safe', 'safe!=false', 'false!=safe', '!!safe', '!safe==false'):
        yield INDEX.replace('guard safe', 'guard ' + use), 'OK'
    for edit, code in (
        ('n=x;', 'E24'),
        ('n=7;', 'E24'),
        ('safe=true;', 'E24'),
        ('safe=!safe;', 'E24'),
        ('safe=n<4;', 'OK'),
        ('let copy=safe;safe=false;safe=copy;', 'OK'),
        ('if b{n=x;}', 'E24'),
        ('if b{safe=true;}', 'E24'),
        ('if b{let k=n;}', 'OK'),
        ('if b{let tmp=x;safe=tmp<4;}else{return 9;}let tmp=x;', 'E24'),
        ('do limit 2 {n=x;} when b exhausted return 9;', 'E24'),
    ):
        yield MUTABLE.replace('guard safe', edit + 'guard safe'), code
    for src, old, new, code in (
        (INDEX, 'n<4', 'n<5', 'E24'),
        (INDEX, 'guard safe', 'guard !safe', 'E24'),
        (
            INDEX,
            'guard safe else return 9;\n    return t[n];',
            'return when(safe){true->t[n];false->9;};',
            'OK',
        ),
        (INTERVAL, 'n>0 && k && n<=4', 'n>0 || k || n<=4', 'E16'),
        (INTERVAL, 'n<=4', 'n<=5', 'E24'),
        (INTERVAL, 'n>0', 'n>=0', 'E16'),
        (INTERVAL, 'n>0 && k && n<=4', '!(n==0 || (!k || n>4))', 'OK'),
        (MASK, '&&', '||', 'E24'),
        (MASK, '4294967292', '4294967288', 'E24'),
        (SUBJECTS, 'n=y;', 'd=x;', 'E17'),
        (SUBJECTS, 'return n/d;', 'return n+1;', 'E16'),
        (SUBJECTS, 'if b{n=y;}', 'if b{d=0;}', 'E17'),
        (SIGN, 'd==0 || d== -1', 'd==0', 'E16'),
        (SIGN, 'd==0 || d== -1', 'd== -1', 'E17'),
        (SIGN, 'd==0 || d== -1', 'd in -1..1', 'OK'),
        (SIGN, 'i32', 'i64', 'OK'),
        (CAST, 'x is I', 'x !is I', 'E91'),
        (SAVED, 'return t[n];', 'return t[acquire(s)];', 'E24'),
        (SAVED, 'let n=acquire(s);', 'let mut n=acquire(s);', 'OK'),
        (SAVED.replace('let n=', 'let mut n='), 'guard valid', 'n=acquire(s);guard valid', 'E24'),
        (ALIAS, 'let saved=safe;', 'let saved=y<4;', 'E24'),
    ):
        yield src.replace(old, new), code
    yield LOOP, 'E24'
    for count, code in ((128, 'OK'), (129, 'E24')):
        flags = ''.join(f'let b{i}=b{i - 1} && n<8;' for i in range(1, count))
        yield (
            INDEX.replace('let safe=n<4;', 'let b0=n<4;' + flags).replace(
                'guard safe', f'guard b{count - 1}'
            ),
            code,
        )
    yield 'proc f(x:u32)->bool uses[]{let safe=x<4;return safe && x+1>0;}', 'OK'
    yield 'proc f(x:u32)->bool uses[]{let safe=x<4;return !safe || x+1>0;}', 'OK'
    yield 'proc f(x:u32)->bool uses[]{let safe=x<4;return safe || x+1>0;}', 'E16'
    yield 'proc f(x:u32)->u32 uses[]{let ok=x+%1<4;guard ok else return 9;return x+1;}', 'E16'
    yield 'proc f(x:u32)->u32 uses[]{let d:u32=0;let ok=d!=0;guard ok else return 9;return x/d;}', 'E17'
    yield 'proc f(x:u32)->u32 uses[]{let ok=x<4;guard !ok && ok else return 0;return x+1;}', 'E16'
    for expr in (
        'd!=0 && false',
        'false && d!=0',
        '!(true || d==0)',
        '!(d==0 || true)',
        'off && d>0',
        'd!=0 && (off && d<4)',
        '!(d==0 || !off)',
    ):
        yield (
            'proc f(d:u32)->u32 uses[]{let off=false;'
            f'let ok={expr};let saved=ok;guard saved else return 9;return 12/d;}}',
            'E17',
        )
    yield (
        'proc f(n:u32,d:u32)->u32 uses[]{let ok=false && n>1 && d<=4;'
        'guard ok && n==0 else return 7;return n+d;}',
        'OK',
    )
    yield INDEX.replace('guard safe', 'let alias=true==safe;guard alias'), 'OK'
    yield INDEX.replace('guard safe', 'let alias=safe==false;guard !alias'), 'OK'
    yield (
        SAVED.replace('let valid=n in 0..4;', 'let valid=n<4 && acquire(s)>0;').replace(
            'reads(s)==1', 'reads(s)==1 || reads(s)==2'
        ),
        'OK',
    )
    for change in ('s.h=8;', 'edit s as row {row.h=9;}'):
        src = 'record R{h:u32;} proc f(s:edit R,t:view<u32,4>)->u32 uses[read(s),write(s),read(t)]{'
        yield src + 'let ok=s.h<4;' + change + 'guard ok else return 7;return t[s.h];}', 'E24'
        yield src + 'let n=s.h;let ok=n<4;' + change + 'guard ok else return 7;return t[n];}', 'OK'


class SavedFlags(unittest.TestCase):
    def test_decisions(self):
        for src, code in cases():
            with self.subTest(src=src):
                if code == 'OK':
                    compile_source(src)
                else:
                    with self.assertRaises(AidError) as err:
                        compile_source(src)
                    self.assertEqual(err.exception.code, code)

    def test_no_extra_loads_or_guards(self):
        table = [11, 22, 33, 44]
        for src, assignment, name in (
            (INDEX, 'n<4', 'safe'),
            (SAVED, 'n in 0..4', 'valid'),
            (CAST, 'x is I', 'safe'),
        ):
            direct = src.replace(f'let {name}={assignment};', '').replace(
                'guard ' + name, 'guard ' + assignment
            )
            for target in ('aarch64', 'riscv64', 'x86_64'):
                m = compile_source(src, target)
                self.assertEqual(m.ir, compile_source(direct, target).ir)
                self.assertEqual(m.ir.count('load atomic'), int(src == SAVED))
                for n in (0, 1, 2, 3, 4, 2**32 - 1):
                    result = run(m, 'f', [dict(reads=[n]) if src == SAVED else n, table])
                    self.assertEqual(result['result'], table[n] if n < 4 else 9)

    def test_each_subject_and_version_is_separate(self):
        m = compile_source(SUBJECTS)
        for x, y, b in product([0, 2, 3, 4, 2**32 - 1], [0, 1, 7, 2**32 - 1], [True, False]):
            result = run(m, 'f', [x, y, b])
            self.assertEqual(result['result'], (y if b else x) // y if x < 4 and y else 9)

    def test_cfg_tracks_real_predicate_and_each_incoming_edge(self):
        for src in (ALIAS, INTERVAL, MASK):
            m = compile_source(src)
            graph = m.graphs['f']
            changed = 0

            def change(op):
                nonlocal changed
                if src == ALIAS and isinstance(op, Compute) and op.op == '<':
                    changed += 1
                    return replace(op, args=(Ref('p1', 32), op.args[1]))
                if src != ALIAS and isinstance(op, ScalarPhi) and op.result.width == 1:
                    (a, x), (b, y) = op.incoming
                    changed += 1
                    return replace(op, incoming=((a, x), (b, Ref(1, 1))))
                return op

            blocks = tuple(
                replace(b, instructions=tuple(change(i) for i in b.instructions)) for b in graph.blocks
            )
            self.assertGreater(changed, 0)
            with self.assertRaises(InvalidGraph):
                verify_graph(m.procs['f'], replace(graph, blocks=blocks), m.target)

    def test_alias_chain_does_not_duplicate_a_predicate(self):
        src = INDEX.replace(
            'guard safe',
            ''.join(
                f'let b{i}={name} && {name};'
                for i in range(24)
                for name in ['safe' if not i else f'b{i - 1}']
            )
            + 'guard b23',
        )
        m = compile_source(src)
        self.assertEqual(m.ir.count('icmp ult'), 1)
        self.assertEqual(run(m, 'f', [3, [11, 22, 33, 44]])['result'], 44)

    def test_graph_cache_retains_polarity_and_checks_each_path_again(self):
        src = """proc f(n:u32,b:bool,t:view<u32,4>)->u32 uses[read(t)]{
            let ok=n<4;
            if b {
                guard n<2 else return 9;
                guard ok else return 9;
                return t[n];
            }
            if !ok {return n-4;}
            return t[n];
        }"""
        m = compile_source(src)

        class Count(Verifier):
            def __init__(self):
                super().__init__(m.procs['f'], m.target)
                self.resolutions = []

            def resolve_flag(self, key):
                self.resolutions.append(key)
                return super().resolve_flag(key)

        verifier = Count()
        verifier.verify(m.graphs['f'])
        self.assertEqual(len(verifier.resolutions), 2)
        self.assertEqual({bit for _, bit in verifier.resolutions}, {False, True})
        self.assertFalse(Count().resolved_flags)
        for n, b in product((0, 1, 2, 3, 4, 10), (False, True)):
            expected = 9 if b and n >= 2 else 50 + n if n < 4 else n - 4
            self.assertEqual(run(m, 'f', [n, b, [50, 51, 52, 53]])['result'], expected)
        # A cached interval from the first arm would incorrectly certify this index.
        bad = src.replace('view<u32,4>', 'view<u32,2>')
        with self.assertRaisesRegex(AidError, 'E24'):
            compile_source(bad)
        proc = m.procs['f']
        token, table = proc.params[-1]
        params = (*proc.params[:-1], (token, replace(table, size=2)))
        with self.assertRaisesRegex(InvalidGraph, 'unproven index'):
            verify_graph(replace(proc, params=params), m.graphs['f'], m.target)
