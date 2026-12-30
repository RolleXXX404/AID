"""Guarded extents, half-open counted loops and version-specific index bounds."""

from dataclasses import replace
import unittest

from check import compile_source
from flow import Compute, Ref, Store
from flowcheck import InvalidGraph, verify_graph
from model import run
import solver_bridge as solver
from syntax import AidError

HEAD = """proc paint(dst:edit buffer<u32,16>,base:u32,n:u32,m:u32,flag:u32)->u32
    uses[read(dst),write(dst)] """
GUARDS = 'guard base<=16 else return 1; guard n<=16-base else return 1;'
LOOP = """for i in 0..n limit 16 invariant [i<=n] {
        let at=base+i;
        dst[at]=m;
    }"""
BASE = HEAD + '{' + GUARDS + LOOP + 'return 0;}'
POST = """ensures [
   base>16 || (base<=16 && n>16-base) => result==1 && unwritten(dst),
   base<=16 && n<=16-base => result==0,
   n==0 => unwritten(dst),
   result==0 => all j in 0..n limit 16 {dst[base+j]==m},
   result==0 => all k in 0..16 limit 16 {k<base || k>=base+n => dst[k]==old(dst[k])}
] """
WEAK = BASE.replace(HEAD, HEAD + POST)
STRONG = WEAK.replace('[i<=n]', '[i<=n, all j in 0..i {dst[base+j]==m}]')


def cases():
    yield BASE, 'OK'
    yield STRONG, 'OK'
    yield WEAK, 'E72'
    yield STRONG.replace('dst[at]=m;', 'dst[at]=flag;'), 'E88'
    yield STRONG.replace('base+i', 'i+base'), 'OK'
    yield BASE.replace('n<=16-base', '16-base>=n'), 'OK'
    for op in ('<', '<=', '=='):
        yield BASE.replace('n<=16-base', 'n' + op + '16-base'), 'OK'
    yield BASE.replace('guard n<=16-base else return 1;', 'if n>16-base {return 1;}'), 'OK'
    yield BASE.replace('guard n<=16-base else return 1;', 'if 16-base<n {return 1;}'), 'OK'
    yield BASE.replace('16-base', 'CAP-base').replace('proc paint', 'const CAP:u32=16;proc paint'), 'OK'
    yield BASE.replace(LOOP, 'let length=n;' + LOOP.replace('0..n', '0..length')), 'OK'
    yield BASE.replace(LOOP, LOOP.replace('dst[at]=m;', 'dst[at]=dst[base+i];')), 'OK'
    yield BASE.replace(LOOP, LOOP.replace('base+i', 'base+i+1')), 'E24'
    yield BASE.replace('16-base', '16-%base'), 'E83'
    yield BASE.replace('16-base', '16'), 'E24'
    yield BASE.replace('guard base<=16 else return 1;', ''), 'E16'
    limits = 'guard m<=16 else return 1; guard n<=16 else return 1; guard base<=16 else return 1;'
    guarded = 'guard n<=16-base else return 1;'
    for check, want in [
        ('guard n<=17-base else return 1;', 'E24'),
        ('guard n<=16-m else return 1;', 'E24'),
        ('guard m<=16-base else return 1;', 'E24'),
        ('guard n>=16-base else return 1;', 'E24'),
        ('guard n!=16-base else return 1;', 'E24'),
        ('guard n<=16-%base else return 1;', 'E24'),
        ('if flag==0 {' + guarded + '}', 'E24'),
        ('if flag==0 {' + guarded + '} else {guard 16-base>=n else return 1;}', 'OK'),
        ('if flag==0 {' + guarded + '} else {guard n<=17-base else return 1;}', 'E24'),
        ('if flag==0 {' + guarded + '} else {guard base<=16-n else return 1;}', 'OK'),
        ('if flag==0 {return 1;} else {' + guarded + '}', 'OK'),
        ('if flag==0 {let size=n;guard size<=16-base else return 1;} let size=m;', 'E24'),
    ]:
        yield BASE.replace(GUARDS, limits + check), want
    yield BASE.replace(GUARDS, limits + guarded).replace('0..n', '0..m').replace('i<=n', 'i<=m'), 'E24'
    yield BASE.replace(GUARDS, limits + guarded).replace('base+i', 'm+i'), 'E24'
    yield BASE.replace(GUARDS, limits + guarded).replace('base+i', 'base+n'), 'E24'
    yield (
        BASE.replace(GUARDS, limits + 'let mut size=n;guard size<=16-base else return 1;size=m;')
        .replace('0..n', '0..size')
        .replace('i<=n', 'i<=size'),
        'E24',
    )
    yield (
        BASE.replace(
            GUARDS, limits + 'let mut offset=base;guard n<=16-offset else return 1;offset=m;'
        ).replace('base+i', 'offset+i'),
        'E16',
    )
    yield BASE.replace(LOOP, LOOP + 'for i in 0..16 invariant [i<=16] {let p=base+i;dst[p]=1;}'), 'E24'
    yield BASE.replace(LOOP, LOOP + 'let i:u32=16;let p=base+i;dst[p]=1;'), 'E24'
    yield BASE.replace('dst[at]=m;', 'if flag==0 {dst[at]=m;}else{dst[at]=flag;}'), 'OK'
    yield BASE.replace('dst[at]=m;', 'for j in 0..2 invariant [j<=2] {let p=base+i;dst[p]=m;}'), 'OK'
    yield BASE.replace('dst[at]=m;', 'for j in 0..16 invariant [j<=16] {let p=base+j;dst[p]=m;}'), 'E24'
    for ty, limit in [('u32', 4294967295), ('u64', 18446744073709551615)]:
        plus = (
            f'proc end(base:{ty},n:{ty})->{ty} uses[]{{guard n<={limit}-base else return 0;return base+n;}}'
        )
        yield plus, 'OK'
        yield plus.replace('base+n', 'n+base'), 'OK'
        yield plus.replace('base+n', 'base+n+1'), 'E16'
        yield plus.replace('base+n', 'base+n+1').replace('n<=', 'n<'), 'OK'
        yield plus.replace('n<=', 'n>'), 'E16'
        yield plus.replace('n<=', 'n!='), 'E16'
    sample = """proc sample(b:u32,d:view<u32,16>,s:signal<u32>)->u32 uses[read(d),acquire(s)]{
        guard b<=16 else return 1;let n=acquire(s); guard n<16-b else return 1;
        return d[b+n];
    }"""
    yield sample, 'OK'
    yield (
        sample.replace('return d[b+n];', 'let m=acquire(s);guard m<16 else return 1;return d[b+m];'),
        'E24',
    )


class Extents(unittest.TestCase):
    def test_exact_width_of_the_derived_sum(self):
        # Compare against a mathematical sum with one additional bit.
        # The capacity ranges over all words, including 0 and the maximum.
        for w in (32, 64):
            def widen(key):
                return f'((_ zero_extend 1) {key})'

            sum_end = f'(bvadd {widen("base")} {widen("n")})'
            element = f'(bvadd {widen("base")} {widen("i")})'
            hi = widen('cap')
            query = [
                '(set-logic QF_BV)',
                f'(set-option :timeout {solver.TIMEOUT_MS})',
                *(f'(declare-const {x} (_ BitVec {w}))' for x in ('base','n','cap','i')),
                '(assert (bvule base cap))',
                '(define-fun space () (_ BitVec '+str(w)+') (bvsub cap base))',
                f'(define-fun claim0 () Bool (=> (bvule n space) (bvule {sum_end} {hi})))',
                f'(define-fun claim1 () Bool (=> (bvult n space) (bvult {sum_end} {hi})))',
                f'(define-fun claim2 () Bool (=> (and (bvule n space) (bvult i n)) (bvult {element} {hi})))',
                f'(define-fun claim3 () Bool (=> (and (bvult n space) (bvult i n)) (bvult (bvadd {element} (_ bv1 {w+1})) {hi})))',
            ]
            # These are standalone bit-vector lemmas, including a 65-bit
            # sum. Use the existing QF_BV tactic from the outset. Keep the
            # original four implications and the normal timeout unchanged.
            words = ['cap', 'base', 'n', 'i']
            self.assertIsNone(solver.solve('\n'.join(query)+'\n',4,words,mode='simplify'))

            # A second extra word is not justified by n < cap - base.
            # Check the model with unbounded Python integers.
            bad = query[-1].replace('claim3', 'claim0').replace(f'(_ bv1 {w+1})', f'(_ bv2 {w+1})')
            self.assertNotEqual(bad.replace('claim0', 'claim3'), query[-1])
            trial = '\n'.join([*query[:-4], bad]) + '\n'
            failed, witness = solver.solve(trial,1,words,mode='simplify')
            self.assertEqual(failed, 0)
            cap, base, n, i = (witness[k] for k in words)
            self.assertLess(i, n)
            self.assertLess(n, cap - base)
            self.assertLess(base + i + 1, cap)
            self.assertGreaterEqual(base + i + 2, cap)

    def test_decisions(self):
        for text, expected in cases():
            with self.subTest(text=text):
                try:
                    compile_source(text)
                except AidError as ex:
                    self.assertEqual(ex.code, expected, str(ex))
                else:
                    self.assertEqual(expected, 'OK')

    def test_all_offsets_lengths_and_untouched_neighbours(self):
        module = compile_source(STRONG)
        cells = list(range(16))
        for base in [*range(19), 2**32 - 1]:
            for n in [*range(19), 2**32 - 1]:
                got = run(module, 'paint', [cells.copy(), base, n, 91, 23])
                ok = base + n <= 16
                self.assertEqual(got['result'], int(not ok))
                expected = cells[:]
                if ok:
                    expected[base : base + n] = [91] * n
                self.assertEqual(got['objects']['dst'], expected)
                self.assertEqual(len([s for s in got['events'] if s[0] == 'store']), n if ok else 0)

    def test_cfg_mutations_do_not_reuse_the_source_bound(self):
        source = BASE.replace(GUARDS, 'guard m<=16 else return 1;guard n<=16 else return 1;' + GUARDS)
        module = compile_source(source)
        graph = module.graphs['paint']
        for op in ('capacity', 'wrong-base', 'wrong-length', 'modular', 'shift', 'wrong-index'):
            blocks = []
            edits = 0
            for block in graph.blocks:
                code = []
                for inst in block.instructions:
                    if isinstance(inst, Compute):
                        if inst.op == '-' and op in ('capacity', 'wrong-base', 'modular'):
                            upper, base = inst.args
                            inst = replace(
                                inst,
                                op='-%' if op == 'modular' else '-',
                                args=(
                                    Ref(17, 32) if op == 'capacity' else upper,
                                    Ref('p3', 32) if op == 'wrong-base' else base,
                                ),
                            )
                            edits += 1
                        if inst.op == 'bind' and inst.args == (Ref('p2', 32),) and op == 'wrong-length':
                            inst = replace(inst, args=(Ref('p3', 32),))
                            edits += 1
                        if inst.op == '+' and op == 'shift':
                            inst = replace(inst, args=(Ref('p3', 32), inst.args[1]))
                            edits += 1
                    if isinstance(inst, Store) and op == 'wrong-index':
                        inst = replace(inst, row=Ref('p3', 32))
                        edits += 1
                    code.append(inst)
                blocks.append(replace(block, instructions=tuple(code)))
            self.assertEqual(edits, 1)
            with self.subTest(op=op), self.assertRaises(InvalidGraph):
                verify_graph(module.procs['paint'], replace(graph, blocks=tuple(blocks)), module.target)
