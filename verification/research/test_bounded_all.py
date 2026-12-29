"""Independent, optional checks of the P2 design. No compiler grammar extension."""

from dataclasses import replace
import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from check import compile_source
from postcheck import Obligations, Value, both
from syntax import AidError
from verification.research.bounded_all import (
    Rule,
    MODES,
    conjunction,
    expand,
    obligations,
    solve,
    specimen,
    smt,
)


def decide(text, rule, mode='suffix'):
    module = compile_source(text)
    return solve(obligations(module, next(iter(module.exports)), [rule], mode))


def sparse(width, n):
    steps = ''.join(f'if bits(flags,{i},1)==1 {{let x=acquire(s);}}' for i in range(n))
    return (
        f'proc f(s:signal<u{width}>,flags:u32)->u32 uses[acquire(s)] '
        f'ensures [reads(s)<={n}]{{{steps}return 0;}}'
    )


def equivalence(width, n, rule, mode):
    """Compare arbitrary executed subsets and arbitrary values, including holes."""
    module = compile_source(sparse(width, n))
    proof = Obligations(module.procs['f'], module.graphs['f'])
    left = conjunction(expand(proof, rule, 'indices'))
    right = conjunction(expand(proof, rule, mode))
    same = both(f'(= {left.valid} {right.valid})', f'(=> {left.valid} (= {left.term} {right.term}))')
    proof.claim(proof.count, Value(same, 1))
    proof.count += 1
    return solve(proof)


class BoundedAllTests(unittest.TestCase):
    def test_equivalent_on_arbitrary_subsets(self):
        for w in (32, 64):
            for mode in ('sites', 'suffix'):
                for rule in (
                    Rule('s', 6, 'v>6'),
                    Rule('s', 6, 'v==0 || v-1>=i', lo=1),
                    Rule('s', 6, 'v-1>i', guarded=False),
                    Rule('s', 6, 'i<v', drop_last=False),
                ):
                    with self.subTest(width=w, mode=mode, rule=rule):
                        self.assertEqual(equivalence(w, 6, rule, mode)['status'], 'proved')

    def test_empty_and_underflow(self):
        empty = 'proc f(s:signal<u32>)->u32 uses[]{return 0;}'
        for mode in MODES:
            rule = Rule('s', 4, 'v-1==0')
            self.assertEqual(decide(empty, rule, mode)['status'], 'proved')
            self.assertEqual(decide(empty, replace(rule, guarded=False), mode)['cause'], 'undefined')
            self.assertEqual(
                decide(empty, replace(rule, drop_last=False, guarded=False), mode)['status'], 'proved'
            )
            self.assertEqual(decide(specimen(1), rule, mode)['status'], 'proved')
        with self.assertRaises((ValueError, AidError)):
            decide(empty, Rule('s', 2, 'v'))
        with self.assertRaises(ValueError):
            decide(empty, Rule('s', 257, 'v>6'))
        with self.assertRaises(ValueError):
            decide(empty, Rule('s', 2, 'acquire(s)>6'))

    def test_selected_elements_and_lazy_operators(self):
        src = 'proc f(s:signal<u32>)->u32 uses[acquire(s)]{let x=acquire(s);let y=acquire(s);return acquire(s);}'
        for mode in MODES:
            self.assertEqual(decide(src, Rule('s', 3, 'v==0 || v-1<v'), mode)['status'], 'proved')
            self.assertEqual(decide(src, Rule('s', 3, 'v>0 => v-1<v'), mode)['status'], 'proved')
            self.assertEqual(decide(src, Rule('s', 3, '!(v>0 && v-1>=v)'), mode)['status'], 'proved')
            self.assertEqual(decide(src, Rule('s', 3, 'v-1<v'), mode)['cause'], 'undefined')
            self.assertEqual(decide(src, Rule('s', 3, 'i<2'), mode)['status'], 'proved')
            self.assertEqual(decide(src, Rule('s', 3, 'i<2', drop_last=False), mode)['cause'], 'false')
            self.assertEqual(decide(src, Rule('s', 3, 'i==1', lo=1), mode)['status'], 'proved')
            self.assertEqual(decide(src, Rule('s', 2, 'v==v'), mode)['cause'], 'false')
        # A false first element prevents undefined arithmetic at the next.
        for mode in ('indices', 'sites', 'suffix'):
            self.assertEqual(decide(src, Rule('s', 3, 'i>0 && i-2==0'), mode)['cause'], 'false')

    def test_predicate_does_not_follow_the_implementation(self):
        src = specimen(4)
        bad = src.replace('x>6', 'x>5')
        for mode in MODES:
            rule = Rule('s', 4, 'v>6')
            self.assertEqual(decide(src, rule, mode)['status'], 'proved')
            rejected = decide(bad, rule, mode)
            self.assertEqual(rejected['cause'], 'false')
            self.assertIn('6', [e['value'] for e in rejected['trace'][:-1]])

    def test_frame_gate_replaces_five_clauses_with_two_rules(self):
        src = (HERE / 'FrameGatePrefix.aid').read_text(encoding='ascii')
        old = (HERE.parent / 'lab/FrameGateHistory.aid').read_text(encoding='ascii')
        short, full = map(compile_source, (src, old))
        self.assertEqual(short.ir, full.ir)
        rules = [Rule(**e) for e in json.loads((HERE / 'framegate-rules.json').read_text())]
        self.assertEqual(len(short.procs['queue_frame'].ensures), 14)
        proof = obligations(short, 'queue_frame', rules, 'suffix')
        self.assertEqual(proof.count, 16)
        self.assertEqual(solve(proof)['status'], 'proved')
        self.assertNotRegex(smt(proof), r'\((forall|exists|Array)\b')

    def test_production_compiler_rejects_dynamic_all_bound(self):
        src = 'proc f(s:signal<u32>)->u32 uses[] ensures [all i in 0..reads(s) {i==i}]{return 0;}'
        with self.assertRaises(AidError):
            compile_source(src)


if __name__ == '__main__':
    unittest.main()
