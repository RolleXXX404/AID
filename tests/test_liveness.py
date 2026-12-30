"""Cross-check SSA fact retention against an unpruned verifier on the same CFG."""

from dataclasses import replace
from unittest import TestCase
from unittest.mock import patch

from check import compile_source
from flow import Block, Graph, Jump
from flowcheck import InvalidGraph, Verifier, verify_graph


def retry(limit):
    return (
        'proc f(s:signal<u32>)->u32 uses[acquire(s)]{let mut x:u32=0;'
        f'do{{x=acquire(s);}}when x>6 limit {limit} exhausted return 7;return x+1;}}'
    )


def diamonds(limit):
    return (
        f'proc f(x:u32)->u32 uses[]{{let mut y:u32=0;for i in 0..{limit}{{if x==i {{y+%=1;}} }}return y;}}'
    )


def peak_entries(module):
    """Count retained scalar intervals on pending edges, independently of timing."""
    original = Verifier.edge
    peak = 0

    def track(checker, label, frame, *, jump=False):
        nonlocal peak
        original(checker, label, frame, jump=jump)
        total = sum(len(f.scalars) for edges in checker.incoming.values() for f in edges.values())
        peak = max(peak, total)

    with patch.object(Verifier, 'edge', track):
        verify_graph(module.procs['f'], module.graphs['f'], module.target)
    return peak


class LivenessTests(TestCase):
    def test_inductive_header_retains_only_the_outer_bindings_at_exit(self):
        source = """proc f(n:u32)->u32 uses[] ensures[n<=65536=>result==n] {
            let mut x:u32=0;
            for i in 0..n limit 65536 invariant[x==i] {
                let temporary=i;
                x=temporary+1;
            } else return 0;
            return x;
        }"""
        module=compile_source(source)
        ir=module.ir
        pruned=peak_entries(module)
        with patch('flowcheck.last_scalar_uses', return_value=None):
            self.assertLess(pruned,peak_entries(module))
            self.assertEqual(ir,module.ir)

    def test_scaling_and_identical_ir(self):
        for limit in (16, 64, 256):
            for source, bound in ((retry(limit), limit + 1), (diamonds(limit), 5)):
                with self.subTest(source=source):
                    module = compile_source(source)
                    actual = peak_entries(module)
                    ir = module.ir
                    with patch('flowcheck.last_scalar_uses', return_value=None):
                        full = peak_entries(module)
                        self.assertEqual(module.ir, ir)
                    self.assertLessEqual(actual, bound)
                    self.assertLess(actual, full)

    def test_predicate_dependencies_cross_block_boundaries(self):
        for mask in ('x & 1', 'bits(x,2,1)'):
            source = f'proc f(x:u32)->u32 uses[]{{guard ({mask})==0 else return 0;return 1;}}'
            module = compile_source(source)
            entry, *rest = module.graphs['f'].blocks
            bits, test = entry.instructions
            # The branch still needs the comparison and its masked operand
            # even though no instruction on either outgoing path reads x.
            module.graphs['f'] = Graph(
                (
                    Block('entry', (bits,), Jump(test.token, 'b10')),
                    Block('b10', (test,), Jump(test.token, 'b11')),
                    Block('b11', (), entry.end),
                    *rest,
                )
            )
            ir = module.ir
            with patch('flowcheck.last_scalar_uses', return_value=None):
                self.assertEqual(module.ir, ir)

    def test_cell_facts_are_not_last_uses_of_a_temporary(self):
        source = (
            'proc f(h:loan view<u32,1>,a:view<u32,4>,x:u32)->u32 uses[read(h),read(a)]{'
            'guard h[0]<4 else return 0; if x==0 {} else {} return a[h[0]];}'
        )
        module = compile_source(source)
        ir = module.ir
        self.assertEqual(ir.count('load i32'), 3)
        with patch('flowcheck.last_scalar_uses', return_value=None):
            self.assertEqual(module.ir, ir)

    def test_retired_name_is_still_defined(self):
        module = compile_source('proc f(x:u32)->u32 uses[]{if x==0 {}else{}return x;}')
        entry, left, right, join = module.graphs['f'].blocks
        module.graphs['f'] = Graph((entry, left, right, replace(join, instructions=entry.instructions)))
        with self.assertRaisesRegex(InvalidGraph, 'duplicate or invalid scalar'):
            _ = module.ir
