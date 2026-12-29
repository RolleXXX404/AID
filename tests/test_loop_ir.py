"""Preserve finite proofs while choosing a different executable loop shape."""

from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from io import StringIO
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from abi import describe, interface
from aidllvm import emit_bundle
from bundle import build, generate
from check import compile_source, compile_with_proofs
from flowcheck import InvalidGraph
from incremental import ObjectSession, batch
from loopir import POLICIES, Selection
from model import run
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / 'examples/systems'
UPDATE = (EXAMPLES / 'loop_policy.aid').read_text(encoding='ascii')
COPY = (EXAMPLES / 'loops.aid').read_text(encoding='ascii')
SIMD = (EXAMPLES / 'simd.aid').read_text(encoding='ascii')
RETRY = (EXAMPLES / 'retry.aid').read_text(encoding='ascii')
SAMPLE = (ROOT / 'verification/sample.aid').read_text(encoding='ascii')
ARRAYS = (ROOT / 'verification/loops/arrays.aid').read_text(encoding='ascii')
PROTOCOL = (ROOT / 'verification/loops/protocol.aid').read_text(encoding='ascii')
MIXED = """proc work(a:edit view<u32,32>,x:u32)->u32 uses[read(a),write(a)]{
    for i in 0..4 { store a[i]=x; }
    for i in 4..31 { store a[i]=x+%i; }
    return a[24];
}"""
CHAIN = """proc f(n:u32)->u32 uses []{
    let mut x=n;
    for i in 0..32 {x=(x*%5)^i;}
    return x;
}"""
GUARDS = """proc guarded(n:u32)->u32 uses[]{
    guard n>=1 else return 9;
    guard n<=64 else return 9;
    guard (n & (n-1))==0 else return 9;
    let mut a:u32=0;
    for i in 0..n limit 64 {a+%=i;}
    return a;
}"""


def generate_loop(source, mode, *, level=2, target='aarch64', **kwargs):
    m = compile_source(source, target, loops=mode)
    return generate(m, source.encode(), level, target != 'wasm32', **kwargs)


def body(ir, name):
    return ir.split('@' + name + '(', 1)[1].split('\n}', 1)[0]


class LoopLowering(unittest.TestCase):
    def test_partial_unroll_and_exact_tail(self):
        for mode, step, tail in [('keep', 1, 0), ('2', 2, 1), ('4', 4, 3), ('8', 8, 7)]:
            with self.subTest(mode=mode):
                m = compile_source(UPDATE, loops=mode)
                files, report = generate(m, UPDATE.encode(), 0, True, require_loop=['update31'])
                raw = files['raw.ll'].decode()
                self.assertEqual(raw, m.ir)
                self.assertIn(f'add i64 %lb1.i, {step}', raw)
                self.assertIn(f'icmp ult i64 %lb1.next, {32 - tail}', raw)
                self.assertIn('phi i64 [ 1, %entry ]', raw)
                self.assertEqual(raw.count('store i32'), step + tail)
                self.assertEqual(raw.count('load i32'), step + tail)
                self.assertNotIn('alloca', raw)
                self.assertEqual(raw.count('!llvm.loop !'), 1)
                self.assertEqual(report['loops']['backedges']['target'], {'update31': 1})
                [record] = report['loops']['decisions']
                self.assertEqual((record['factor'], record['tail']), (step, tail))
                self.assertIn('loopir.py', report['compiler_sha256'])
                self.assertIn('!"llvm.loop.unroll.disable"', raw)

    def test_default_and_short_loop_compatibility(self):
        ref = compile_source(SIMD)
        self.assertEqual(ref.ir, ref.llvm_ir(loops='expand'))
        self.assertEqual(ref.ir, ref.llvm_ir(loops='auto'))
        normal, report = generate(ref, SIMD.encode(), 2, True)
        self.assertNotIn('loops', report)
        self.assertNotIn('loopir.py', report['compiler_sha256'])
        selected, _ = generate(ref, SIMD.encode(), 2, True, loops='auto')
        for key in ('raw.ll', 'target.ll', 'module.o', 'module.s', 'abi.json', 'flow.txt'):
            self.assertEqual(normal[key], selected[key])
        self.assertIn('!llvm.loop', ref.llvm_ir(loops='keep'))
        self.assertEqual(ref.llvm_ir(loops='16'), ref.ir)

    def test_x86_uses_no_runtime_disambiguation_in_update31(self):
        module = compile_source(UPDATE, 'x86_64', loops='keep')
        for simd in (None, 'sse2', 'avx2'):
            raw = module.llvm_ir(simd=bool(simd))
            self.assertEqual('llvm.loop.vectorize.enable' in raw, simd is None)
            for level in (2, 3):
                products = emit_bundle(raw, 'x86_64', level, simd=simd)
                self.assertNotIn(b'ptrtoint', products['ir'])
                self.assertNotIn(b'diff.check', products['ir'])
                self.assertEqual(b' x i32>' in products['ir'], simd is not None)

    def test_auto_leaves_room_for_wide_vectorizers_and_checks_actual_edges(self):
        src = 'proc sum64(' + ARRAYS.split('proc sum64(', 1)[1].split('// Nested', 1)[0]
        for target, profile in (('x86_64', 'avx2'), ('wasm32', 'simd128')):
            with self.subTest(target=target):
                _, report = generate_loop(src, 'auto', target=target, simd=profile, require_loop=['sum64'])
                [choice] = report['loops']['decisions']
                self.assertEqual((choice['factor'], choice['reason']), (1, 'vectorizer'))
                # This explicit 16-way group can be consumed by LLVM's vectorizer.
                # The gate must follow actual LLVM output even on a different patch release.
                _, info = generate_loop(src, '16', target=target, simd=profile)
                self.assertEqual(info['loops']['backedges']['raw']['sum64'], 1)
                if not info['loops']['backedges']['target']['sum64']:
                    with self.assertRaisesRegex(ValueError, 'raw 1, target 0'):
                        generate_loop(src, '16', target=target, simd=profile, require_loop=['sum64'])

    def test_auto_budgets_body_copies_and_never_uses_an_extra_iteration(self):
        from loopir import decision
        from syntax import LoopSite

        for n in range(257):
            for kind in ('fixed', 'dynamic', 'retry'):
                for simd in (False, True):
                    grouped, reason = decision(
                        LoopSite(0, n, kind == 'dynamic', None), kind, 'auto', simd, 'aarch64', True
                    )
                    self.assertIn(grouped, (0, 1, 2, 4, 8, 16))
                    if n <= (16 if kind == 'fixed' else 4):
                        self.assertEqual(grouped, 0)
                    else:
                        self.assertGreater(grouped, 0)
                    if grouped > 1:
                        self.assertEqual(reason, 'bounded-group')
                        self.assertLessEqual(3 * (grouped + (1 if kind == 'dynamic' else n % grouped)), n)

    def test_staged_field_keeps_its_old_value_on_nested_retry_and_early_finish(self):
        text = """proc report(q:slot<u32,1>,s:signal<u32>,seed:u32)->u32
            uses[publish(q) on 0,acquire(s)]
            ensures[published(q),q[0]==seed,reads(s)>=1,reads(s)<=11]{
            let mut t=seed;
            stage q[0]=t;
            do limit 11 {t=acquire(s);if t==2{publish q->0;}} when t==1 exhausted publish q->0;
            publish q->0;}"""
        files, _ = generate_loop(text, '4', level=0)
        raw = files['raw.ll'].decode()
        self.assertEqual(raw.count('load atomic'), 7)
        self.assertEqual(raw.count('store i32 %p2, ptr'), 9)
        self.assertEqual(raw.count('store atomic'), 9)

    def test_decisions_per_keyword_and_selector_errors(self):
        selected = Selection.parse('keep', ['2:5=expand', '3:5=4'])
        m = compile_source(MIXED, loops=selected)
        self.assertEqual(compile_source(MIXED).llvm_ir(loops=selected), m.ir)
        _, info = generate(m, MIXED.encode(), 2, True, require_loop=['work'])
        a, b = info['loops']['decisions']
        self.assertEqual(
            (a['strategy'], b['strategy'], b['factor'], b['tail']), ('expanded', 'partial', 4, 3)
        )
        self.assertEqual(m.ir.count('store i32'), 4 + 4 + 3)
        self.assertEqual(m.ir.count('!llvm.loop !'), 1)
        for items in (
            ['1:1=keep'],
            ['3:7=2'],
            ['2:5=0'],
            ['2:5=keep', '2:5=4'],
            ['0:1=4'],
            ['1:=4'],
            ['01:2=keep'],
            ['2:5=3'],
            ['2:5=host'],
            ['2:5=-1'],
        ):
            with self.subTest(items=items), self.assertRaises(ValueError):
                compile_source(MIXED, loops=Selection.parse('auto', items))
        for bad in (None, 0, False, [], 2, '3', 'always', 'off'):
            with self.assertRaises(ValueError):
                compile_source(MIXED, loops=bad)

    def test_zero_one_and_terminal_body(self):
        for n in (0, 1):
            m = compile_source(CHAIN.replace('0..32', f'0..{n}'), loops='keep')
            self.assertEqual(m.ir, m.llvm_ir(loops='expand'))
            self.assertNotIn('!llvm.loop', m.ir)
        terminal = 'proc f(n:u32)->u32 uses[]{for i in 0..n limit 10{return i;}else return 9;return 12;}'
        files, rep = generate_loop(terminal, 'keep')
        self.assertEqual(rep['loops']['decisions'][0]['reason'], 'terminal-body')
        self.assertNotIn(b'!llvm.loop', files['raw.ll'])
        with self.assertRaisesRegex(AidError, 'E13'):
            compile_source(CHAIN.replace('0..32', '0..0').replace('x*%5', 'missing*%5'), loops='keep')

    def test_dynamic_bound_and_nonzero_start(self):
        m = compile_source(ARRAYS, loops='keep')
        prefix = body(m.ir, 'prefix64')
        self.assertIn('icmp ule i64 %p1, 64', prefix)
        self.assertIn('phi i64 [ 3,', prefix)
        self.assertIn('icmp ult i64', prefix)
        self.assertNotIn('trunc i64', prefix)
        for n in (0, 1, 3, 4, 32, 63, 64, 65, 2**32 + 7, 2**64 - 1):
            data = list(range(64))
            result = run(m, 'prefix64', [data, n])
            self.assertEqual(result['result'], sum(data[3:n]) if n <= 64 else 99)
            self.assertEqual(len(result['events']), max(0, n - 3) if n <= 64 else 0)
        high = body(m.ir, 'high_indices')
        self.assertNotIn('trunc', high)
        self.assertIn('18446744073709551615', high)
        self.assertIn('18446744073709551598', high)
        nested = body(m.ir, 'nested')
        self.assertEqual(nested.count('!llvm.loop !'), 2)
        self.assertEqual(nested.count('trunc i64'), 2)
        self.assertGreater(nested.count('phi i32'), 3)

    def test_fixed_index_contexts_and_unrolled_stage(self):
        _, info = generate_loop(COPY, 'keep')
        self.assertEqual([x['reason'] for x in info['loops']['decisions']], ['keep', 'stage'])
        self.assertEqual(info['loops']['backedges']['raw'], {'sum_prefix': 1, 'copy_words': 0})
        bits = 'proc bitsum(n:u32)->u32 uses[]{let mut x:u32=0;for i in 0..9{x+%=bits(n,i,3);}return x;}'
        files, info = generate_loop(bits, 'keep')
        self.assertNotIn(b'!llvm.loop', files['raw.ll'])
        self.assertEqual(info['loops']['decisions'][0]['reason'], 'static-index')
        _, info = generate_loop(ARRAYS, 'keep')
        triangle = [r for r in info['loops']['decisions'] if r['symbol'] == 'triangle']
        self.assertEqual(triangle[0]['reason'], 'static-index')
        self.assertEqual([r['maximum'] for r in triangle[1:]], list(range(1, 10)))
        self.assertEqual(info['loops']['backedges']['raw']['triangle'], 8)

    def test_proof_memory_and_call_budget_unchanged(self):
        for source in (UPDATE, RETRY, COPY):
            m, p = compile_with_proofs(source)
            compact, q = compile_with_proofs(source, loops='keep')
            self.assertEqual(m.graphs, compact.graphs)
            self.assertEqual([x.query for x in p], [x.query for x in q])
            self.assertEqual(describe(m), describe(compact))
            for style in ('c', 'rust'):
                self.assertEqual(interface(m, style), interface(compact, style))
            self.assertEqual(compact.llvm_ir(loops='expand'), m.ir)
        calls = """fn take(x:u32)->u32 requires[x<32]=x;
        proc work()->u32 uses[]{let mut x:u32=0;for i in 0..32{x+%=take(i);}return x;}"""
        m = compile_source(calls, loops='keep')
        self.assertEqual(m.ir.count('call i32 @aid.fn.take'), 1)
        self.assertEqual(m.llvm_ir(loops='expand').count('call i32 @aid.fn.take'), 32)
        with self.assertRaisesRegex(AidError, 'E76'):
            compile_source(calls.replace('x<32', 'x<31'), loops='keep')

    def test_retry_normal_exhausted_and_early_publication(self):
        files, report = generate_loop(PROTOCOL, '4', level=2, require_loop=['sample256', 'poll_count'])
        raw = files['raw.ll'].decode()
        single = compile_source(PROTOCOL, loops='keep').ir
        self.assertEqual(body(single, 'sample256').count('load atomic'), 1)
        self.assertEqual(body(single, 'route').count('load atomic'), 2)
        self.assertEqual(body(raw, 'sample256').count('load atomic'), 4)
        self.assertIn('icmp ult i64 %lb1.next, 256', body(raw, 'sample256'))
        self.assertEqual(body(raw, 'poll_count').count('load atomic'), 1)
        self.assertEqual(body(raw, 'route').count('load atomic'), 6)
        self.assertEqual(body(raw, 'snapshot').count('store i32 %p1, ptr'), 8)
        self.assertNotIn('store i32 %lb', body(raw, 'snapshot'))
        self.assertEqual(body(raw, 'inspect').count('load volatile i32'), 4)
        self.assertEqual(report['loops']['backedges']['target']['sample256'], 1)
        self.assertEqual(len(report['proofs']), 3)
        for key in ('@before', '@observed', '@reads', 'alloca'):
            self.assertNotIn(key, raw)
        self.assertNotIn(b'@observed', files['target.ll'])

    def test_dynamic_groups_and_scalar_cleanup(self):
        module = compile_source(ARRAYS, loops='4')
        for factor in (2, 4, 8, 16):
            prefix = body(module.llvm_ir(loops=str(factor)), 'prefix64')
            self.assertEqual(prefix.count('load i32'), factor + 1)
            self.assertEqual(prefix.count('!llvm.loop !'), 2)
            self.assertIn('select i1', prefix)
            self.assertNotIn('trunc i64', prefix)
        _, info = generate_loop(ARRAYS, '4')
        self.assertEqual(info['loops']['backedges']['raw']['prefix64'], 2)
        row = next(r for r in info['loops']['decisions'] if r['symbol'] == 'prefix64')
        self.assertTrue(row['cleanup'])
        self.assertIsNone(row['tail'])

    def test_retry_group_keeps_normal_and_exhausted_versions(self):
        text = SAMPLE.replace('limit 4', 'limit 11').replace('exhausted return 7;', 'exhausted return x;')
        raw = compile_source(text, loops='4').ir
        self.assertEqual(raw.count('load atomic'), 7)
        self.assertEqual(raw.count('icmp ugt i32'), 7)
        self.assertIn('icmp ult i64 %lb1.next, 8', raw)
        merge = next(line for line in raw.splitlines() if ' = phi i32 ' in line and line.count('[') == 7)
        self.assertEqual(merge.count('%b'), 7)
        emit_bundle(raw, 'aarch64', 0)

    def test_protected_capture_and_retry_facts(self):
        module = compile_source(SAMPLE, loops='keep')
        self.assertEqual(module.ir.count('load atomic'), 1)
        self.assertEqual(module.llvm_ir(loops='expand').count('load atomic'), 4)
        for signals, result in [([6], 7), ([7, 7, 0], 1), ([9] * 4, 7)]:
            r = run(module, 'sample', [{'reads': signals}])
            self.assertEqual((len(r['events']), r['result']), (len(signals), result))
        with self.assertRaisesRegex(AidError, 'E16'):
            compile_source(SAMPLE.replace('return x + 1;', 'return acquire(s) + 1;'), loops='auto')

    def test_reject_bad_templates_and_late_errors_before_llvm(self):
        for src, code in [
            (UPDATE.replace('1..32', '1..33'), 'E24'),
            (UPDATE.replace('out[30] ==', 'out[30] !='), 'E72'),
            (RETRY.replace('current == 0', 'current != 0'), 'E72'),
            (COPY.replace('0..WORDS {', '1..WORDS {'), 'E32'),
            (COPY.replace('= src[i];', '= src[0];'), 'E38'),
            (CHAIN.replace('0..32', '0..257'), 'E80'),
            (CHAIN.replace('(x*%5)^i', 'x+i'), 'E16'),
            (CHAIN.replace('(x*%5)^i', 'x << i').replace('0..32', '0..33'), 'E15'),
        ]:
            with self.subTest(code=code), patch('bundle.emit_bundle') as llvm:
                with self.assertRaises(AidError) as err:
                    generate_loop(src, 'keep')
                self.assertEqual(err.exception.code, code)
                llvm.assert_not_called()

    def test_layout_is_bound_to_the_rechecked_graph(self):
        m = compile_source(MIXED, loops='keep')
        layout = m._input.layouts['work']
        with self.assertRaises(TypeError):
            layout.literals[1] = 'bad'
        with self.assertRaises(TypeError):
            layout.before[1] = None
        with patch('lower.verify_graph', wraps=__import__('flowcheck').verify_graph) as replay:
            with patch('check.Checker.function', side_effect=AssertionError('unexpected source replay')):
                _ = m.ir
            self.assertEqual(replay.call_count, 1)
        with ThreadPoolExecutor(4) as pool:
            self.assertEqual(len(set(pool.map(lambda _: m.ir, range(8)))), 1)
        m.graphs['work'] = replace(m.graphs['work'])
        with self.assertRaisesRegex(InvalidGraph, 'changed'):
            m.llvm_ir(loops='4')
        with self.assertRaisesRegex(ValueError, 'changed'):
            generate(m, MIXED.encode(), 2, True)
        changed = compile_source(MIXED, loops='keep')
        p = changed.procs['work']
        original = p.body[0]
        wrong = replace(original, loop=replace(original.loop, start=1, stop=5))
        changed.procs['work'] = replace(p, body=(wrong, *p.body[1:]))
        with self.assertRaisesRegex(InvalidGraph, 'changed'):
            _ = changed.ir
        with self.assertRaisesRegex(ValueError, 'changed'):
            generate(changed, MIXED.encode(), 2, True)

    def test_prefix_fusion_and_namespace_positions(self):
        for fuse in (False, True):
            source = 'module util { pub ' + GUARDS + ' }'
            m = compile_source(source, loops='keep', fuse_guards=fuse)
            files, rep = generate(m, source.encode(), 2, True)
            self.assertEqual(len(rep['guard_fusions']), int(fuse))
            self.assertIn(b'!llvm.loop', files['raw.ll'])
            self.assertEqual(rep['loops']['decisions'][0]['symbol'], m.resolve('util::guarded'))

    def test_real_cfg_and_rejected_loop_gate(self):
        constant = 'proc f()->u32 uses[]{let mut x:u32=0;for i in 0..64{x+=1;}return x;}'
        files, rep = generate_loop(constant, 'keep')
        self.assertEqual(rep['loops']['backedges'], {'raw': {'f': 1}, 'target': {'f': 0}})
        self.assertNotIn(b'!llvm.loop', files['target.ll'])
        with tempfile.TemporaryDirectory() as work:
            for src, mode, required in [
                (constant, 'keep', ['f']),
                (COPY, 'keep', ['copy_words']),
                (UPDATE, 'expand', ['update31']),
                (UPDATE, 'auto', ['absent']),
            ]:
                dst = Path(work) / 'denied'
                m = compile_source(src, loops=mode)
                with self.assertRaisesRegex(ValueError, 'loop|procedure'):
                    build(m, src.encode(), dst, 2, True, require_loop=required)
                self.assertFalse(dst.exists())
        with self.assertRaisesRegex(ValueError, 'reviewed'):
            generate(compile_source(UPDATE, loops='keep'), UPDATE.encode(), 2, True, reviewed=True)
        counts = {}
        emit_bundle('define i32 @f(){ret i32 1\n dead: br label %dead}', 'aarch64', 0, loop_counts=counts)
        self.assertEqual(counts, {'raw': {'f': 0}, 'target': {'f': 0}})

    def test_cache_and_batch_recheck_each_program(self):
        cache = ObjectSession()
        for mode in POLICIES:
            first = cache.compile(CHAIN, loops=mode)
            self.assertFalse(first.reused)
            self.assertTrue(cache.compile(CHAIN, loops=mode).reused)
        valid = cache.compile(UPDATE, loops='4')
        with self.assertRaisesRegex(AidError, 'E72'):
            cache.compile(UPDATE.replace('result == 31', 'result == 32'), loops='4')
        self.assertEqual(cache.compile(UPDATE, loops='4').data, valid.data)
        output = StringIO()
        self.assertEqual(
            batch([json.dumps(CHAIN).encode()] * 2, output, 'aarch64', 2, True, loops='keep'), 0
        )
        a, b = map(json.loads, output.getvalue().splitlines())
        self.assertEqual((a['loops'], a['reused'], b['reused']), ('keep', False, True))

    def test_cli_profiles_and_overrides(self):
        def cli(*args):
            return subprocess.run(
                [sys.executable, '-B', ROOT / 'aidc.py', *args], capture_output=True, timeout=60
            )

        src = EXAMPLES / 'simd.aid'
        ref = compile_source(SIMD, loops=Selection.parse('keep', ['15:5=4', '34:5=expand'])).ir
        self.assertEqual(
            cli('raw', src, '--loops', 'keep', '--loop-at=15:5=4', '--loop-at', '34:5=expand').stdout,
            ref.encode(),
        )
        for args in (
            ['check', '--loops', 'keep'],
            ['raw', '--loops', '3'],
            ['raw', '--loop-at', '14:1=4'],
            ['build', '--loops', 'auto', '--reviewed'],
            ['raw', '--require-loop', 'mix8'],
        ):
            invalid = cli(*args, src)
            self.assertNotEqual(invalid.returncode, 0)
            self.assertNotIn(b'Traceback', invalid.stderr)
        with tempfile.TemporaryDirectory() as work:
            dst = Path(work) / 'b'
            result = cli('build', src, '--loops', 'keep', '--require-loop', 'mix8', '--closed', '-o', dst)
            self.assertEqual(result.returncode, 0, result.stderr)
            obj = dst.parent / 'standalone.o'
            cli('obj', src, '--loops=keep', '--closed', '-o', obj).check_returncode()
            self.assertEqual(obj.read_bytes(), (dst / 'module.o').read_bytes())
