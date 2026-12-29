"""Opt-in vector profiles must preserve the existing checked execution boundary."""

import base64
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
import aidllvm
from bundle import build, generate
from check import compile_source
from flowcheck import InvalidGraph
from incremental import ObjectSession, batch
from model import run
from objectinfo import ELF_HEADER, inspect_wasm
from simd import machine_evidence
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / 'examples/systems'
SOURCE = EXAMPLES / 'simd.aid'
PROGRAM = SOURCE.read_text(encoding='ascii')
SCALAR = 'proc id(x:u32)->u32 uses[]{return x;}'
MIXED = """
fn bump(x:u32)->u32 = x +% 1;
fn use_bump(x:u32)->u32 = bump(x) ^ 1;
proc local(x:u32)->u32 uses[]{return use_bump(x);}
proc dispatch(s:signal<u32>,d:edit view<u32,16>)->u32 uses[acquire(s),read(d),write(d)]{
    let v=use_bump(acquire(s));
    for i in 0..16 {store d[i]=d[i]^v;}
    return v;
}
proc commit(q:slot<u32,8>,v:u32)->u32 uses[publish(q) on 0]{
    for i in 0..8 { stage q[i]=i ^ v; }
    publish q -> 0;
}
proc inspect(q:receipt<u32,1>)->u32 uses[read(q),consume(q) on 0]{
    guard q[0] == 0 else {retain q->1;}
    consume q->0;
}"""
NS = 'module vec {pub ' + PROGRAM[: PROGRAM.index('// In-place')].strip() + '}'
PREFIX = """proc prefix(d:edit view<u32,16>)->u32 uses[read(d),write(d)]{
    let mut x:u32=0;
    for i in 0..16 {x+%=d[i];store d[i]=x;}
    return x;
}"""


class Profiles(unittest.TestCase):
    def test_explicit_and_target_local(self):
        for target, label in aidllvm.SIMD_DEFAULTS.items():
            base = aidllvm.TARGETS[target]
            self.assertIs(base, aidllvm.target_profile(target))
            selected = aidllvm.target_profile(target, 'auto')
            self.assertEqual(selected, aidllvm.target_profile(target, label))
            self.assertEqual(replace(selected, features=base.features), base)
            self.assertNotEqual(base, selected)
            for other, (owner, _) in aidllvm.SIMD_FEATURES.items():
                if owner != target:
                    with self.assertRaisesRegex(ValueError, 'requires'):
                        aidllvm.target_profile(target, other)
            self.assertIs(base, aidllvm.TARGETS[target])
        for bad in (True, False, 1, [], '', 'host', 'auto,+avx', 'avx512'):
            with self.assertRaises(ValueError):
                aidllvm.target_profile('x86_64', bad)

    def test_abi_may_change_features_only(self):
        for target in aidllvm.TARGETS:
            module = compile_source(PROGRAM, target)
            before, after = describe(module), describe(module, simd='auto')
            self.assertNotEqual(before['target'].pop('features'), after['target'].pop('features'))
            self.assertEqual(before, after)
            if target != 'wasm32':
                for style in ('c', 'rust'):
                    self.assertEqual(interface(module, style), interface(module, style, simd='auto'))
                a = aidllvm.emit(module.ir, target, 'obj')
                b = aidllvm.emit(module.llvm_ir(simd=True), target, 'obj', simd='auto')
                self.assertEqual(ELF_HEADER.unpack_from(a)[7], ELF_HEADER.unpack_from(b)[7])
                if target == 'riscv64':
                    self.assertEqual(ELF_HEADER.unpack_from(b)[7] & 6, 0)
                    self.assertIn(b'zve64x', b)
                    self.assertIn(b'zvl128b', b)
        self.assertIn(b'-neon', aidllvm.TARGETS['aarch64'].features)

    def test_alias_contract_does_not_exclude_shared_input_or_assume_extra_alignment(self):
        src = (EXAMPLES / 'ownership.aid').read_text(encoding='ascii') + PROGRAM
        mod = compile_source(src)
        raw = mod.llvm_ir(simd=True)
        self.assertNotIn('noalias', mod.ir)
        self.assertEqual(raw.count('ptr noalias'), 4)
        self.assertIn('@mix8(ptr noalias %p0, ptr %p1, ptr %p2, i32 %p3)', raw)
        self.assertIn('@advance(ptr noalias %p0', raw)
        self.assertNotIn('align 16', raw)
        self.assertNotIn('noalias', next(s for s in raw.splitlines() if '@relay_counter' in s))
        self.assertIn('noimplicitfloat', next(s for s in raw.splitlines() if '@relay_counter' in s))
        with self.assertRaises(ValueError):
            mod.llvm_ir(simd='auto')
        x = [0xFFFFFFFF] * 8
        self.assertEqual(run(mod, 'mix8', [[42] * 8, x, x, 7])['objects']['dst'], [0xFFFFFFF9] * 8)
        with self.assertRaisesRegex(ValueError, 'aliases'):
            run(mod, 'mix8', [x, x, [1] * 8, 5])

    def test_mixed_module_protects_transitive_helpers(self):
        for label, (target, _) in aidllvm.SIMD_FEATURES.items():
            if target == 'wasm32':
                continue
            with self.subTest(profile=label):
                src = MIXED + PROGRAM
                mod = compile_source(src, target)
                headers = [s for s in mod.llvm_ir(simd=True).splitlines() if s.startswith('define')]
                self.assertEqual(sum('noimplicitfloat' in h for h in headers), 5)
                for symbol in ('aid.fn.bump', 'aid.fn.use_bump', 'commit', 'dispatch', 'inspect'):
                    header = next(h for h in headers if f'@{symbol}(' in h)
                    self.assertIn('noimplicitfloat', header)
                    self.assertNotIn('noalias', header)
                files, report = generate(mod, src.encode(), 3, True, simd=label, require_simd=['mix8'])
                self.assertEqual(files['target.ll'].count(b'load atomic'), 1)
                self.assertEqual(files['target.ll'].count(b'store atomic'), 2)
                self.assertEqual(files['target.ll'].count(b'load volatile'), 1)
                for name in ('commit', 'dispatch', 'inspect'):
                    row = report['simd']['functions'][name]
                    self.assertEqual((row['status'], row['vector_instructions']), ('protected', 0))
                self.assertEqual(report['simd']['functions']['mix8']['exclusive'], ['p0'])

    def test_unprotected_memory_ops_and_explicit_vectors_rejected(self):
        for operation in (
            '%n=load volatile i32,ptr %p',
            '%n=load atomic i32,ptr %p acquire,align 4',
            'store atomic i32 1,ptr %p release,align 4',
            'fence seq_cst',
            '%n=atomicrmw add ptr %p,i32 1 monotonic',
        ):
            raw = f'define void @f(ptr %p){{{operation} ret void}}'
            with self.assertRaisesRegex(ValueError, 'protected'):
                aidllvm.emit(raw, 'aarch64', simd='auto')
        for operation in (
            '%v=load <4 x i32>,ptr %p',
            'store <4 x i32> zeroinitializer,ptr %p',
            '%x=extractelement <4 x i32> zeroinitializer,i32 1',
        ):
            raw = f'define void @f(ptr %p) noimplicitfloat {{{operation} ret void}}'
            with self.assertRaisesRegex(ValueError, 'vector instruction'):
                aidllvm.emit(raw, 'aarch64', simd='neon')
        raw = 'define void @f() noimplicitfloat {call void @g() ret void} define void @g(){ret void}'
        with self.assertRaisesRegex(ValueError, 'unprotected callee'):
            aidllvm.emit(raw, 'aarch64', simd='auto')
        with self.assertRaisesRegex(ValueError, 'single-threaded'):
            aidllvm.emit('define void @f() noimplicitfloat {fence seq_cst ret void}', 'wasm32', simd='auto')

    def test_simd_does_not_bypass_the_graph_verifier(self):
        mod = compile_source(PROGRAM)
        mod.graphs['mix8'] = replace(mod.graphs['mix8'], blocks=())
        with self.assertRaises(InvalidGraph):
            mod.llvm_ir(simd=True)
        with self.assertRaisesRegex(ValueError, 'changed after checking'):
            generate(mod, PROGRAM.encode(), 2, True, simd='auto')

    def test_concurrent_profile_switches_do_not_change_outputs(self):
        jobs = []
        for profile, (target, _) in aidllvm.SIMD_FEATURES.items():
            m = compile_source(PROGRAM, target)
            for simd, raw in ((None, m.ir), (profile, m.llvm_ir(simd=True))):
                jobs.append((raw, target, simd))

        def emit(job):
            ir, target, simd = job
            return aidllvm.emit_bundle(ir, target, 3, simd=simd)

        reference = dict(zip(jobs, map(emit, jobs)))
        jobs = jobs + jobs[::-1] + jobs[2:] + jobs[:2]
        with ThreadPoolExecutor(5) as pool:
            self.assertEqual(list(pool.map(emit, jobs)), [reference[j] for j in jobs])


class Evidence(unittest.TestCase):
    def test_selective_fallback_preserves_raw_proof_and_parallel_data_code(self):
        for label, (target, _) in aidllvm.SIMD_FEATURES.items():
            with self.subTest(profile=label):
                module = compile_source(PROGRAM, target)
                files, report = generate(
                    module,
                    PROGRAM.encode(),
                    2,
                    target != 'wasm32',
                    simd=label,
                    require_simd=['mix8'],
                    keep_scalar=['bias7'],
                )
                info = report['simd']
                self.assertEqual(info['keep_scalar'], ['bias7'])
                self.assertEqual(info['functions']['bias7']['vector_instructions'], 0)
                self.assertEqual(info['functions']['mix8']['status'], 'packed')
                self.assertEqual(files['raw.ll'], module.llvm_ir(simd=True).encode())
                if target == 'aarch64':
                    _, default = generate(module, PROGRAM.encode(), 2, True)

                    def code(report):
                        return {f['name']: f['sha256'] for f in report['object']['functions']}

                    self.assertEqual(code(default)['bias7'], code(report)['bias7'])
                    self.assertNotEqual(code(default)['mix8'], code(report)['mix8'])
                    self.assertEqual(default['proofs'], report['proofs'])

    def test_scalar_policy_reaches_helpers_and_rejects_bad_names(self):
        src = MIXED.split('proc dispatch', 1)[0] + PROGRAM
        mod = compile_source(src)
        _, report = generate(mod, src.encode(), 2, True, simd='neon', keep_scalar=['local', 'local'])
        self.assertEqual(set(report['simd']['keep_scalar']), {'local', 'aid.fn.bump', 'aid.fn.use_bump'})
        for keep, needed in [(['wrong'], []), (['bump'], []), (['mix8'], ['mix8']), ('local', [])]:
            with self.assertRaises(ValueError):
                generate(mod, src.encode(), 2, True, simd='neon', keep_scalar=keep, require_simd=needed)
        for names in (['local'], ('local\0xxx',), ('ghost',), ('local',)):
            with self.assertRaises(ValueError):
                aidllvm.emit_bundle(mod.llvm_ir(simd=True), 'aarch64', simd='neon', keep_scalar=names)
        with self.assertRaisesRegex(ValueError, 'keep_scalar'):
            aidllvm.emit_bundle(mod.ir, 'aarch64', keep_scalar=('mix8',))

    def test_require_named_export_on_every_target(self):
        for label, (target, _) in aidllvm.SIMD_FEATURES.items():
            with self.subTest(profile=label):
                mod = compile_source(NS, target)
                symbol = mod.resolve('vec::mix8')
                files, report = generate(
                    mod,
                    NS.encode(),
                    2,
                    target != 'wasm32',
                    simd=label,
                    require_simd=['vec::mix8', 'vec::mix8'],
                )
                info = report['simd']
                self.assertEqual(info['profile'], label)
                self.assertTrue(info['vectorizers_requested'])
                self.assertEqual(info['required'], [symbol])
                row = info['functions'][symbol]
                self.assertEqual(row['name'], 'vec::mix8')
                self.assertEqual(row['status'], 'packed')
                self.assertTrue(row['ir_packed_types'] and row['packed_opcodes'])
                self.assertGreaterEqual(row['vector_instructions'], sum(row['packed_opcodes'].values()))
                if target != 'wasm32':
                    self.assertIsNone(report['object']['functions'][0]['reference'])
                self.assertEqual(report['target'], json.loads(files['abi.json'])['target'])
                self.assertEqual(
                    files['module.o'], aidllvm.emit(mod.llvm_ir(simd=True), target, 'obj', simd=label)
                )

    def test_neither_ir_alone_nor_register_use_is_sufficient(self):
        mod = compile_source(PROGRAM)
        unconfirmed = dict(instructions=6, vector_instructions=4, packed_opcodes={})
        with patch('simd.machine_evidence', return_value=unconfirmed):
            with self.assertRaisesRegex(ValueError, 'no confirmed'):
                generate(mod, PROGRAM.encode(), 2, True, simd='auto', require_simd=['mix8'])
        with patch('simd._ir_evidence', return_value={}):
            with self.assertRaisesRegex(ValueError, 'no confirmed'):
                generate(mod, PROGRAM.encode(), 2, True, simd='auto', require_simd=['mix8'])
        for target, asm in [
            ('x86_64', 'vmovups (%rsi), %ymm1'),
            ('x86_64', 'pxor %xmm0, %xmm0'),
            ('x86_64', 'vpxor %ymm2, %ymm2, %ymm1'),
            ('x86_64', 'pcmpeqd %xmm1, %xmm1'),
            ('aarch64', 'eor v0.16b, v1.16b, v1.16b'),
            ('riscv64', 'vxor.vv v0, v2, v2'),
            ('aarch64', 'ldr q1, [x1]'),
            ('riscv64', 'vsetivli zero, 4, e32, m1, ta, ma'),
            ('wasm32', 'v128.load 0'),
        ]:
            counts = machine_evidence(target, [(0, b'', asm)])
            self.assertEqual(counts['vector_instructions'], 1)
            self.assertFalse(counts['packed_opcodes'])
        with patch('simd.machine_evidence', return_value=unconfirmed):
            with self.assertRaisesRegex(ValueError, 'protected procedure'):
                generate(compile_source(MIXED), MIXED.encode(), 2, True, simd='auto')

    def test_proof_or_gate_failure_never_publishes_files(self):
        with tempfile.TemporaryDirectory() as work:
            dst = Path(work) / 'build'
            for src, opt, mode, names in (
                (PROGRAM, 0, 'auto', ['mix8']),
                (MIXED, 3, 'auto', ['dispatch']),
                (MIXED, 2, 'auto', ['bump']),
                (PREFIX, 2, 'auto', ['prefix']),
                (PROGRAM, 2, 'auto', ['mix8', 'wrong']),
                (PROGRAM, 2, None, ['mix8']),
                (PROGRAM, 2, 'auto', 'mix8'),
            ):
                with self.subTest(names=names), self.assertRaises(ValueError):
                    build(compile_source(src), src.encode(), dst, opt, True, simd=mode, require_simd=names)
                self.assertFalse(dst.exists())
        with self.assertRaisesRegex(ValueError, 'reviewed'):
            generate(compile_source(SCALAR), SCALAR.encode(), 2, True, simd='neon', reviewed=True)

    def test_wasm_evidence_uses_code_and_linking_not_data_or_imports(self):
        # The initializer introduces an imported memset before functions in the index space.
        text = (
            'proc clear(d:edit view<u64,64>)->u32 uses[read(d),write(d)]{for i in 12..63 {store d[i]=0;}return 0;}\n'
            + PROGRAM
        )
        m = compile_source(text, 'wasm32')
        files, rep = generate(m, text.encode(), 2, False, simd='auto', require_simd=['mix8'])
        self.assertIn('memset', [e['name'] for e in rep['object']['imports']])
        self.assertNotEqual(rep['simd']['functions']['clear']['status'], 'packed')
        obj = files['module.o']
        for damaged in (
            obj[:-1],
            obj.replace(b'linking', b'no-name'),
            obj + obj[8:],
            obj.replace(b'mix8', b'___X'),
        ):
            with self.assertRaises((ValueError, RuntimeError)):
                if b'___X' in damaged:
                    with patch(
                        'bundle.emit_bundle',
                        return_value={'obj': damaged, 'asm': files['module.s'], 'ir': files['target.ll']},
                    ):
                        generate(m, text.encode(), 2, False, simd='auto', require_simd=['mix8'])
                else:
                    inspect_wasm(damaged, simd='simd128', inspect_code=lambda *_: None)

    def test_cache_key_includes_profile_even_with_identical_input_ir(self):
        session = ObjectSession()
        for mode, reuse in (
            (None, False),
            ('auto', False),
            ('sse2', True),
            ('avx2', False),
            (None, True),
            ('avx2', True),
        ):
            self.assertEqual(session.compile(SCALAR, 'x86_64', simd=mode).reused, reuse)
        with self.assertRaises(ValueError):
            session.compile(SCALAR, 'x86_64', simd='rvv')
        ref = session.compile(PROGRAM, simd='auto')
        with self.assertRaises(AidError) as err:
            session.compile(PROGRAM.replace('result == 8', 'result == 9'), simd='neon')
        self.assertEqual(err.exception.code, 'E72')
        out = StringIO()
        inputs = [
            json.dumps(text).encode() for text in (PROGRAM, PROGRAM, PROGRAM.replace('dst[i]', 'dst[8]'))
        ]
        self.assertEqual(batch(inputs, out, 'aarch64', 2, True, simd='auto'), 1)
        a, b, c = map(json.loads, out.getvalue().splitlines())
        self.assertEqual((a['reused'], b['reused'], c['ok']), (False, True, False))
        self.assertEqual((c['target'], c['simd'], c['error']['code']), ('aarch64', 'neon', 'E24'))
        self.assertEqual(base64.b64decode(b['object_base64']), ref.data)

    def test_cli_profiles_and_required_computation(self):
        def cli(*args):
            return subprocess.run(
                [sys.executable, '-B', ROOT / 'aidc.py', *args], capture_output=True, timeout=45
            )

        for args in (
            ('check', '--simd'),
            ('raw', '--simd=avx2'),
            ('obj', '--reviewed', '--simd'),
            ('ir', '--simd', '--require-simd', 'mix8'),
            ('build', '--require-simd', 'mix8'),
            ('build', '--keep-scalar', 'bias7'),
        ):
            self.assertIn(b'simd', cli(*args, SOURCE).stderr.lower())
        mod = compile_source(PROGRAM)
        self.assertEqual(cli('raw', '--simd', SOURCE).stdout, mod.llvm_ir(simd=True).encode())
        self.assertEqual(
            json.loads(cli('abi', SOURCE, '--simd', 'neon').stdout), describe(mod, simd='neon')
        )
        with tempfile.TemporaryDirectory() as work:
            dst = Path(work) / 'checked'
            cmd = ['build', SOURCE, '--closed', '--simd', '--require-simd', 'mix8', '-o', dst]
            bad = cli(*cmd, '-O0')
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn(b'no confirmed', bad.stderr)
            self.assertFalse(dst.exists())
            good = cli(*cmd, '-O2')
            self.assertEqual(good.returncode, 0, good.stderr)
            self.assertIn(b'mix8', good.stderr + good.stdout)
            self.assertEqual(json.loads((dst / 'report.json').read_bytes())['simd']['required'], ['mix8'])
            p = Path(work) / 'standalone.o'
            cli('obj', SOURCE, '--closed', '--simd=neon', '-o', p).check_returncode()
            self.assertEqual(p.read_bytes(), (dst / 'module.o').read_bytes())
            selected = Path(work) / 'selected'
            cli(
                'build',
                SOURCE,
                '--simd',
                '--require-simd',
                'mix8',
                '--keep-scalar',
                'bias7',
                '-o',
                selected,
            ).check_returncode()
            self.assertEqual(
                json.loads((selected / 'report.json').read_bytes())['simd']['keep_scalar'], ['bias7']
            )
