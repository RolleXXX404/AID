"""One checked LLVM pipeline, independent consumers and unchanged artifacts."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import aidllvm
from bundle import build
from check import compile_source
from objectinfo import elf_sections

ROOT = Path(__file__).resolve().parents[1]
IPC = (ROOT / 'verification/ipc.ll').read_text(encoding='ascii')


class SharedBackendTests(unittest.TestCase):
    def test_wasm_does_not_change_native_dispatch_or_add_relocations(self):
        source = (ROOT / 'examples/notify.aid').read_text(encoding='utf-8')
        ir = compile_source(source, 'x86_64').ir
        ref = (ROOT / 'verification/asm/notify.x86_64.s').read_bytes()
        before = aidllvm.emit_bundle(ir, 'x86_64')
        for opt in range(4):
            aidllvm.emit(IPC, 'wasm32', 'obj', opt)
            after = aidllvm.emit_bundle(ir, 'x86_64')
            self.assertEqual(after, before)
            self.assertEqual(after['asm'], ref)
            self.assertIn(b'"no-jump-tables"="true"', after['ir'])
            self.assertNotIn(b'LJTI', after['asm'])
            sections = elf_sections(after['obj'], 'x86_64')
            self.assertFalse(any(s.kind in (4, 9) and s.size and sections[s.info].flags & 4
                                 for s in sections))

    def test_artifacts_match_every_standalone_emitter(self):
        cases = 0
        for target in aidllvm.TARGETS:
            for path in sorted((ROOT / 'examples').rglob('*.aid')):
                if target == 'wasm32' and path.stem not in ('ipc', 'msg_info'):
                    continue
                source=path.read_text(encoding='utf-8')
                if path.parent.name=='modules' and path.stem=='main':
                    source=(path.parent/'math.aid').read_text(encoding='utf-8')+'\n'+source
                ir = compile_source(source,target).ir
                for level in range(4):
                    with self.subTest(target=target, file=path.name, opt=level):
                        actual = aidllvm.emit_bundle(ir, target, level)
                        self.assertEqual(set(actual), {'asm', 'obj', 'ir'})
                        for kind in actual:
                            self.assertEqual(actual[kind], aidllvm.emit(ir, target, kind, level))
                        cases += 1
        self.assertGreaterEqual(cases, 92)

    def test_optimize_once_and_verify_before_emission(self):
        lib = aidllvm._library()
        for level in (0, 2):
            with patch.object(lib, 'LLVMRunPasses', wraps=lib.LLVMRunPasses) as passes, \
                 patch.object(lib, 'LLVMVerifyModule', wraps=lib.LLVMVerifyModule) as verify, \
                 patch.object(lib, 'LLVMCloneModule', wraps=lib.LLVMCloneModule) as clone, \
                 patch.object(lib, 'LLVMParseIRInContext', wraps=lib.LLVMParseIRInContext) as parse:
                aidllvm.emit_bundle(IPC, 'aarch64', level)
            self.assertEqual((parse.call_count, clone.call_count), (1, 1))
            self.assertEqual(passes.call_count, int(level > 0))
            self.assertEqual(verify.call_count, 2 + int(level > 0))

    def test_llvm_rejects_bad_inputs_before_clone(self):
        with patch.object(aidllvm._library(), 'LLVMCloneModule') as clone:
            with self.assertRaisesRegex(RuntimeError, 'verification failed'):
                aidllvm.emit_bundle('define i32 @bad() { %r = add i32 %r, 1 ret i32 %r }', 'aarch64')
            with self.assertRaisesRegex(ValueError, 'single-threaded'):
                aidllvm.emit_bundle('define void @bad() { fence seq_cst ret void }', 'wasm32')
            clone.assert_not_called()

    def test_clone_failure_does_not_publish_partial_artifacts(self):
        source = (ROOT / 'examples/ipc.aid').read_text(encoding='utf-8')
        module = compile_source(source)
        with tempfile.TemporaryDirectory() as tmp:
            dst = Path(tmp) / 'bundle'
            with patch.object(aidllvm._library(), 'LLVMCloneModule', return_value=None):
                with self.assertRaisesRegex(RuntimeError, 'clone'):
                    build(module, source.encode(), dst, 2, True)
            self.assertFalse(dst.exists())
        self.assertTrue(aidllvm.emit_bundle(module.ir, 'aarch64')['obj'].startswith(b'\x7fELF'))

    def test_parallel_consumers_and_pic(self):
        def generate(target):
            return aidllvm.emit_bundle(IPC, target, pic=target != 'wasm32')

        targets = list(aidllvm.TARGETS) * 2
        with ThreadPoolExecutor(max_workers=3) as pool:
            products = list(pool.map(generate, targets))
        for target, result in zip(targets, products, strict=True):
            for kind, data in result.items():
                self.assertEqual(data, aidllvm.emit(IPC, target, kind, pic=target != 'wasm32'))
