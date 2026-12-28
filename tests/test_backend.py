"""Backend fixtures in raw LLVM IR, independent of the AID parser."""
import ctypes
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile
import unittest

from aidllvm import TARGETS, emit

NEXT = """define i32 @next(i32 %x) {
  %y = add i32 %x, 1
  ret i32 %y
}"""

RELAY = """define i32 @relay(ptr %in, ptr %out) {
  %n = load atomic i32, ptr %in acquire, align 4
  store atomic i32 %n, ptr %out release, align 4
  ret i32 %n
}"""


class TestLLVMBackend(unittest.TestCase):
    def test_bad_arguments(self):
        for args in (("", "aarch64"), (NEXT, "arm32"), (NEXT, "x86_64", "exe"),
                     (NEXT, "riscv64", "obj", 4), (NEXT, "wasm32", "obj", -1)):
            with self.subTest(args=args), self.assertRaises(ValueError):
                emit(*args)

    def test_invalid_ir(self):
        with self.assertRaisesRegex(RuntimeError, "parsing failed"):
            emit("define i32 @bad() { ret i64 42 }", "aarch64")
        with self.assertRaisesRegex(RuntimeError, "verification failed"):
            emit("define i32 @bad() { %r = add i32 %r, 1 ret i32 %r }", "aarch64")

    def test_pic_is_elf_only(self):
        with self.assertRaisesRegex(ValueError, "ELF"):
            emit(NEXT, "wasm32", "obj", pic=True)
        with self.assertRaisesRegex(ValueError, "boolean"):
            emit(NEXT, "aarch64", "obj", pic=1)

    def test_ir_and_objects(self):
        for target, profile in TARGETS.items():
            for opt in (0, 1, 2, 3):
                with self.subTest(target=target, opt=opt):
                    ir = emit(NEXT, target, "ir", opt)
                    self.assertIn(b'target triple = "' + profile.triple + b'"', ir)
                    self.assertIn(b'target datalayout = "e-', ir)
                    self.assertIn(b'next:', emit(NEXT, target, "asm", opt))
                    buf = emit(NEXT, target, "obj", opt)
                    if target == "wasm32":
                        self.assertEqual(buf[:8], b"\0asm\x01\0\0\0")
                    else:
                        self.assertEqual(buf[:6], b"\x7fELF\x02\x01")
                        self.assertEqual(int.from_bytes(buf[16:18], "little"), 1)  # ET_REL
                        machine = {"x86_64": 62, "aarch64": 183, "riscv64": 243}
                        self.assertEqual(int.from_bytes(buf[18:20], "little"), machine[target])

    def test_o2_constant_folding(self):
        src = "define i32 @answer() { %r = add i32 40, 2 ret i32 %r }"
        self.assertIn(b"add i32", emit(src, "aarch64", "ir", 0))
        self.assertIn(b"ret i32 42", emit(src, "aarch64", "ir", 2))

    def test_atomic_lowering(self):
        arm = emit(RELAY, "aarch64")
        self.assertIn(b"ldar", arm)
        self.assertIn(b"stlr", arm)
        rv = emit(RELAY, "riscv64")
        self.assertIn(b"fence\tr, rw", rv)
        self.assertIn(b"fence\trw, w", rv)

    def test_wasm_atomic_rejected(self):
        for op in ("fence seq_cst", "load atomic i32, ptr %p acquire, align 4",
                   "store atomic i32 0, ptr %p release, align 4",
                   "atomicrmw add ptr %p, i32 1 seq_cst",
                   "cmpxchg ptr %p, i32 0, i32 1 seq_cst monotonic"):
            src = f"define void @bad(ptr %p) {{ {op} ret void }}"
            with self.subTest(op=op), self.assertRaisesRegex(ValueError, "single-threaded"):
                emit(src, "wasm32")

    @unittest.skipUnless(platform.system() == "Linux" and platform.machine() in ("x86_64", "aarch64")
                         and shutil.which("cc"), "requires x86_64 or aarch64 Linux and cc")
    def test_native_pic(self):
        # A non-local global reference exercises PIC relocation, unlike a leaf add.
        src = """@aid_backend_test_step = global i32 1, align 4
        define i32 @increment(i32 %x) {
          %n = load i32, ptr @aid_backend_test_step, align 4
          %y = add i32 %x, %n
          ret i32 %y
        }"""
        with tempfile.TemporaryDirectory() as d:
            obj, so = Path(d) / "inc.o", Path(d) / "inc.so"
            obj.write_bytes(emit(src, platform.machine(), "obj", pic=True))
            subprocess.run(["cc", "-shared", "-Wl,-z,text", "-o", so, obj], check=True)
            lib = ctypes.CDLL(os.fspath(so))
            lib.increment.argtypes = [ctypes.c_uint32]
            lib.increment.restype = ctypes.c_uint32
            self.assertEqual(lib.increment(41), 42)
            self.assertEqual(lib.increment(0xffffffff), 0)

    @unittest.skipUnless(shutil.which("node"), "requires Node with WebAssembly")
    def test_relocation_free_wasm_fixture(self):
        # This one leaf function has no relocations to apply. A .o is not in
        # general executable without a wasm linker.
        src = NEXT.replace("{", '"wasm-export-name"="next" {')
        obj = emit(src, "wasm32", "obj")
        script = """
          const mod = new WebAssembly.Module(require("fs").readFileSync(0));
          const memory = new WebAssembly.Memory({initial:1});
          const {next} = new WebAssembly.Instance(mod, {env:{__linear_memory: memory}}).exports;
          if (next(41) !== 42 || next(-1) !== 0) process.exit(1);
        """
        subprocess.run(["node", "-e", script], input=obj, check=True)


if __name__ == "__main__":
    unittest.main()
