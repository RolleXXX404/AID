"""Small LLVM 19 C API bridge for compiler-generated textual IR.

This module is a code generator, not a sandbox for third-party LLVM modules.
Use emit(ir, target, kind, opt) -> bytes. The library loads on first use.
"""
from __future__ import annotations

import ctypes as C
from contextlib import ExitStack, contextmanager
from dataclasses import dataclass
from functools import cache
import os
from threading import Condition, Lock


@dataclass(frozen=True)
class _Profile:
    backend: str
    triple: bytes
    cpu: bytes
    features: bytes
    reloc: int = 1  # LLVMRelocStatic


TARGETS = {
    "aarch64": _Profile("AArch64", b"aarch64-unknown-none-elf", b"generic",
                        b"-neon,-fp-armv8,+strict-align"),
    "riscv64": _Profile("RISCV", b"riscv64-unknown-elf", b"generic-rv64", b"+m,+a"),
    "x86_64": _Profile("X86", b"x86_64-unknown-linux-gnu", b"generic", b"", 2),  # PIC
    "wasm32": _Profile("WebAssembly", b"wasm32-unknown-unknown", b"generic", b""),
}
_LOCK = Lock()
_EMISSION = Condition()
_native_users = 0


@contextmanager
def _target_scope(target):
    """Keep the Wasm backend's global LLVM option writes away from native jobs."""
    global _native_users
    with _EMISSION:
        if target == 'wasm32':
            _EMISSION.wait_for(lambda: not _native_users)
            yield
            return
        _native_users += 1
    try:
        yield
    finally:
        with _EMISSION:
            _native_users -= 1
            if not _native_users:
                _EMISSION.notify_all()


@cache
def _library():
    names = (os.environ["AID_LIBLLVM"],) if "AID_LIBLLVM" in os.environ else (
        "libLLVM.so.19.1", "libLLVM-19.so.1", "libLLVM-19.so",
    )
    for name in names:
        try:
            lib = C.CDLL(name)
            break
        except OSError:
            continue
    else:
        raise RuntimeError("LLVM 19.1 was not found. Set AID_LIBLLVM to its shared library.")

    # Use void* even for returned char*: the caller must free those strings.
    ptr, text, num, size = C.c_void_p, C.c_char_p, C.c_int, C.c_size_t
    out = C.POINTER(ptr)

    def bind(name, result, *args):
        try:
            fn = getattr(lib, "LLVM" + name)
        except AttributeError as ex:
            raise RuntimeError(f"LLVM C API is missing LLVM{name}") from ex
        fn.restype = result
        fn.argtypes = args
        return fn

    major, minor, patch = C.c_uint(), C.c_uint(), C.c_uint()
    bind("GetVersion", None, *([C.POINTER(C.c_uint)] * 3))(
        C.byref(major), C.byref(minor), C.byref(patch))
    if (major.value, minor.value) != (19, 1):
        raise RuntimeError(f"Expected LLVM 19.1, found {major.value}.{minor.value}")

    bind("ContextCreate", ptr)
    bind("ContextDispose", None, ptr)
    bind("CreateMemoryBufferWithMemoryRangeCopy", ptr, text, size, text)
    bind("ParseIRInContext", num, ptr, ptr, out, out)
    bind("CloneModule", ptr, ptr)
    bind("DisposeModule", None, ptr)
    bind("DisposeMessage", None, ptr)
    bind("GetTargetFromTriple", num, text, out, out)
    bind("CreateTargetMachine", ptr, ptr, text, text, text, num, num, num)
    bind("DisposeTargetMachine", None, ptr)
    bind("SetTarget", None, ptr, text)
    bind("CreateTargetDataLayout", ptr, ptr)
    bind("SetModuleDataLayout", None, ptr, ptr)
    bind("DisposeTargetData", None, ptr)
    bind("VerifyModule", num, ptr, num, out)
    bind("CreatePassBuilderOptions", ptr)
    bind("DisposePassBuilderOptions", None, ptr)
    bind("RunPasses", ptr, ptr, text, ptr, ptr)
    bind("GetErrorMessage", ptr, ptr)
    bind("DisposeErrorMessage", None, ptr)
    bind("PrintModuleToString", ptr, ptr)
    bind("TargetMachineEmitToMemoryBuffer", num, ptr, ptr, num, out, out)
    bind("GetBufferStart", ptr, ptr)
    bind("GetBufferSize", size, ptr)
    bind("DisposeMemoryBuffer", None, ptr)
    for node in ("Function", "BasicBlock", "Instruction"):
        bind("GetFirst" + node, ptr, ptr)
        bind("GetNext" + node, ptr, ptr)
    for inst in ("Load", "Store", "AtomicCmpXchg", "AtomicRMW", "Fence"):
        bind("IsA" + inst + "Inst", ptr, ptr)
    bind("GetOrdering", num, ptr)
    bind("AddTargetDependentFunctionAttr", None, ptr, text, text)
    return lib


@cache
def _initialize(backend: str):
    lib = _library()
    for part in ("TargetInfo", "Target", "TargetMC", "AsmPrinter", "AsmParser"):
        try:
            init = getattr(lib, f"LLVMInitialize{backend}{part}")
        except AttributeError as ex:
            raise RuntimeError(f"LLVM build lacks {backend} support") from ex
        init.restype, init.argtypes = None, []
        init()


def _reject_wasm_atomics(lib, module):
    """Catch atomic instructions *before* LLVM may lower or discard them."""
    def walk(first, following, parent):
        item = first(parent)
        while item:
            yield item
            item = following(item)

    for fn in walk(lib.LLVMGetFirstFunction, lib.LLVMGetNextFunction, module):
        for bb in walk(lib.LLVMGetFirstBasicBlock, lib.LLVMGetNextBasicBlock, fn):
            for inst in walk(lib.LLVMGetFirstInstruction, lib.LLVMGetNextInstruction, bb):
                mem = lib.LLVMIsALoadInst(inst) or lib.LLVMIsAStoreInst(inst)
                if (lib.LLVMIsAAtomicCmpXchgInst(inst) or lib.LLVMIsAAtomicRMWInst(inst)
                        or lib.LLVMIsAFenceInst(inst) or (mem and lib.LLVMGetOrdering(inst))):
                    raise ValueError("wasm32 profile is single-threaded; atomic instructions are disabled")


def emit(ir: str, target: str, kind: str = "asm", opt: int = 2, *, pic: bool = False) -> bytes:
    """Parse IR, configure the target, verify and optionally optimize, then emit."""
    with _target_scope(target):
        return _outputs(ir, target, (kind,), opt, pic)[kind]


def emit_bundle(ir: str, target: str, opt: int = 2, *, pic: bool = False) -> dict[str, bytes]:
    """Produce all three views of one verified, optimized module."""
    with _target_scope(target):
        return _outputs(ir, target, ("ir", "asm", "obj"), opt, pic)


def _outputs(ir, target, kinds, opt, pic):
    if not isinstance(ir, str) or not ir.strip() or "\0" in ir:
        raise ValueError("Expected non-empty textual IR without NUL characters")
    if not isinstance(target, str) or target not in TARGETS:
        raise ValueError(f"Unknown target {target!r}. Expected {', '.join(TARGETS)}")
    if any(kind not in ("ir", "asm", "obj") for kind in kinds):
        raise ValueError("Output kind must be ir, asm or obj")
    if type(opt) is not int or opt not in range(4):
        raise ValueError("Optimization level must be an integer from 0 to 3")
    if type(pic) is not bool or (pic and target == "wasm32"):
        raise ValueError("pic must be a boolean and is only supported for ELF targets")

    profile = TARGETS[target]
    with _LOCK:
        lib = _library()
        _initialize(profile.backend)

    def check(failed, message, step):
        # The verifier can return an allocated empty message on success.
        details = ""
        if message.value:
            try:
                details = C.string_at(message).decode("utf-8", "replace").strip()
            finally:
                lib.LLVMDisposeMessage(message)
                message.value = None
        if failed:
            raise RuntimeError(f"LLVM {step} failed: {details or 'no diagnostic'}")

    with ExitStack() as cleanup:
        context = lib.LLVMContextCreate()
        cleanup.callback(lib.LLVMContextDispose, context)
        raw = ir.encode("utf-8")
        buf = lib.LLVMCreateMemoryBufferWithMemoryRangeCopy(raw, len(raw), b"aid.ll")
        mod, error = C.c_void_p(), C.c_void_p()
        # LLVMParseIRInContext takes ownership of buf on both paths in LLVM 19.
        check(lib.LLVMParseIRInContext(context, buf, C.byref(mod), C.byref(error)),
              error, "parsing")
        cleanup.callback(lib.LLVMDisposeModule, mod)

        triple = profile.triple
        ref = C.c_void_p()
        check(lib.LLVMGetTargetFromTriple(triple, C.byref(ref), C.byref(error)),
              error, "target lookup")
        reloc = 2 if pic else profile.reloc  # LLVMRelocPIC or the profile default
        tm = lib.LLVMCreateTargetMachine(ref, triple, profile.cpu, profile.features,
                                         opt, reloc, 0)
        if not tm:
            raise RuntimeError(f"Could not create an LLVM target machine for {target}")
        cleanup.callback(lib.LLVMDisposeTargetMachine, tm)
        lib.LLVMSetTarget(mod, triple)
        layout = lib.LLVMCreateTargetDataLayout(tm)
        cleanup.callback(lib.LLVMDisposeTargetData, layout)
        lib.LLVMSetModuleDataLayout(mod, layout)

        # LLVM 19's Wasm lowering changes the process-wide minimum size of a
        # jump table. Native AID leaves keep direct control flow regardless of
        # which backend ran first. Leave declarations (e.g. intrinsics) alone.
        if target != "wasm32":
            function = lib.LLVMGetFirstFunction(mod)
            while function:
                if lib.LLVMGetFirstBasicBlock(function):
                    lib.LLVMAddTargetDependentFunctionAttr(function, b"no-jump-tables", b"true")
                function = lib.LLVMGetNextFunction(function)

        def verify(module):
            # LLVMReturnStatusAction = 2; never request abort-on-error.
            check(lib.LLVMVerifyModule(module, 2, C.byref(error)), error, "verification")

        verify(mod)
        if target == "wasm32":
            _reject_wasm_atomics(lib, mod)
        if opt:
            opts = lib.LLVMCreatePassBuilderOptions()
            cleanup.callback(lib.LLVMDisposePassBuilderOptions, opts)
            pipeline = f"default<O{opt}>".encode("ascii")
            issue = lib.LLVMRunPasses(mod, pipeline, tm, opts)
            if issue:
                msg = lib.LLVMGetErrorMessage(issue)
                cleanup.callback(lib.LLVMDisposeErrorMessage, msg)
                raise RuntimeError("LLVM pass failure: " + C.string_at(msg).decode("utf-8", "replace"))
            verify(mod)

        results = {}
        if "ir" in kinds:
            content = lib.LLVMPrintModuleToString(mod)
            cleanup.callback(lib.LLVMDisposeMessage, content)
            results["ir"] = C.string_at(content)

        # LLVM code generation may mutate its input. Earlier machine emitters
        # operate on a verified clone. The last one can take the original.
        machine = [k for k in kinds if k != "ir"]
        for i, kind in enumerate(machine):
            unit = mod
            if i + 1 < len(machine):
                unit = lib.LLVMCloneModule(mod)
                if not unit:
                    raise RuntimeError("LLVM failed to clone the prepared module")
                cleanup.callback(lib.LLVMDisposeModule, unit)
                verify(unit)
            output, error = C.c_void_p(), C.c_void_p()
            failed = lib.LLVMTargetMachineEmitToMemoryBuffer(
                tm, unit, int(kind == "obj"), C.byref(error), C.byref(output))
            if output.value:
                cleanup.callback(lib.LLVMDisposeMemoryBuffer, output)
            check(failed, error, "code generation")
            if not output.value:
                raise RuntimeError("LLVM failed to return an output buffer")
            results[kind] = C.string_at(lib.LLVMGetBufferStart(output), lib.LLVMGetBufferSize(output))
        return results


def version() -> str:
    """Return the version reported by the loaded C library."""
    values = (C.c_uint(), C.c_uint(), C.c_uint())
    _library().LLVMGetVersion(*(C.byref(v) for v in values))
    return '.'.join(str(v.value) for v in values)


@cache
def _disassembler(backend):
    """Bind the optional disassembler only when inspecting an emitted ELF."""
    lib = _library()
    _initialize(backend)
    try:
        init = getattr(lib, f'LLVMInitialize{backend}Disassembler')
        init.restype, init.argtypes = None, []
        init()
        p, s = C.c_void_p, C.c_char_p
        lib.LLVMCreateDisasmCPUFeatures.argtypes = [s, s, s, p, C.c_int, p, p]
        lib.LLVMCreateDisasmCPUFeatures.restype = p
        lib.LLVMDisasmInstruction.argtypes = [p, p, C.c_uint64, C.c_uint64, p, C.c_size_t]
        lib.LLVMDisasmInstruction.restype = C.c_size_t
        lib.LLVMDisasmDispose.argtypes = [p]
        lib.LLVMDisasmDispose.restype = None
    except AttributeError as ex:
        raise RuntimeError(f'LLVM build lacks {backend} disassembly support') from ex
    return lib


def disassemble(code: bytes, target: str, address: int = 0):
    """Return (section address, instruction bytes, LLVM text) for one ELF symbol."""
    if target not in TARGETS or target == 'wasm32':
        raise ValueError('disassembly requires a native target')
    profile = TARGETS[target]
    with _LOCK:
        lib = _disassembler(profile.backend)
    context = lib.LLVMCreateDisasmCPUFeatures(profile.triple, profile.cpu, profile.features,
                                              None, 0, None, None)
    if not context:
        raise RuntimeError(f'cannot create {target} disassembler')
    try:
        buf = C.create_string_buffer(code)
        out = C.create_string_buffer(1024)
        instructions = []
        pos = 0
        while pos < len(code):
            size = lib.LLVMDisasmInstruction(context, C.byref(buf, pos), len(code) - pos,
                                             address + pos, out, len(out))
            if not 0 < size <= len(code) - pos:
                raise RuntimeError(f'undecodable {target} instruction at {address + pos:#x}')
            text = ' '.join(out.value.decode('utf-8').split())
            instructions.append((address + pos, code[pos:pos + size], text))
            pos += size
        return instructions
    finally:
        lib.LLVMDisasmDispose(context)
