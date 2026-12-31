"""Small LLVM 19 C API bridge for compiler-generated textual IR.

This module is a code generator, not a sandbox for third-party LLVM modules.
Use emit(ir, target, kind, opt) -> bytes. The library loads on first use.
"""
from __future__ import annotations

import ctypes as C
from contextlib import ExitStack, contextmanager
from dataclasses import dataclass, replace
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

# Separate opt-in ISA contracts for userspace. Never mutate the shared base
# profiles or infer target features from the machine running the compiler.
SIMD_DEFAULTS = {
    'aarch64': 'neon', 'riscv64': 'rvv', 'x86_64': 'sse2', 'wasm32': 'simd128',
}
SIMD_FEATURES = {
    'neon': ('aarch64', b'+neon,+fp-armv8,-strict-align'),
    # +v would also enable FP and select a different ELF calling convention.
    'rvv': ('riscv64', b'+m,+a,+zve64x,+zvl128b'),
    'sse2': ('x86_64', b'+sse2'),
    'avx2': ('x86_64', b'+avx2'),
    'simd128': ('wasm32', b'+simd128'),
}


def resolve_simd(target: str, simd: str | None) -> str | None:
    if not isinstance(target, str) or target not in TARGETS:
        raise ValueError(f"Unknown target {target!r}. Expected {', '.join(TARGETS)}")
    if simd is None:
        return None
    if not isinstance(simd, str) or (simd != 'auto' and simd not in SIMD_FEATURES):
        raise ValueError(f"Unknown SIMD profile {simd!r}")
    name = SIMD_DEFAULTS[target] if simd == 'auto' else simd
    owner, _ = SIMD_FEATURES[name]
    if target != owner:
        raise ValueError(f"SIMD profile {name} requires {owner}, got {target}")
    return name


def target_profile(target: str, simd: str | None = None) -> _Profile:
    name = resolve_simd(target, simd)
    base = TARGETS[target]
    return base if name is None else replace(base, features=SIMD_FEATURES[name][1])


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


def _binder(lib):
    def bind(name, result, *args):
        try:
            fn = getattr(lib, "LLVM" + name)
        except AttributeError as ex:
            raise RuntimeError(f"LLVM C API is missing LLVM{name}") from ex
        fn.restype = result
        fn.argtypes = args
        return fn
    return bind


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

    bind = _binder(lib)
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
    bind("GetNamedFunction", ptr, ptr, text)
    bind("AddTargetDependentFunctionAttr", None, ptr, text, text)
    return lib


@cache
def _initialize_uses(lib):
    bind = _binder(lib)
    ptr = C.c_void_p
    for name in ('GetFirstParam', 'GetNextParam', 'GetFirstUse', 'GetNextUse', 'GetUser'):
        bind(name, ptr, ptr)
    bind('GetNumOperands', C.c_int, ptr)
    bind('GetOperandUse', ptr, ptr, C.c_uint)
    bind('GetOperand', ptr, ptr, C.c_uint)
    bind('SetOperand', None, ptr, C.c_uint, ptr)


def _local_values(lib, module):
    """LLVMCloneModule copies parameters and instructions in definition order."""
    fn = lib.LLVMGetFirstFunction(module)
    while fn:
        param = lib.LLVMGetFirstParam(fn)
        while param:
            yield param
            param = lib.LLVMGetNextParam(param)
        block = lib.LLVMGetFirstBasicBlock(fn)
        while block:
            inst = lib.LLVMGetFirstInstruction(block)
            while inst:
                yield inst
                inst = lib.LLVMGetNextInstruction(inst)
            block = lib.LLVMGetNextBasicBlock(block)
        fn = lib.LLVMGetNextFunction(fn)


def _restore_use_order(lib, original, clone):
    """Retain the same SSA use order for loop strength reduction on RV64.

    The C API puts a reattached use first. Never substitute a different
    operand. Check both the correspondence and the resulting order.
    """
    pairs = dict(zip(_local_values(lib, original), _local_values(lib, clone), strict=True))
    slots = {}
    for value, copied in pairs.items():
        use = lib.LLVMGetFirstUse(value)
        if not use or not lib.LLVMGetNextUse(use):
            continue
        pending = []
        current = lib.LLVMGetFirstUse(copied)
        same = True
        while use:
            owner = lib.LLVMGetUser(use)
            target = pairs.get(owner)
            if not target:
                raise RuntimeError('unmapped user in LLVM clone')
            if owner not in slots:
                size = lib.LLVMGetNumOperands(owner)
                if size != lib.LLVMGetNumOperands(target):
                    raise RuntimeError('changed operand count in LLVM clone')
                slots[owner] = {lib.LLVMGetOperandUse(owner, i): i for i in range(size)}
            position = slots[owner].get(use)
            if position is None or lib.LLVMGetOperand(target, position) != copied:
                raise RuntimeError('changed operand in LLVM clone')
            expected = lib.LLVMGetOperandUse(target, position)
            pending.append((target, position, expected))
            same &= current == expected
            current = lib.LLVMGetNextUse(current) if current else None
            use = lib.LLVMGetNextUse(use)
        if same and not current:
            continue
        for target, position, _ in reversed(pending):
            lib.LLVMSetOperand(target, position, copied)
        current = lib.LLVMGetFirstUse(copied)
        for _, _, expected in pending:
            if current != expected:
                raise RuntimeError('inconsistent use order in LLVM clone')
            current = lib.LLVMGetNextUse(current)
        if current:
            raise RuntimeError('unexpected use in LLVM clone')


@cache
def _initialize_cfg(lib):
    bind = _binder(lib)
    ptr, num = C.c_void_p, C.c_uint
    bind("GetSuccessor",ptr,ptr,num)
    bind("GetNumSuccessors",num,ptr)
    bind("GetBasicBlockTerminator",ptr,ptr)
    bind("GetValueName2",ptr,ptr,C.POINTER(C.c_size_t))


def _backedges(lib,module):
    """Count DFS backedges from each entry on the actual verified LLVM CFG."""
    counts={}
    fn=lib.LLVMGetFirstFunction(module)
    while fn:
        entry=lib.LLVMGetFirstBasicBlock(fn)
        if entry:
            length=C.c_size_t()
            name=lib.LLVMGetValueName2(fn,C.byref(length))
            key=C.string_at(name,length.value).decode('utf-8')
            seen,active=set(),set()
            edges=0
            stack=[(entry,False)]
            while stack:
                block,leaving=stack.pop()
                if leaving:
                    active.remove(block)
                elif block in active:
                    edges+=1
                elif block not in seen:
                    seen.add(block)
                    active.add(block)
                    stack.append((block,True))
                    term=lib.LLVMGetBasicBlockTerminator(block)
                    for i in reversed(range(lib.LLVMGetNumSuccessors(term))):
                        stack.append((lib.LLVMGetSuccessor(term,i),False))
            counts[key]=edges
        fn=lib.LLVMGetNextFunction(fn)
    return counts


@cache
def _initialize_simd(lib):
    # Bind the extra API under _LOCK, only for the optional userspace profile.
    from reductions import bind_api
    _initialize_cfg(lib)
    bind = _binder(lib)
    ptr, text, num, size = C.c_void_p, C.c_char_p, C.c_int, C.c_size_t
    bind("PassBuilderOptionsSetSLPVectorization", None, ptr, num)
    bind("PassBuilderOptionsSetLoopVectorization", None, ptr, num)
    bind("GetVolatile", num, ptr)
    bind("GetEnumAttributeKindForName", C.c_uint, text, size)
    bind("GetEnumAttributeAtIndex", ptr, ptr, C.c_uint, C.c_uint)
    bind("CreateEnumAttribute", ptr, ptr, C.c_uint, C.c_uint64)
    bind("AddAttributeAtIndex", None, ptr, C.c_uint, ptr)
    bind("IsACallInst", ptr, ptr)
    bind("GetCalledValue", ptr, ptr)
    bind("IsAFunction", ptr, ptr)
    bind("TypeOf", ptr, ptr)
    bind("GetTypeKind", num, ptr)
    bind("GetOperand", ptr, ptr, C.c_uint)
    bind_api(bind)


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


def _keep_scalar(lib, context, module, names):
    """Apply a build-specific scalar policy after parsing the shared raw IR."""
    kind = lib.LLVMGetEnumAttributeKindForName(b'noimplicitfloat', len('noimplicitfloat'))
    if not kind:
        raise RuntimeError('LLVM lacks noimplicitfloat')
    scalar = lib.LLVMCreateEnumAttribute(context, kind, 0)
    for name in names:
        fn = lib.LLVMGetNamedFunction(module, name.encode('ascii'))
        if not fn or not lib.LLVMGetFirstBasicBlock(fn):
            raise ValueError(f'no definition for scalar function {name}')
        lib.LLVMAddAttributeAtIndex(fn, 0xffffffff, scalar)


def _check_effects(lib, module, target, simd):
    """Enforce the protocol boundary on actual instructions, including raw API inputs."""
    if target != 'wasm32' and simd is None:
        return

    def walk(first, following, parent):
        item = first(parent)
        while item:
            yield item
            item = following(item)

    attribute = (lib.LLVMGetEnumAttributeKindForName(b'noimplicitfloat', len('noimplicitfloat'))
                 if simd is not None else None)
    if simd is not None and not attribute:
        raise RuntimeError('LLVM lacks noimplicitfloat')

    def protected(fn):
        return lib.LLVMGetEnumAttributeAtIndex(fn, 0xffffffff, attribute)

    def vector(value):
        # LLVMVectorTypeKind and LLVMScalableVectorTypeKind in LLVM 19.
        return lib.LLVMGetTypeKind(lib.LLVMTypeOf(value)) in (13, 17)

    for fn in walk(lib.LLVMGetFirstFunction, lib.LLVMGetNextFunction, module):
        scalar = simd is not None and protected(fn)
        for bb in walk(lib.LLVMGetFirstBasicBlock, lib.LLVMGetNextBasicBlock, fn):
            for inst in walk(lib.LLVMGetFirstInstruction, lib.LLVMGetNextInstruction, bb):
                store = lib.LLVMIsAStoreInst(inst)
                mem = store or lib.LLVMIsALoadInst(inst)
                atomic = (lib.LLVMIsAAtomicCmpXchgInst(inst) or lib.LLVMIsAAtomicRMWInst(inst)
                          or lib.LLVMIsAFenceInst(inst) or (mem and lib.LLVMGetOrdering(inst)))
                if target == 'wasm32' and atomic:
                    raise ValueError("wasm32 profile is single-threaded; atomic instructions are disabled")
                if simd is None:
                    continue
                if (atomic or (mem and lib.LLVMGetVolatile(inst))) and not scalar:
                    raise ValueError('SIMD requires protected protocol IR from llvm_ir(simd=True)')
                if scalar:
                    if vector(inst) or any(vector(lib.LLVMGetOperand(inst, i))
                                           for i in range(lib.LLVMGetNumOperands(inst))):
                        raise ValueError('vector instruction in a protected function')
                    if lib.LLVMIsACallInst(inst):
                        called = lib.LLVMGetCalledValue(inst)
                        if not lib.LLVMIsAFunction(called) or (
                                lib.LLVMGetFirstBasicBlock(called) and not protected(called)):
                            raise ValueError('unprotected callee in a protocol function')


def emit(ir: str, target: str, kind: str = "asm", opt: int = 2, *,
         pic: bool = False, simd: str | None = None, no_builtins: bool = False) -> bytes:
    """Parse IR, configure the target, verify and optionally optimize, then emit."""
    with _target_scope(target):
        return _outputs(ir, target, (kind,), opt, pic, simd, no_builtins=no_builtins)[kind]


def emit_bundle(ir: str, target: str, opt: int = 2, *, pic: bool = False,
                simd: str | None = None, keep_scalar=(), loop_counts=None,
                no_builtins: bool = False, wasm_exports=(), wasm_no_tables=False) -> dict[str, bytes]:
    """Produce all three views of one verified, optimized module."""
    with _target_scope(target):
        return _outputs(ir, target, ("ir", "asm", "obj"), opt, pic, simd, keep_scalar, loop_counts,
                        no_builtins=no_builtins, wasm_exports=wasm_exports, wasm_no_tables=wasm_no_tables)


def _outputs(ir, target, kinds, opt, pic, simd, keep_scalar=(), loop_counts=None, *,
             trace_passes=False, no_builtins=False, wasm_exports=(), wasm_no_tables=False):
    if type(wasm_no_tables) is not bool or (wasm_no_tables and not wasm_exports):
        raise ValueError('table-free lowering requires a Wasm host export')
    if (type(wasm_exports) is not tuple
            or (wasm_exports and target != 'wasm32')
            or any(type(pair) is not tuple or len(pair) != 2 or any(
                type(s) is not str or not s or not s.isascii() or '\0' in s for s in pair
            ) for pair in wasm_exports)
            or any(len(set(names)) != len(names) for names in zip(*wasm_exports))):
        raise ValueError('expected distinct function and export names for wasm32')
    if type(no_builtins) is not bool:
        raise ValueError('no_builtins must be a boolean')
    if not isinstance(ir, str) or not ir.strip() or "\0" in ir:
        raise ValueError("Expected non-empty textual IR without NUL characters")
    profile = target_profile(target, simd)
    if loop_counts is not None and (type(loop_counts) is not dict or loop_counts):
        raise ValueError('loop_counts must be an empty dictionary')
    if (type(keep_scalar) is not tuple or
            not all(type(name) is str and name and name.isascii() and '\0' not in name
                    for name in keep_scalar) or (keep_scalar and simd is None)):
        raise ValueError('keep_scalar expects a tuple of function symbols in a SIMD profile')
    if any(kind not in ("ir", "asm", "obj") for kind in kinds):
        raise ValueError("Output kind must be ir, asm or obj")
    if type(opt) is not int or opt not in range(4):
        raise ValueError("Optimization level must be an integer from 0 to 3")
    if type(pic) is not bool or (pic and target == "wasm32"):
        raise ValueError("pic must be a boolean and is only supported for ELF targets")

    preserve_uses = target == "riscv64" and opt > 0 and "!llvm.loop " in ir
    with _LOCK:
        lib = _library()
        _initialize(profile.backend)
        if preserve_uses:
            _initialize_uses(lib)
        if loop_counts is not None:
            _initialize_cfg(lib)
        if simd is not None:
            _initialize_simd(lib)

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
        if target != "wasm32" or no_builtins or wasm_no_tables:
            function = lib.LLVMGetFirstFunction(mod)
            while function:
                if lib.LLVMGetFirstBasicBlock(function):
                    if target != "wasm32" or wasm_no_tables:
                        lib.LLVMAddTargetDependentFunctionAttr(function, b"no-jump-tables", b"true")
                    if no_builtins:
                        # A target preference only. Check actual dependencies on the object.
                        lib.LLVMAddTargetDependentFunctionAttr(function, b"no-builtins", b"")
                function = lib.LLVMGetNextFunction(function)

        def verify(module):
            # LLVMReturnStatusAction = 2; never request abort-on-error.
            check(lib.LLVMVerifyModule(module, 2, C.byref(error)), error, "verification")

        verify(mod)
        if wasm_exports:
            # Keep the front ends' shared raw IR immutable. Apply the named
            # ABI attributes to actual definitions before the target passes.
            for name, public in wasm_exports:
                function = lib.LLVMGetNamedFunction(mod, name.encode('ascii'))
                if not function or not lib.LLVMGetFirstBasicBlock(function):
                    raise ValueError(f'no definition for Wasm export {name}')
                lib.LLVMAddTargetDependentFunctionAttr(
                    function, b'wasm-export-name', public.encode('ascii')
                )
            verify(mod)
        if loop_counts is not None:
            initial_edges=_backedges(lib,mod)
        if keep_scalar:
            _keep_scalar(lib, context, mod, keep_scalar)
            verify(mod)
        _check_effects(lib, mod, target, simd)
        if simd is not None and opt >= 2 and 'phi i' in ir:
            from reductions import vectorize
            if vectorize(lib, context, mod, profile=resolve_simd(target, simd)):
                verify(mod)
        if opt:
            opts = lib.LLVMCreatePassBuilderOptions()
            cleanup.callback(lib.LLVMDisposePassBuilderOptions, opts)
            if trace_passes:
                # Only the isolated diagnostic worker enables pass logging.
                _binder(lib)("PassBuilderOptionsSetDebugLogging", None, C.c_void_p, C.c_int)(opts, 1)
            if simd is not None and opt >= 2:
                # SLP sees expanded statements. The loop vectorizer also
                # gets an opportunity when a checked backedge is preserved.
                lib.LLVMPassBuilderOptionsSetSLPVectorization(opts, 1)
                lib.LLVMPassBuilderOptionsSetLoopVectorization(opts, 1)
            pipeline = f"default<O{opt}>".encode("ascii")
            issue = lib.LLVMRunPasses(mod, pipeline, tm, opts)
            if issue:
                msg = lib.LLVMGetErrorMessage(issue)
                cleanup.callback(lib.LLVMDisposeErrorMessage, msg)
                raise RuntimeError("LLVM pass failure: " + C.string_at(msg).decode("utf-8", "replace"))
            verify(mod)
            if simd is not None:
                _check_effects(lib, mod, target, simd)

        if loop_counts is not None:
            final_edges=_backedges(lib,mod)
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
                if preserve_uses:
                    _restore_use_order(lib, mod, unit)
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
        if loop_counts is not None:
            loop_counts.update(raw=initial_edges,target=final_edges)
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


def disassemble(code: bytes, target: str, address: int = 0, *, simd: str | None = None, fp: bool = False):
    """Return (section address, instruction bytes, LLVM text) for one ELF symbol."""
    if target not in TARGETS or target == 'wasm32':
        raise ValueError('disassembly requires a native target')
    profile = target_profile(target, simd)
    if fp:
        from floatlower import features as fp_features
        extra = fp_features(target, simd=simd is not None).encode('ascii')
        if extra and extra != profile.features:
            profile = replace(profile, features=b','.join(filter(None, (profile.features, extra))))
    return _decode(code, profile, address)


def wasm_instructions(body: bytes, *, simd: str):
    """Decode a function's instructions only, after the Wasm locals prefix."""
    return _decode(body, target_profile('wasm32', simd), 0)


def _decode(code, profile, address):
    with _LOCK:
        lib = _disassembler(profile.backend)
    context = lib.LLVMCreateDisasmCPUFeatures(profile.triple, profile.cpu, profile.features,
                                              None, 0, None, None)
    if not context:
        raise RuntimeError(f'cannot create {profile.backend} disassembler')
    try:
        buf = C.create_string_buffer(code)
        out = C.create_string_buffer(1024)
        instructions = []
        pos = 0
        while pos < len(code):
            size = lib.LLVMDisasmInstruction(context, C.byref(buf, pos), len(code) - pos,
                                             address + pos, out, len(out))
            if not 0 < size <= len(code) - pos:
                raise RuntimeError(f'undecodable {profile.backend} instruction at {address + pos:#x}')
            text = ' '.join(out.value.decode('utf-8').split())
            instructions.append((address + pos, code[pos:pos + size], text))
            pos += size
        return instructions
    finally:
        lib.LLVMDisasmDispose(context)
