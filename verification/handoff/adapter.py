"""Bind a checked schedule to an independently compiled, finite C11 entry.

Only the IR obtained here from Clang is fed to LLVM.  No C code is run.
The checked bytes precede optimization of calls and accesses.
"""

from contextlib import ExitStack
import ctypes as C
from dataclasses import dataclass
from hashlib import sha256
import re
import shutil
import subprocess

from abi import C_RESERVED, arguments
from aidllvm import TARGETS, _library
from mutation_model import Inconclusive

from . import Call, Stage, Stop, require, verify
from .adapter_ir import compare

LIMIT = 65536
FLAGS = {
    'aarch64': ('-mgeneral-regs-only', '-mstrict-align'),
    'riscv64': ('-march=rv64ima', '-mabi=lp64', '-mno-relax'),
    'x86_64': (),
    'wasm32': (),
}


@dataclass(frozen=True)
class Evidence:
    ir: str
    report: dict
    flow: dict


def read_entry(path):
    with path.open('rb') as stream:
        data = stream.read(LIMIT + 1)
    if len(data) > LIMIT:
        raise Inconclusive('C adapter budget exceeded')
    return data


def exit_codes(pairs):
    codes = {}
    for pair in pairs:
        label, sep, word = pair.rpartition('=')
        require(
            sep
            and label
            and label not in codes
            and re.fullmatch(r'0|[1-9][0-9]{0,9}', word)
            and int(word) < 2**32,
            'expected a unique label and a u32 value in --exit-code LABEL=VALUE',
        )
        codes[label] = int(word)
    return codes


def prepare(plan, units, exits, data):
    """Fix the ABI before reading the body. No macros, includes or other declarations."""
    if len(plan.steps) > 256 or len(plan.areas) > 64 or len(data) > LIMIT:
        raise Inconclusive('C adapter budget exceeded')
    if not all(isinstance(s, (Call, Stop)) for s in plan.steps):
        raise Inconclusive('C adapter supports only call and stop steps')
    require(
        set(exits) == {s.label for s in plan.steps if isinstance(s, Stop)}
        and all(type(v) is int and 0 <= v < 2**32 for v in exits.values())
        and len(set(exits.values())) == len(exits),
        'supply a distinct u32 exit code for every stop',
    )
    stages = {s.stage for s in plan.steps if isinstance(s, Call)}
    names = {a.name for a in plan.areas}
    functions = {s.symbol for s in stages}
    keywords = C_RESERVED | {'uint32_t', 'uint64_t', 'handoff'}
    require(
        not names & functions
        and not (names | functions) & keywords
        and all(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]{0,127}', n) for n in names | functions)
        and not any(n.startswith(('atomic_', 'memory_order_')) for n in functions),
        'C adapter needs distinct plain identifiers',
    )
    declarations = {}
    results = {}
    for stage in sorted(stages, key=lambda x: (x.symbol, x.accepted)):
        name = stage.symbol
        source, module = units[name]
        require(Stage.bind(source, module, name, stage.accepted) == stage, 'different adapter callee')
        if name in declarations:
            continue
        proc = module.exports[name]
        width = proc.result
        results[name] = width
        params = ', '.join(arg.c() for arg in arguments(proc)) or 'void'
        declarations[name] = f'extern uint{width}_t {name}({params});'
    signature = ', '.join(
        ('' if area.writable else 'const ') + f'uint{area.width}_t *{area.name}' for area in plan.areas
    )
    text = data.decode('ascii')
    header, brace, body = text.partition('{')
    expected = f'uint32_t handoff({signature})'
    tokens = r'[A-Za-z0-9_]+|[^\s]'
    require(brace and re.findall(tokens, header) == re.findall(tokens, expected), f'expected {expected}')
    require(
        re.fullmatch(r'[A-Za-z0-9_(){}+,;=!\[\] \r\n\t]*', body)
        and not re.search(r'\+\+|(?<![!=])=(?!=)', body)
        and set(re.findall(r'\b[A-Za-z_][A-Za-z0-9_]*', body))
        <= names | functions | {'return', 'if', 'else'},
        'outside the direct C call profile',
    )
    prelude = '\n'.join(
        (
            'typedef __UINT32_TYPE__ uint32_t;',
            'typedef __UINT64_TYPE__ uint64_t;',
            *declarations.values(),
            '',
        )
    )
    return prelude.encode('ascii') + data, results


def promote(raw):
    """LLVM verification on both sides of mem2reg. This pass only removes private spills."""
    lib = _library()
    with ExitStack() as stack:
        context = lib.LLVMContextCreate()
        stack.callback(lib.LLVMContextDispose, context)
        mod, error = C.c_void_p(), C.c_void_p()

        def check(failed):
            if error.value:
                lib.LLVMDisposeMessage(error)
                error.value = None
            if failed:
                raise Inconclusive('could not verify Clang IR')

        buf = lib.LLVMCreateMemoryBufferWithMemoryRangeCopy(raw, len(raw), b'handoff.ll')
        check(lib.LLVMParseIRInContext(context, buf, C.byref(mod), C.byref(error)))
        stack.callback(lib.LLVMDisposeModule, mod)
        check(lib.LLVMVerifyModule(mod, 2, C.byref(error)))
        opts = lib.LLVMCreatePassBuilderOptions()
        stack.callback(lib.LLVMDisposePassBuilderOptions, opts)
        issue = lib.LLVMRunPasses(mod, b'mem2reg', None, opts)
        if issue:
            lib.LLVMDisposeErrorMessage(lib.LLVMGetErrorMessage(issue))
            raise Inconclusive('could not promote private spills')
        check(lib.LLVMVerifyModule(mod, 2, C.byref(error)))
        ptr = lib.LLVMPrintModuleToString(mod)
        stack.callback(lib.LLVMDisposeMessage, ptr)
        return C.string_at(ptr).decode('ascii')


def bind_adapter(plan, contract, units, exits, data):
    flow = verify(plan, contract)
    source, results = prepare(plan, units, exits, data)
    target = contract.calls[0][1].target
    clang = shutil.which('clang-19')
    if not clang:
        raise Inconclusive('clang-19 is required to verify the C adapter')
    flags = [
        '--no-default-config',
        '--target=' + TARGETS[target].triple.decode(),
        *FLAGS[target],
        '-std=c11',
        '-ffreestanding',
        '-nostdinc',
        '-fno-builtin',
        '-fno-stack-protector',
        '-Wall',
        '-Wextra',
        '-Werror',
        '-pedantic-errors',
        '-fno-discard-value-names',
        '-O0',
        '-Xclang',
        '-disable-O0-optnone',
        '-S',
        '-emit-llvm',
        '-x',
        'c',
        '-',
        '-o',
        '-',
    ]
    proc = subprocess.run([clang, *flags], input=source, capture_output=True, timeout=30)
    if proc.returncode:
        raise Inconclusive('C adapter compilation failed: ' + proc.stderr[:512].decode('utf-8', 'replace'))
    if len(proc.stdout) > 4 * 1024 * 1024:
        raise Inconclusive('C adapter IR budget exceeded')
    try:
        ir = promote(proc.stdout)
    except RuntimeError as error:
        raise Inconclusive('LLVM 19.1 required to verify the adapter') from error
    binding = compare(ir, plan, target, results, exits)
    return Evidence(
        ir,
        dict(
            profile='aid.handoff.c11.v1',
            target=target,
            exits=exits,
            source_sha256=sha256(data).hexdigest(),
            translation_unit_sha256=sha256(source).hexdigest(),
            clang_sha256=sha256(proc.stdout).hexdigest(),
            ir_sha256=sha256(ir.encode('ascii')).hexdigest(),
            clang_flags=flags,
            binding=binding,
        ),
        flow,
    )
