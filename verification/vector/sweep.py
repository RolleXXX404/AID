"""Differential checks of generated folds against the AID interpreter.

Optional longer test. Use python3 -B -m verification.vector.sweep --rust
with the same tools as verify.py --cross. No external fixtures.
"""

import argparse
from hashlib import sha256
from pathlib import Path
from random import Random
import shutil
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import SIMD_DEFAULTS, SIMD_FEATURES, emit_bundle
from audit import closed
from check import compile_source
from model import run
from objectinfo import inspect_elf, require
from simd import machine_evidence
from verification.cross import FLAGS
from verification.frontend import ROOT, checked_ir
from verification.native import native_target
from verification.vector.checks import CFLAGS, FREESTANDING

LENGTHS = (1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 24, 31, 32, 33, 63, 64)
COUNT = 128


def variants():
    for width in (32, 64):
        for i, n in enumerate(LENGTHS):
            word = f'((x +% i) ^ {1 << (width - 1)})'
            yield width, n, word, i % 2, i % 3, False
    # In several cases different lanes use different shift amounts.
    # A shift by 31 is as legal as one by zero. No dynamic shift can match.
    for k in range(32):
        factor = f'(((x >> 16) & {(1 << (k % 16 + 1)) - 1}) +% 1)'
        product = f'((x & 65535) *% {factor})'
        yield 32, 16 + k % 3, f'(({product} << {k}) ^ i)', k % 2, (k // 2) % 3, False
    for extra in (
        '<< i',
        '>> i',
        '| (i << 28)',
        '+% 0x7fffffff',
        '-% i',
        '^ 0x80000000',
        '*% 17',
        '^ best',
    ):
        product = '((x & 65535) *% ((x >> 16) & 127))'
        yield 32, 16, f'({product} {extra})', 0, 1, 'best' in extra


def suite():
    specs = []
    for i, (width, n, value, minimum, depth, serial) in enumerate(variants()):
        lo = 0 if n == 64 or i % 2 == 0 else 1
        comparison = ('v < best', 'best >= v') if minimum else ('v > best', 'best <= v')
        body = f'let v={value}; if {comparison[(i // 2) % 2]} {{ best=v; }}'
        if depth:
            body = 'if (x & 8) == 0 { ' + body + ' }'
        if depth == 2:
            body = 'if x > 3 { ' + body + ' }'
        seed = (1 << width) - 7 if minimum else (1 << (width - 1) if i % 7 == 0 else 5)
        symbol = f'case{i}'
        text = f"""proc {symbol}(data:loan view<u{width},64>)->u{width} uses [read(data)] {{
    let mut best:u{width}={seed};
    for i in {lo}..{lo + n} {{ let x=data[i]; {body} }}
    return best;
}}"""
        specs.append((symbol, width, text, not serial and n * width >= 128))
    return specs


def vectors(width):
    generator = Random(1701 + width)
    top = (1 << width) - 1
    edges = (
        0,
        1,
        7,
        8,
        15,
        16,
        65535,
        65536,
        0x7FFFFFFF,
        0x80000000,
        top >> 1,
        (top >> 1) + 1,
        top - 1,
        top,
    )
    for x in edges:
        yield [x] * 64
    for i in range(COUNT - len(edges)):
        if i < 64:
            yield [top if j == i else 0 for j in range(64)]
        elif i % 2:
            yield [generator.choice(edges) for _ in range(64)]
        else:
            yield [generator.getrandbits(width) for _ in range(64)]


def harness(specs, module):
    rows = {w: list(vectors(w)) for w in (32, 64)}
    lines = ['#include <stdint.h>']
    calls = []

    def numbers(values):
        return '{' + ','.join(f'{v}ULL' for v in values) + '}'

    for w, data in rows.items():
        lines.append(f'static const uint{w}_t data{w}[][64]={{')
        lines.extend(numbers(line) + ',' for line in data)
        lines.append('};')
    for idx, (name, w, _, _) in enumerate(specs):
        expected = [run(module, name, [row])['result'] for row in rows[w]]
        lines.append(f'extern uint{w}_t {name}(const uint{w}_t *);')
        lines.append(f'static const uint{w}_t expected{idx}[]={numbers(expected)};')
        calls.append(f'if ({name}(data{w}[i])!=expected{idx}[i]) return {idx + 1};')
    lines.extend(
        [
            'int test_cases(void){',
            f'for (unsigned i=0;i<{COUNT};++i){{',
            *calls,
            '}return 0;}',
            '#ifndef __wasm__',
            'int main(void){return test_cases();}',
            '#endif',
        ]
    )
    return '\n'.join(lines) + '\n'


def execute(work, compiler, target, profile, host):
    def command(*args, input=None):
        result = subprocess.run(args, input=input, cwd=work, timeout=90)
        require(not result.returncode, f'{profile} command {args[0]} returned {result.returncode}')

    common = [compiler, *CFLAGS, *FREESTANDING]
    if target == 'wasm32':
        command(*common, '--target=wasm32', '-c', 'sweep.c', '-o', 'driver.o')
        command('wasm-ld', '--no-entry', '--export=test_cases', 'driver.o', 'folds.o', '-o', 'cases.wasm')
        command(
            'node',
            '-e',
            "const x=new WebAssembly.Module(require('fs').readFileSync(0));"
            'process.exit(new WebAssembly.Instance(x).exports.test_cases())',
            input=(work / 'cases.wasm').read_bytes(),
        )
        return 1
    command(
        *common,
        f'--target={target}-linux-gnu',
        *FLAGS[target],
        '-fno-pie',
        '-fuse-ld=lld',
        '-nostdlib',
        '-static',
        'sweep.c',
        ROOT / 'verification/cross.c',
        'folds.o',
        '-o',
        'cases',
    )
    binary = work / 'cases'
    closed(binary.read_bytes())
    cpus = {
        'neon': ['cortex-a53'],
        'sse2': ['qemu64,-pni,-ssse3,-sse4.1,-sse4.2,-avx,-avx2'],
        'avx2': ['max'],
        'rvv': [f'rv64,v=true,vlen={n},elen=64,vext_spec=v1.0' for n in (128, 256, 512)],
    }
    for cpu in cpus[profile]:
        command('qemu-' + target, '-cpu', cpu, binary)
    if host:
        command(binary)
    return len(cpus[profile]) + int(host)


def shared_library(work, host):
    """Keep declarations and caller fixed while changing only the shared library."""
    mode = SIMD_DEFAULTS[host]
    caller = Path(__file__).with_name('caller.rs')
    text = (
        caller.with_name('lanes.aid').read_text() + '\n' + (ROOT / 'examples/systems/simd.aid').read_text()
    )
    module = compile_source(text, host)
    ir = checked_ir(text, module, True, simd=mode)
    declarations = interface(module, 'rust')
    require(declarations == interface(module, 'rust', simd=mode), 'unexpected ABI change')
    (work / 'bindings.rs').write_text(declarations)
    shutil.copyfile(caller, work / 'caller.rs')
    for level in range(4):
        for keep in ((), ('bias7',)):
            obj = emit_bundle(ir, host, level, pic=True, simd=mode, keep_scalar=keep)['obj']
            closed(obj)
            rows = {}

            def observe(name, asm):
                rows[name] = machine_evidence(host, asm)

            inspect_elf(obj, host, {}, simd=mode, inspect_code=observe)
            if level >= 2:
                require(rows['mix8']['packed_opcodes'], 'missing SIMD in PIC object')
            if keep:
                require(not rows['bias7']['vector_instructions'], 'scalar exclusion lost in PIC object')
            (work / 'library.o').write_bytes(obj)
            subprocess.run(
                ['cc', '-shared', '-Wl,-z,text,-z,defs', 'library.o', '-o', 'libaid_sweep.so'],
                cwd=work,
                check=True,
                timeout=60,
            )
            if level == 0 and not keep:
                subprocess.run(
                    [
                        'rustc',
                        '--edition=2024',
                        '-Dwarnings',
                        '-O',
                        'caller.rs',
                        '-Lnative=.',
                        '-ldylib=aid_sweep',
                        '-Clink-arg=-Wl,-rpath,$ORIGIN',
                        '-o',
                        'caller',
                    ],
                    cwd=work,
                    check=True,
                    timeout=90,
                )
            subprocess.run([work / 'caller'], cwd=work, check=True, timeout=60)
    print(f'PASS {host} Rust caller, 8 PIC libraries O0-O3, 512 inputs x 5 functions each', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    args = parser.parse_args()
    cc = shutil.which('clang-19') or shutil.which('clang')
    require(cc, 'Clang required')
    specs = suite()
    text = '\n'.join(row[2] for row in specs)
    host = native_target()
    print(
        f'{len(specs)} functions, {COUNT} inputs each, Rust={args.rust}, host={host}, '
        f'source={sha256(text.encode()).hexdigest()}',
        flush=True,
    )
    calls = 0
    with TemporaryDirectory(prefix='aid-vector-sweep-') as tmp:
        work = Path(tmp)
        driver = harness(specs, compile_source(text, host))
        (work / 'sweep.c').write_text(driver, encoding='ascii')
        print(
            f'PASS interpreter {len(specs) * COUNT} results, driver={sha256(driver.encode()).hexdigest()}',
            flush=True,
        )
        for profile, (target, _) in SIMD_FEATURES.items():
            raw = checked_ir(text, compile_source(text, target), args.rust, simd=profile)
            for opt in (2, 3):
                product = emit_bundle(raw, target, opt, simd=profile)
                ir = product['ir'].decode()
                for symbol, _, _, folded in specs:
                    body = ir.split('@' + symbol + '(', 1)[1].split('}', 1)[0]
                    require(('aid.reduce:' in body) == folded, f'unexpected fold decision {symbol}')
                (work / 'folds.o').write_bytes(product['obj'])
                native = target == host and profile in ('neon', 'sse2')
                runs = execute(work, cc, target, profile, native)
                calls += runs * len(specs) * COUNT
                print(
                    f'PASS {profile} O{opt} executions={runs} matched_folds={sum(c[-1] for c in specs)}',
                    flush=True,
                )
        if args.rust:
            shared_library(work, host)
    print(f'PASS {calls} machine results match interpreter')
    print('exit 0')


if __name__ == '__main__':
    main()
