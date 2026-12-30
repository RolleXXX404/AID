"""Verify bundled workspace layouts and execute unchanged code with three client languages."""

import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from abi_peer import compare
from aidllvm import emit_bundle, SIMD_FEATURES, TARGETS
from bundle import generate
from check import compile_source, compile_with_proofs
from objectinfo import require
from postcheck import group_claims
from proof_profile import Session
from verification.buffers import erase
from verification.c11 import exercise
from verification.composition import replay_cost
from verification.frontend import ROOT, RUST, checked_ir
from verification.native import native_target

DRIVER = Path(__file__)
WORK = (ROOT / 'examples/systems/workspace.aid').read_text('ascii')


def flat():
    """The same five logical arguments at the internal call, without any group."""
    s = WORK[: WORK.index('workspace Work')] + WORK[WORK.index('internal proc') :]
    s = s.replace('unwritten(work)', '(unwritten(work_rows) && unwritten(work_dst))')
    s = s.replace('&mut work, delta', '&work_src,&work_tags,&mut work_rows,&mut work_dst, delta')
    for key in ('w', 'work'):
        s = s.replace(
            key + ': edit Work',
            f'{key}_src:loan buffer<u32,17>,{key}_tags:loan buffer<u64,3>,{key}_rows:edit buffer<Sample,16>,{key}_dst:edit buffer<u32,16>',
        )
        names = ['src', 'tags', 'rows', 'dst']
        s = s.replace(f'read({key})', ','.join(f'read({key}_{name})' for name in names))
        s = s.replace(f'write({key})', ','.join(f'write({key}_{name})' for name in names[2:]))
        s = re.sub(r'\b' + key + r'\.', key + '_', s)
    return s


def proof_cost(samples):
    for text in (WORK, flat()):
        _, proofs = compile_with_proofs(text)
        rows = {}
        for p in proofs:
            other = subprocess.check_output(
                [RUST, 'prove', '-', '--proc', p.procedure, '--format', 'smt2'],
                input=text.encode(),
                timeout=60,
            )
            for who, data in [('Python', p.query.encode()), ('Rust', other)]:
                rows[who, p.procedure] = data
                if text == WORK:
                    replay_cost(p.procedure, who, data, p, samples)
        if text == WORK:
            baseline = rows
        else:
            require(rows == baseline, 'pointer grouping changed a numerical or memory theorem')
    print('PASS identical proof files with a flat list of arguments in both front ends', flush=True)


def rust_caller(folder, files):
    (folder / 'module.rs').write_bytes(files['module.rs'])
    (folder / 'client.rs').write_bytes(DRIVER.with_suffix('.rs').read_bytes())
    subprocess.run(
        ['rustc', '--edition=2024', '-Dwarnings', 'client.rs', '-Clink-arg=checked.o', '-o', 'client'],
        cwd=folder,
        check=True,
        timeout=90,
    )
    subprocess.run([folder / 'client'], cwd=folder, check=True, timeout=15)
    print('PASS native Rust layout and complete state transitions', flush=True)


def wasm_host(folder, files):
    for name in ('module.wasm', 'module.mjs'):
        (folder / name).write_bytes(files[name])
    (folder / 'client.mjs').write_bytes(DRIVER.with_suffix('.mjs').read_bytes())
    subprocess.run(['node', 'client.mjs'], cwd=folder, check=True, timeout=30)
    print('PASS Node three arguments, last workspace byte at the end of guest memory', flush=True)


def aligned():
    declarations = []
    routines = []
    checks = []
    for n in (4, 8, 16, 32, 64):
        declarations.append(f"""struct Block{n} layout(size={n}, align={n}) {{ x:u32 at 0; }}
        workspace Table{n} {{ src:loan buffer<u32,1>; units:buffer<Block{n},3>; end:buffer<u32,2>; }}""")
        routines.append(f"""proc align{n}(w:edit Table{n})->u32 uses[read(w),write(w)] {{
            w.units[2].x=w.src[0]; w.end[1]=7;
            return w.units[2].x;
        }}""")
        checks.append(f"""
        _Static_assert(_Alignof(Aid_Table{n})=={n},"declared alignment lost");
        _Static_assert(offsetof(Aid_Table{n},units)=={n},"wrong start");
        _Static_assert(offsetof(Aid_Table{n},end)=={4 * n},"wrong end");
        static Aid_Table{n} obj{n};
        obj{n}.src[0]={n};
        if(align{n}(&obj{n})!={n} || obj{n}.units[2].x!={n} || obj{n}.end[1]!=7) return __LINE__;
        if(obj{n}.units[0].x || obj{n}.units[1].x || obj{n}.end[0]) return __LINE__;
        """)
    text = '\n'.join(declarations + routines)
    with TemporaryDirectory() as work:
        folder = Path(work)
        path = folder / 'checked.o'
        client = folder / 'abi.c'
        client.write_text(
            '#include "numbers.h"\nint test_abi(void){\n'
            + '\n'.join(checks)
            + 'return 0;}\n#ifndef __wasm32__\nint main(void){return test_abi();}\n#endif\n',
            encoding='ascii',
        )
        for target in TARGETS:
            m = compile_source(text, target)
            (folder / 'numbers.h').write_text(interface(m, 'target-c'), encoding='ascii')
            for profile in [None, *(p for p, (arch, _) in SIMD_FEATURES.items() if arch == target)]:
                ir = checked_ir(text, m, True, simd=profile)
                for level in (0, 3):
                    content = emit_bundle(ir, target, level, simd=profile, no_builtins=True)['obj']
                    path.write_bytes(content)
                    exercise(folder, target, [path], True, native_target(), driver=client, simd=profile)
                    print(
                        'PASS align 4 8 16 32 64',
                        target,
                        profile,
                        level,
                        sha256(content).hexdigest(),
                        flush=True,
                    )


def machine():
    minimal = re.sub(r'invariant \[.*?\](?=\s*\{)', 'invariant [i<=16]', erase(WORK), flags=re.S)
    require(
        minimal.count('requires') == 1 and 'all ' not in minimal and 'ensures' not in minimal, 'bad control'
    )
    with TemporaryDirectory() as work, Session(), group_claims(8):
        folder = Path(work)
        path = folder / 'checked.o'
        for target in TARGETS:
            m = compile_source(WORK, target, loops='keep')
            ref = compile_source(minimal, target, loops='keep')
            (folder / 'numbers.h').write_text(interface(m, 'target-c'), encoding='ascii')
            for profile in [None, *(p for p, (arch, _) in SIMD_FEATURES.items() if arch == target)]:
                raw = checked_ir(WORK, m, True, simd=profile)
                control = checked_ir(minimal, ref, True, simd=profile)
                require(raw == control and 'alloca' not in raw and 'memcpy' not in raw, 'runtime copy')
                header = next(line for line in raw.splitlines() if '@advance(' in line)
                require(
                    header.count('ptr') == 2 and header.count('noalias') == 2 * bool(profile),
                    'wrong public parameter count or alias promises',
                )
                for level in (2, 3) if profile else range(4):
                    files, report = generate(
                        m,
                        WORK.encode(),
                        level,
                        target != 'wasm32',
                        simd=profile,
                        no_builtins=True,
                        wasm_export=('advance',) if target == 'wasm32' else (),
                    )
                    compare(m, files['abi.json'], simd=profile)
                    require('workspaces.py' in report['compiler_sha256'], 'missing compiler dependency')
                    other = emit_bundle(
                        control,
                        target,
                        level,
                        simd=profile,
                        no_builtins=True,
                        wasm_exports=(('advance', 'advance'),) if target == 'wasm32' else (),
                    )
                    require(
                        all(
                            files[key] == other[k]
                            for key, k in [('target.ll', 'ir'), ('module.s', 'asm'), ('module.o', 'obj')]
                        ),
                        'proof changes object',
                    )
                    path.write_bytes(other['obj'])
                    exercise(
                        folder,
                        target,
                        [path],
                        True,
                        native_target(),
                        driver=DRIVER.with_suffix('.c'),
                        simd=profile,
                    )
                    if target == native_target() and level == 3 and profile is None:
                        rust_caller(folder, files)
                    if target == 'wasm32':
                        stripped, _ = generate(
                            ref,
                            minimal.encode(),
                            level,
                            False,
                            simd=profile,
                            no_builtins=True,
                            wasm_export=('advance',),
                        )
                        require(
                            files['module.wasm'] == stripped['module.wasm'], 'changed linked Wasm image'
                        )
                        wasm_host(folder, files)
                    print(
                        'PASS pair',
                        target,
                        profile,
                        level,
                        len(other['obj']),
                        sha256(other['obj']).hexdigest(),
                        flush=True,
                    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--samples', type=int)
    modes.add_argument('--aligned', action='store_true')
    args = parser.parse_args()
    if args.aligned:
        aligned()
    elif args.samples is not None:
        require(args.samples > 0, 'expected a positive sample count')
        proof_cost(args.samples)
    else:
        machine()


if __name__ == '__main__':
    main()
