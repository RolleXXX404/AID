"""Independent CGLS transition, refusal and erasure checks on each target."""

import argparse
from hashlib import sha256
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from abi import describe, interface
from abi_peer import compare
from aidllvm import emit_bundle, SIMD_FEATURES, TARGETS
from bundle import generate
from check import compile_source, compile_with_proofs
from flowcheck import verify_graph
from objectinfo import require
from postcheck import group_claims
from proof_profile import Session
from verification.arithmetic.packed import FAST, FUSED
from verification.c11 import exercise
from verification.native import native_target
from verification.tomography import LIB
from verification.tomography_machine import checked


def source(width):
    items = ('geometry', 'solver_types', 'forward', 'adjoint', 'solver_steps', 'solver')
    return f'use f{width} as Real;\n' + '\n'.join(
        (LIB / (part + '.aid')).read_text('ascii') for part in items
    )


def control(text):
    def trim(m):
        kind, body = m.groups()
        if kind == 'invariant':
            return 'invariant [' + body.split(',', 1)[0].strip() + ']'
        return 'ensures [result <= RAY_COUNT]' if body.strip().startswith('result <= RAY_COUNT,') else ''

    result = re.sub(r'\b(ensures|invariant)\s*\[(.*?)\](?=\s*\{(?![^\n]*\}))', trim, text, flags=re.S)
    require(
        result.count('invariant [') == text.count('invariant [')
        and result.count('ensures [') == 1
        and not re.search(r'\ball \w+ in ', result),
        'incorrect proof erasure',
    )
    return result


def budgets(module):
    earlier = {}
    for name, p in module.procs.items():
        check = verify_graph(p, module.graphs[name], module.target, earlier)
        if p.internal:
            earlier[name] = check
        else:
            print(
                'PASS budget',
                name,
                'depth',
                check.budget[0],
                'calls',
                check.budget[1],
                'steps',
                check.steps,
                flush=True,
            )
            require(check.budget[1] <= 65536 and check.steps <= 16777216, 'missing work bound')


def run(folder, w, targets):
    text = source(w)
    minimal = control(text)
    print('source', w, sha256(text.encode()).hexdigest(), flush=True)
    reference_abi = None
    for target in targets:
        module, proofs = compile_with_proofs(text, target, loops='keep')
        reference = compile_source(minimal, target, loops='keep')
        if reference_abi is None:
            budgets(module)
            spec = describe(module)
            require(
                len(spec['workspaces']) == 1
                and spec['workspaces'][0]['bytes'] == (2752512 if w == 32 else 5111808),
                'incorrect workspace capacity',
            )
            require(len(proofs) == 14 and sum(p.conditions for p in proofs) == 151, 'missing proof')
            reference_abi = interface(module)
        else:
            compare(module, reference_abi)
        types = '\ntypedef float Real;\n' if w == 32 else '\ntypedef double Real;\n'
        (folder / 'numbers.h').write_text(interface(module, 'target-c') + types, encoding='ascii')
        for profile in [None, *(p for p, (arch, _) in SIMD_FEATURES.items() if arch == target)]:
            print('checking', w, target, profile, flush=True)
            raw = checked(text, module, profile)
            plain = checked(minimal, reference, profile)
            require(raw == plain, 'a proof changed the unoptimized IR')
            header = next(line for line in raw.splitlines() if '@advance(' in line)
            require(
                header.count('ptr') == 3 and header.count('noalias') == 3 * bool(profile),
                'expected three exclusive external objects',
            )
            for level in (2, 3) if profile else range(4):
                files, report = generate(
                    module, text.encode(), level, target != 'wasm32', simd=profile, no_builtins=True
                )
                compare(module, files['abi.json'], simd=profile)
                other = emit_bundle(plain, target, level, simd=profile, no_builtins=True)
                require(
                    files['raw.ll'] == raw.encode()
                    and all(
                        files[k] == other[v]
                        for k, v in [('target.ll', 'ir'), ('module.s', 'asm'), ('module.o', 'obj')]
                    ),
                    'proof changes object',
                )
                require(not FAST.search(other['ir']) and not FUSED.search(other['asm']), 'changed FP law')
                require(
                    not any(
                        term in other['ir']
                        for term in (
                            b'alloca',
                            b'@malloc',
                            b'@llvm.memcpy',
                            b'@llvm.memmove',
                            b'@llvm.memset',
                            b'ordinal',
                            b'rounded',
                        )
                    ),
                    'unexpected memory operation',
                )
                require(not report['undefined_symbols'], 'unexpected external dependencies')
                path = folder / 'checked.o'
                path.write_bytes(other['obj'])
                exercise(
                    folder,
                    target,
                    [path],
                    True,
                    native_target(),
                    driver=Path(__file__).with_suffix('.c'),
                    fp=True,
                    simd=profile,
                )
                print(
                    'PASS pair',
                    w,
                    target,
                    profile,
                    level,
                    len(other['obj']),
                    sha256(other['obj']).hexdigest(),
                    flush=True,
                )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target', choices=TARGETS)
    args = parser.parse_args()
    with TemporaryDirectory() as work, Session(), group_claims(8):
        for w in (32, 64):
            run(Path(work), w, [args.target] if args.target else TARGETS)


if __name__ == '__main__':
    main()
