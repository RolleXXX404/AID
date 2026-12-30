"""Verify induction, retained backedges and the exact boundary of every chunk."""

import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from abi import describe, interface
from aidllvm import TARGETS, emit_bundle
from bundle import generate
from check import compile_with_proofs
from objectinfo import require
from postcheck import group_claims
from verification.blocks import checked
from verification.buffers import erase
from verification.c11 import exercise
from verification.composition import replay_cost
from verification.frontend import ROOT, RUST
from verification.native import native_target

EXAMPLES = ROOT / 'examples'
IMAGE = (EXAMPLES / 'arithmetic/chunks.aid').read_text('ascii')
PAGES = (EXAMPLES / 'systems/chunks.aid').read_text('ascii')
NESTED = Path(__file__).with_suffix('.aid').read_text('ascii')


def sweep(samples):
    for count in (1, 4, 16, 64, 256, 576, 65536):
        text = IMAGE.replace('36864', str(count * 64))
        m, (_, proof) = compile_with_proofs(text, loops='keep')
        data = subprocess.check_output(
            [RUST, 'prove', '-', '--proc', 'process_image', '--format', 'smt2'],
            input=text.encode(),
            timeout=60,
        )
        require(describe(m)['procedures'][0]['call_limit'] == count, 'wrong call budget')
        for tag, query in [('Python', proof.query.encode()), ('Rust', data)]:
            require(
                query.count(b'check-sat') == 2
                and len(query) < 5000
                and b'Array' not in query
                and b'forall' not in query
                and b'exists' not in query,
                'unexpected induction expansion',
            )
            replay_cost(f'blocks={count}', tag, query, proof, samples)


def execute(folder, text, w, target, level, ir, m):
    files = emit_bundle(ir, target, level)
    path = folder / 'checked.o'
    path.write_bytes(files['obj'])
    typename = 'float' if w == 32 else 'double'
    (folder / 'numbers.h').write_text(
        f'typedef {typename} TestReal;\n' + interface(m, 'target-c'), encoding='ascii'
    )
    exercise(
        folder, target, [path], True, native_target(), driver=Path(__file__).with_suffix('.c'), fp=True
    )
    if target == 'wasm32':
        with group_claims(8):
            built, report = generate(
                m, text.encode(), level, False, wasm_export=('process_image', 'stamp', 'checksum')
            )
        require(
            any(row['kind'] == 'chunks' and row['maximum'] == 576 for row in report['loops']['decisions']),
            'missing traversal in loop report',
        )
        for name in ('module.mjs', 'module.wasm'):
            (folder / name).write_bytes(built[name])
        js = Path(__file__).with_suffix('.mjs').read_text('ascii')
        subprocess.run(['node', '--input-type=module', '-e', js], cwd=folder, check=True, timeout=60)
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--samples', type=int)
    parser.add_argument('--target', choices=TARGETS)
    args = parser.parse_args()
    if args.samples is not None:
        require(not args.target and 1 <= args.samples <= 100, 'expected 1..100 samples with no target')
        sweep(args.samples)
        return
    with TemporaryDirectory() as work:
        for w in (32, 64):
            text = IMAGE.replace('f32', f'f{w}') + PAGES + NESTED
            for target in [args.target] if args.target else TARGETS:
                for mode in ('expand', 'keep', '4'):
                    module, ir, proofs = checked(text, target, mode)
                    _, plain, _ = checked(erase(text), target, mode)
                    require(
                        ir == plain and len(proofs) == 3 and describe(module)['version'] == 6,
                        'changed semantics',
                    )
                    require(
                        not any(term in ir for term in ('alloca', 'memcpy', 'memmove', 'malloc')),
                        'implicit allocation or copy',
                    )
                    require(
                        sum('call ' in line and '@aid.fn.normalize(' in line for line in ir.splitlines()) == 1
                        and ', 576\n' in ir,
                        'normalizer or backedge count changed',
                    )
                    for level in range(4):
                        files = execute(Path(work), text, w, target, level, ir, module)
                        require(files == emit_bundle(plain, target, level), 'postconditions affect target')
                        obj = files['obj']
                        print(
                            f'PASS {target} f{w} loops={mode} O{level} {len(obj)} bytes {sha256(obj).hexdigest()}',
                            flush=True,
                        )


if __name__ == '__main__':
    main()
