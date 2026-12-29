"""Audit the exact two retry sources and proof files sharing each O2 listing."""

import subprocess

from aidllvm import emit_bundle
from bundle import digest, generate, listing_path, review_fingerprint
from check import compile_source
from objectinfo import require
from verification.frontend import ROOT, RUST, checked_ir
from verification.listings import sources
from verification.proof import z3_api
from verification.system_contracts import replay

ORIGINAL = '3e48e22fa6d4a0a1088b75034f03cbb656bf0c477f7fa1ae061150abb5798ba5'
FAMILY = '2ca7c6ce4318dc6d3a069d8ad202b0b977043193b06935ec9897c1fb85f78b25'


def compare_contract(old, new, key):
    """The three indices are defined for all inputs and fit both word sizes."""
    if key == 'module.h':
        # The C include guard is derived from the exact header including comments.
        for data in (old, new):
            begin, define, body = data.split(b'\n', 2)
            guard = b'AID_HEADER_' + digest(body.removesuffix(b'\n#endif\n'))[:16].upper().encode()
            require(
                begin == b'#ifndef ' + guard and define == b'#define ' + guard, 'incorrect header guard'
            )
        old, new = (data.split(b'\n', 2)[2] for data in (old, new))
    for i in (1, 2, 3):
        term = f'observed(ready, ({i} - 1))'.encode()
        require(new.count(term) == 1, f'{key}: missing expanded clause {i}')
        new = new.replace(term, f'observed(ready, {i - 1})'.encode())
    require(old == new, f'{key}: unexpected difference beyond the three input-independent indices')


def audit(target, solver):
    rows = dict(sources())
    pairs = []
    for stem, expected in (('retry', ORIGINAL), ('retry_all', FAMILY)):
        program = rows[stem]
        require(digest(program.encode()) == expected, 'unexpected source')
        module = compile_source(program, target)
        ir = checked_ir(program, module, True)
        files, info = generate(module, program.encode(), 2, True)
        require(
            not info['undefined_symbols'] and len(info['object']['functions']) == 2,
            'missing symbol or import',
        )
        listing = listing_path('retry', target)
        require(files['module.s'] == (ROOT / listing).read_bytes(), 'changed listing')
        for symbol in info['object']['functions']:
            require(
                symbol['reference'] == listing and symbol['stack_frame_bytes'] is not None,
                'missing stack review',
            )
        queries = 0
        for proof in info['proofs']:
            name = proof['procedure']
            py = files[f'proof-{name}.smt2']
            require(digest(py) == proof['query_sha256'], 'missing proof')
            rs = subprocess.check_output(
                [RUST, 'prove', '-', '--proc', name, '--target', target, '--format', 'smt2'],
                input=program.encode(),
                timeout=60,
            )
            for script in (py, rs):
                replay(solver, script.decode('ascii'), proof['conditions'], False)
                queries += proof['conditions']
        pairs.append((ir, files, info))
        print(
            'PASS',
            target,
            stem,
            'replayed',
            queries,
            'UNSAT across two encoders, fingerprint',
            review_fingerprint(info),
            flush=True,
        )
    (first, old, before), (second, new, after) = pairs
    require(first == second and before['object'] == after['object'], 'changed lowering or symbols')
    require(before['files'].keys() == after['files'].keys(), 'artifact set changed')
    different = {k for k in before['files'] if old[k] != new[k]}
    contracts = {'module.h', 'module.rs', 'abi.json', 'flow.txt'}
    require(different == contracts | {'source.aid', 'proof-try_offer.smt2'}, 'unexplained artifact delta')
    for key in contracts:
        compare_contract(old[key], new[key], key)
    for level in range(4):
        require(
            emit_bundle(first, target, level) == emit_bundle(second, target, level), 'machine code drift'
        )
    print(
        'PASS',
        target,
        'same ABI, all four IR/assembly/ELF pairs, O2 symbols, stack and listing',
        flush=True,
    )


if __name__ == '__main__':
    lib = z3_api()
    for arch in ('aarch64', 'riscv64', 'x86_64'):
        audit(arch, lib)
