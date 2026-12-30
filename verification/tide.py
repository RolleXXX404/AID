"""Reproduce the external Tide workload on a disposable local copy."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess

from objectinfo import require
from verification.frontend import RUST
from verification.native import native_target

MANIFEST = '1eb1ee2f9cd71aa0b705494891b9295f58cb1cf3a546e2da588599586586ee30'
TARGETS = ('aarch64', 'riscv64', 'x86_64', 'wasm32')


def contents(source):
    raw = (source / 'SHA256SUMS').read_bytes()
    require(sha256(raw).hexdigest() == MANIFEST, 'expected Tide at d0fb9c7')
    lines = raw.decode().splitlines()
    require(len(lines) == 321, 'unexpected inventory')
    for line in lines:
        digest, name = line.split('  ', 1)
        path = source / name
        require(path.resolve().is_relative_to(source) and not path.is_symlink(), 'unexpected path')
        binary = path.read_bytes()
        require(sha256(binary).hexdigest() == digest, f'unexpected contents of {name}')
        yield Path(name), binary


def change(path, old, new):
    text = path.read_text('utf-8')
    require(text.count(old) == 1, f'missing or ambiguous anchor in {path.name}')
    path.write_text(text.replace(old, new), 'utf-8')


def prepare(source, dest):
    require(not dest.resolve().is_relative_to(source), 'use a separate work directory')
    dest.mkdir()
    # Do not execute, link or copy any supplied binaries. All eight objects
    # will be built from source before the first call from a host or guest.
    for rel, data in contents(source):
        if (
            rel.parts[0] in ('src', 'tests', 'web', 'tools')
            or rel.as_posix() == 'reports/probes-293dc33.json'
        ):
            path = dest / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open('xb') as f:
                f.write(data)
    tools = dest / 'tools'
    target = native_target()
    if target == 'aarch64':
        change(tools / 'build.sh', 'if [[ "$t" == x86_64 ]]', 'if [[ "$t" == aarch64 ]]')
        change(tools / 'oracle.py', "'x86_64/abi.json'", "'aarch64/abi.json'")
        change(tools / 'mirror.mjs', 'matched x86-64', 'matched AArch64')
        change(tools / 'blindspot.py', "'x86_64'", "'aarch64'")
        change(tools / 'blindspot.py', "'avx2'", "'neon'")
    change(
        tools / 'ui.py',
        "shutil.which('chromium')",
        "os.environ.get('CHROMIUM') or shutil.which('chromium')",
    )
    if not all(shutil.which(f'{arch}-linux-gnu-as') for arch in TARGETS[:2]):
        # Only the assembler driver changes. Keep the fixture, machine
        # instructions, linker invocation and complete byte comparisons.
        require(shutil.which('clang-19'), 'need cross assemblers or clang-19')
        change(
            tools / 'cross.py',
            "target+'-linux-gnu-as',*flags",
            "'clang-19','--target='+target+'-linux-gnu','-c',*flags",
        )
    print(f'PASS local Tide inputs {MANIFEST}, 321 checked, native host {target}')


def compare(source, dest):
    for rel, _ in contents(source):
        if rel.parts[0] == 'src':
            require((source / rel).read_bytes() == (dest / rel).read_bytes(), f'changed {rel}')
    for precision in ('f32', 'f64'):
        for target in TARGETS:
            base = Path('build') / precision
            old = source / base
            current = dest / base
            py = (current / f'{target}.py.ll').read_bytes()
            rs = (current / f'{target}.rs.ll').read_bytes()
            require(py == rs == (old / f'{target}.py.ll').read_bytes(), f'raw IR changed for {target}')
            for name in ('raw.ll', 'target.ll', 'module.o', 'abi.json'):
                actual = (current / target / name).read_bytes()
                require(
                    actual == (old / target / name).read_bytes(), f'{precision}/{target}: changed {name}'
                )
            obj = (current / target / 'module.o').read_bytes()
            print('PASS', precision, target, 'IR, object and ABI', len(obj), sha256(obj).hexdigest())
        first = None
        for label in ('python', 'rust'):
            proofs = json.loads((dest / 'reports' / f'{precision}-{label}.json').read_text())
            require(
                len(proofs) == 13 and all(p['status'] == 'proved' for p in proofs), 'incomplete proof set'
            )
            table = [(p['procedure'], p['conditions'], p.get('invariant_checks', 0)) for p in proofs]
            require(sum(p[1] for p in table) == 108 and sum(p[2] for p in table) == 40, 'missing claims')
            require(first is None or first == table, 'frontends disagree on obligations')
            first = table
        print('PASS', precision, '13 definitions, 108 claims, 40 invariant checks')
    print('PASS all eight native and guest bundles')


def law(source, dest):
    """Keep the original 108 obligations, then demand one exact left fold."""
    from bundle import generate
    from check import compile_with_proofs
    from proof_profile import Session
    from sumsq import require_sumsq
    from syntax import AidError

    raw = {p.name: data for p, data in contents(source) if p.parts[0] == 'src'}
    profiles = {'x86_64': 'avx2', 'wasm32': 'simd128', 'aarch64': 'neon', 'riscv64': None}
    for precision in ('f32', 'f64'):
        module = raw[precision + '.aid'] + b'\n' + raw['tide.aid']
        term = b'a[i] * a[i]'
        require(module.count(term) == 1, 'ambiguous squared operand')
        changed = module.replace(term, b'a[0] * a[0]')
        rust = [RUST, 'prove', '-', '--require-sumsq', 'energy', '--diagnostic-format=json']
        with Session():
            good = json.loads(subprocess.check_output(rust, input=module, timeout=180))
            require(len(good) == 13 and sum(k['conditions'] for k in good) == 108, 'missing Rust claims')
            law = next(k['sumsq'] for k in good if k['procedure'] == 'energy')
            require(
                law['elements'] == 16384 and law['element'] == law['accumulator'] == precision, 'wrong fold'
            )
            print('PASS', precision, 'Rust 108 claims plus', law, flush=True)
            for target, profile in profiles.items():
                obj, proofs = compile_with_proofs(module.decode('utf-8'), target)
                require(sum(p.conditions for p in proofs) == 108, 'missing Python claims')
                exports = (
                    ('survey', 'disturb', 'begin_solve', 'step', 'march') if target == 'wasm32' else ()
                )
                files, report = generate(
                    obj,
                    module,
                    3,
                    target != 'wasm32',
                    simd=profile,
                    no_builtins=True,
                    wasm_export=exports,
                    require_sumsq=['energy'],
                )
                require(report['sumsq'] == {'energy': law}, 'different law on target')
                for part in ('raw.ll', 'target.ll', 'abi.json', 'module.o'):
                    before = (dest / 'build' / precision / target / part).read_bytes()
                    require(
                        files[part]
                        == before
                        == (source / 'build' / precision / target / part).read_bytes(),
                        f'{precision}/{target}: changed {part}',
                    )
                print(
                    'PASS',
                    precision,
                    target,
                    '108 claims, identical ABI, IR and object',
                    sha256(files['module.o']).hexdigest(),
                    flush=True,
                )
            repeated, proofs = compile_with_proofs(changed.decode('utf-8'))
            require(sum(p.conditions for p in proofs) == 108, 'ordinary claims changed')
            try:
                require_sumsq(repeated, ['energy'])
            except AidError as ex:
                require(ex.code == 'E73', 'unexpected refusal')
                position = (ex.token.line, ex.token.col)
            else:
                raise ValueError('repeated element passed Python certification')
            result = subprocess.run(rust, input=changed, timeout=180, capture_output=True)
            require(
                result.returncode == 1 and not result.stdout, 'repeated element passed Rust certification'
            )
            failure = json.loads(result.stderr)
            require(
                (failure['code'], failure['line'], failure['column']) == ('E73', *position),
                f'unexpected refusal {failure}',
            )
            print(
                'PASS',
                precision,
                'Python and Rust reject repeated word after ordinary checks',
                'E73',
                position,
                flush=True,
            )


def record(source, dest):
    """Compare the supplied record update with a compute-first control."""
    from tempfile import TemporaryDirectory

    from abi import interface
    from aidllvm import emit_bundle
    from check import compile_source
    from verification.c11 import exercise
    from verification.frontend import checked_ir

    rel = Path('tests/record.aid')
    raw = next(data for name, data in contents(source) if name == rel)
    require((dest / rel).read_bytes() == raw, 'changed record probe')
    program = raw.decode()
    previous = program.replace('s.value = 42;', 'let saved=s.tick+1;\n    s.value = 42;').replace(
        's.tick += 1;', 's.tick=saved;'
    )
    require(program != previous and previous.count('saved') == 2, 'missing compute-first control')
    with TemporaryDirectory() as work:
        folder = Path(work)
        for target in TARGETS:
            versions = []
            for label, text in [('original', program), ('compute-first', previous)]:
                module = compile_source(text, target)
                ir = checked_ir(text, module, True)
                files = emit_bundle(ir, target, 3, no_builtins=True)
                versions.append(files)
                (folder / 'numbers.h').write_text(interface(module, 'target-c'), encoding='ascii')
                obj = folder / 'checked.o'
                obj.write_bytes(files['obj'])
                exercise(
                    folder,
                    target,
                    [obj],
                    True,
                    native_target(),
                    driver=Path(__file__).with_name('tide_record.c'),
                )
                print(
                    'PASS',
                    target,
                    label,
                    515,
                    'inputs',
                    len(files['obj']),
                    'bytes',
                    sha256(files['obj']).hexdigest(),
                    flush=True,
                )
            a, b = versions
            print('objects equal', target, a['obj'] == b['obj'], flush=True)
            if target in ('x86_64', 'riscv64'):
                require(
                    sorted(a['asm'].splitlines()) == sorted(b['asm'].splitlines()),
                    'instruction set changed',
                )
                print('PASS same assembly lines', target, flush=True)


def families(source, dest):
    """Keep earlier decisions visible and compare complete current outcomes."""
    from check import compile_with_proofs
    from verification.frontend import OUT
    from verification.rust_frontend import Corpus

    pinned = {p: data for p, data in contents(source) if p.parts[0] in ('tests', 'reports')}
    earlier = json.loads(pinned[Path('reports/probes-d0fb9c7.json')])
    require(len(earlier) == 60, 'different previous corpus')
    corpus = Corpus()
    changes = []
    for key in sorted(earlier):
        rel = Path('tests/previous') / (key + '.aid')
        require((dest / rel).read_bytes() == pinned[rel], 'changed previous probe')
        corpus.add(pinned[rel].decode())
        expected = earlier[key][1][0]
        code = corpus.cases[-1][2].split()[0]
        if expected != code:
            changes.append((key, expected, code))
    print('Previous decisions changed', changes, flush=True)
    require(changes == [('59-prefix-all', 'E72', 'OK')], 'unexpected change in outcomes')
    inputs = []
    for key in ('record', 'range', 'static', 'prefix'):
        rel = Path('tests') / (key + '.aid')
        require((dest / rel).read_bytes() == pinned[rel], 'changed minimal probe')
        text = pinned[rel].decode()
        corpus.record(text)
        if key in ('static', 'prefix'):
            m, (proof,) = compile_with_proofs(text)
            print(
                'PASS',
                key,
                proof.conditions,
                'claims',
                proof.invariant_checks,
                'invariant checks',
                len(proof.query),
                'bytes',
                sha256(m.ir.encode()).hexdigest(),
                flush=True,
            )
            inputs.append(m.ir)
    require(inputs[0] == inputs[1], 'family variant changed the body')
    for name in ('debug', 'release'):
        for size in (1, 8):
            corpus.compare(OUT / name / 'examples/check_corpus', group_size=size)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = {'prepare': prepare, 'compare': compare, 'law': law, 'record': record, 'families': families}
    parser.add_argument('action', choices=commands)
    parser.add_argument('source', type=Path)
    parser.add_argument('dest', type=Path)
    args = parser.parse_args()
    commands[args.action](args.source.resolve(), args.dest)


if __name__ == '__main__':
    main()
