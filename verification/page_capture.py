"""Independent address controls for rows whose base is captured at the header."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import TARGETS, emit_bundle
from check import compile_source, compile_with_proofs
from objectinfo import require
from postcheck import group_claims
from proof_profile import Session
from syntax import AidError
from verification.c11 import exercise
from verification.composition import replay_cost
from verification.frontend import ROOT, OUT, RUST, checked_ir
from verification.native import native_target
from verification.rust_frontend import Corpus

sys.path.insert(0, str(ROOT / 'tests'))
from test_page_capture import cases, PAGE


def without_neighbours():
    text, n = re.subn(
        r',\n        (?:result == 0 => )?all k in 0\.\.TOTAL limit TOTAL \{.*?\n        \}(?=\n    \] \{)',
        '',
        PAGE,
        flags=re.S,
    )
    require(n == 2 and text.count('all j in') == 3 and 'all k in' not in text, 'unexpected example')
    return text


def baseline(directory, lean, work):
    source = work / 'before.aid'
    source.write_text(lean, encoding='ascii')
    for frontend in ([sys.executable, '-B', directory / 'aidc.py'], [directory / 'target/release/aidc-rs']):
        label = 'python' if len(frontend) > 1 else 'rust'
        p = subprocess.run(
            [*frontend, 'prove', '-', '--diagnostic-format=json'],
            input=PAGE.encode(),
            capture_output=True,
            timeout=60,
        )
        require(p.returncode == 1 and not p.stdout, 'expected a rejected control')
        error = json.loads(p.stderr)
        require(
            error['code'] == 'E72'
            and error['counterexample']['condition'] == 4
            and error['counterexample']['cause'] == 'false',
            'wrong baseline rejection',
        )
        print(
            'PASS baseline',
            label,
            'E72 on unchanged neighbours at',
            error['line'],
            error['column'],
            flush=True,
        )
        for target in TARGETS:
            ir = subprocess.check_output([*frontend, 'raw', source, '--target', target], timeout=60)
            require(ir == compile_source(PAGE, target).ir.encode(), 'different baseline code')
            print('PASS baseline', label, target, 'same IR', sha256(ir).hexdigest(), flush=True)


def decisions():
    corpus = Corpus()
    for i, (text, status) in enumerate([*cases(), (PAGE, 'OK')]):
        try:
            corpus.record(text)
        except AidError as ex:
            require(ex.code == status, f'test {i}: {ex}')
        else:
            require(status == 'OK', f'accepted {i}')
    for mode in ('debug', 'release'):
        corpus.compare(OUT / mode / 'examples/check_corpus')
    # A finite oracle for a 16-word history, on all pages and prefix
    # lengths. Give each check one observed address to prevent one false
    # condition from masking a second error on another address.
    corpus = Corpus()
    for page in range(4):
        for count in range(5):
            for word in range(16):
                text = f"""proc test(a:edit buffer<u32,16>,p:u32)->u32 uses[read(a),write(a)]
                ensures[a[{word}]==old(a[{word}])] {{
                    guard p=={page} else return 1;
                    let origin=p*4;
                    for i in 0..{count} invariant[i<={count}] {{
                        let k=origin+i;
                        a[k]=42;
                    }}
                    return 0;
                }}"""
                touched = page * 4 <= word < page * 4 + count
                try:
                    corpus.record(text)
                except AidError as ex:
                    require(
                        touched and ex.code == 'E72' and int(ex.counterexample['inputs']['p']) == page,
                        f'unexpected refusal {page} {count} {word} {ex}',
                    )
                else:
                    require(not touched, f'undetected store {page} {count} {word}')
    require(corpus.codes == {'OK': 280, 'E72': 40}, 'incomplete decision table')
    for mode in ('debug', 'release'):
        corpus.compare(OUT / mode / 'examples/check_corpus', batch_size=128)
    print('PASS four pages, five lengths, sixteen cells, 280 unchanged, 40 overwritten', flush=True)


def machine(folder, lean):
    for target in TARGETS:
        m = compile_source(PAGE, target)
        raw = checked_ir(PAGE, m, True)
        old = checked_ir(lean, compile_source(lean, target), True)
        require(old == raw and 'ordinal' not in raw and 'alloca' not in raw, 'changed lowering')
        (folder / 'capture.h').write_text(interface(m, 'target-c'), encoding='ascii')
        for level in range(4):
            files = emit_bundle(raw, target, level, no_builtins=True)
            require(files == emit_bundle(old, target, level, no_builtins=True), 'changed machine code')
            obj = folder / 'checked.o'
            obj.write_bytes(files['obj'])
            exercise(folder, target, [obj], True, native_target(), driver=Path(__file__).with_suffix('.c'))
            print(
                'PASS',
                target,
                level,
                '6178 calls, identical IR/asm/object',
                len(files['obj']),
                sha256(files['obj']).hexdigest(),
                flush=True,
            )


def cost(samples, lean):
    for label, source in (('without neighbours', lean), ('with neighbours', PAGE)):
        for group in (1, 8):
            with group_claims(group):
                _, proofs = compile_with_proofs(source)
            for proof in proofs:
                data = subprocess.check_output(
                    [
                        RUST,
                        'prove',
                        '-',
                        '--proc',
                        proof.procedure,
                        '--format',
                        'smt2',
                        '--group-claims',
                        str(group),
                    ],
                    input=source.encode(),
                    timeout=60,
                )
                print(label, proof.procedure, 'group', group, proof.conditions, 'claims', flush=True)
                for name, query in [('Python', proof.query.encode()), ('Rust', data)]:
                    require(
                        b'(forall ' not in query and b'(Array ' not in query and b'(exists ' not in query,
                        'unexpected theory',
                    )
                    if group == 1:
                        replay_cost(proof.procedure, name, query, proof, samples)
                    else:
                        print(name, len(query), 'bytes', query.count(b'(check-sat'), 'queries', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        '--before', type=Path, help='trusted local AID checkout with release aidc-rs at 6774370'
    )
    parser.add_argument('--mode', choices=('all', 'machine', 'decisions', 'cost'), default='all')
    parser.add_argument('--samples', type=int, default=5)
    args = parser.parse_args()
    require(args.samples > 0, 'need positive sample count')
    lean = without_neighbours()
    with Session(), TemporaryDirectory() as work:
        if args.before:
            baseline(args.before.resolve(), lean, Path(work))
        if args.mode in ('all', 'decisions'):
            decisions()
        if args.mode in ('all', 'machine'):
            machine(Path(work), lean)
        if args.mode in ('all', 'cost'):
            cost(args.samples, lean)


if __name__ == '__main__':
    main()
