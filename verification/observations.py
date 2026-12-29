#!/usr/bin/env python3
"""Replay guarded histories, negative witnesses and the no-runtime-cost comparison."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]

from abi import describe, interface
from aidllvm import emit_bundle
from audit import closed
from check import compile_source, compile_with_proofs
from model import run
from test_history import (
    CALL,
    CHOICE,
    DO_TEST,
    DYNAMIC,
    EARLY,
    FAIL_MULTI,
    INVERTED,
    MAXIMUM,
    MULTI,
    NESTED,
    OFFER,
    RETRY,
    SAMPLE_CONTRACT,
    WEAK,
    all_positions,
    history_cases,
    interleaved,
    program,
    split_prefix,
    without_contracts,
)
from verification.frontend import RUST, checked_ir
from verification.postconditions import rust
from verification.proof import require, z3_api
from verification.retry_contracts import compare
from verification.rust_frontend import Corpus, OUT, token_changes
from verification.system_contracts import replay

EXAMPLES = (
    RETRY,
    SAMPLE_CONTRACT,
    EARLY,
    CHOICE,
    MULTI,
    NESTED,
    DO_TEST,
    DYNAMIC,
    interleaved(32),
    interleaved(64),
    split_prefix(32),
    split_prefix(64),
)
LEGACY = '0a5d9b1ec2c6b39188a9451e66705e63b976f2ebe1ef7b2bdeaa16f8412f5448'


def old_cases():
    # Keep the original program and its five controls in addition to the
    # strengthened versions included by verification/system_contracts.py.
    require(sha256(WEAK.encode('ascii')).hexdigest() == LEGACY, '35c69d3 retry fixture drift')
    yield WEAK, 'OK'
    for old, new, code in [
        ('cancel q -> Offer.Busy;', 'return Offer.Busy;', 'E30'),
        ('cancel q -> Offer.Busy;', 'cancel q -> Offer.Sent;', 'E33'),
        ('let current =', 'stage q[0]=0;let current =', 'E35'),
        ('result == 5', 'result == 4', 'E72'),
        ('count < need', 'count <= need', 'E72'),
    ]:
        require(WEAK.count(old) == 1, 'missing original control')
        yield WEAK.replace(old, new), code


def check_abi(module, bare):
    data = describe(module)
    base = describe(bare)
    for proc in data['procedures']:
        require(proc.pop('ensures'), 'missing contract description')
    # A legacy scalar-only module with no clauses uses the earlier JSON
    # schema. Both schemas expose precisely the same calling convention.
    if base['version'] == 1:
        require(data['version'] == 2, 'unexpected contract schema change')
        data['version'] = 1
    require(data == base, 'history changed the interface')
    for language, marker in [('c', 'extern '), ('rust', 'pub fn ')]:

        def signatures(m):
            return [s.strip() for s in interface(m, language).splitlines() if s.strip().startswith(marker)]

        declarations = signatures(module)
        require(
            len(declarations) == len(module.exports) and declarations == signatures(bare),
            f'changed {language} signature',
        )


def check_objects(with_rust):
    for target in ('aarch64', 'riscv64', 'x86_64'):
        n = 0
        for source in EXAMPLES:
            bare = without_contracts(source)
            require('ensures' not in bare, 'unstripped contract')
            mod = compile_source(source, target)
            plain = compile_source(bare, target)
            check_abi(mod, plain)
            a = checked_ir(source, mod, with_rust)
            b = checked_ir(bare, plain, with_rust)
            require(a == b, f'{target}: checks changed the raw IR')
            require(
                'alloca' not in a and '@reads' not in a and '@observed' not in a,
                'ghost operation in executable IR',
            )
            for level in range(4):
                first = emit_bundle(a, target, level)
                second = emit_bundle(b, target, level)
                closed(first['obj'])
                require(first == second, f'{target} O{level}: different IR, assembly or ELF')
                n += 1
        print(
            f'PASS observations {target}: {len(EXAMPLES)} interfaces unchanged, '
            f'{n} identical IR, assembly and ELF pairs with and without ensures',
            flush=True,
        )


def check_proofs(with_rust):
    lib = z3_api()
    count = 0
    for src in (*EXAMPLES, MAXIMUM):
        mod, proofs = compile_with_proofs(src)
        for proof in proofs:
            texts = [proof.query]
            if with_rust:
                texts.append(
                    rust(
                        'prove',
                        '-',
                        '--proc',
                        mod.source_name(proof.procedure),
                        '--format',
                        'smt2',
                        source=src,
                    )
                )
            for smt in texts:
                require(
                    smt.startswith('(set-logic QF_BV)\n')
                    and not re.search(r'\((forall|exists|Array)\b', smt),
                    'wrong proof logic',
                )
                require(smt.count('(check-sat') == proof.conditions, 'missing proof query')
                replay(lib, smt, proof.conditions, False)
            count += proof.conditions
    print(
        f'PASS observations: {count} claims replayed in {1 + int(with_rust)} encodings, '
        'including a 256-attempt history',
        flush=True,
    )


def check_positions(with_rust):
    """Compare every fixed position with a fresh symbolic index, keeping its full width."""
    lib = z3_api()
    for width in (32, 64):
        for size in (7, 8, 16, 32, 64, 256):
            source = all_positions(width, size)
            _, (proof,) = compile_with_proofs(source)
            texts = [proof.query]
            if with_rust:
                # Large cases have 17 separate checks. Each keeps the
                # compiler's timeout of 5000 ms.
                texts.append(
                    subprocess.check_output(
                        [RUST, 'prove', '-', '--proc', 'f', '--format', 'smt2'],
                        input=source,
                        text=True,
                        timeout=180,
                    )
                )
            for text in texts:
                expected = size * ((size if size < 8 else 1) + 1)
                require(text.count('(ite (and (= live') == expected, 'unexpected projection count')
                require(text.count('(define-fun live') == size, 'changed acquisition count')
                require('(set-option :timeout 5000)' in text, 'wrong timeout')
                replay(lib, text, proof.conditions, False)
            print(
                f'PASS observations u{width}: {size} positions, {proof.conditions} claims, '
                f'{[len(t) for t in texts]} bytes',
                flush=True,
            )


def witness(cmd, source, code):
    with tempfile.TemporaryDirectory(prefix='aid-witness-') as tmp:
        path = Path(tmp) / 'history.aid'
        path.write_text(source, encoding='ascii')
        result = subprocess.run(
            [*cmd, 'check', path, '--diagnostic-format=json'], capture_output=True, text=True, timeout=40
        )
        require(result.returncode == 1 and not result.stdout, 'unexpected output for invalid history')
        data = json.loads(result.stderr)
    require(data['code'] == code, f'wrong diagnostic: {data}')
    model = data['counterexample']
    # Check that every legacy input key denotes precisely one actual read.
    histories = {name: iter(items) for name, items in model['observations'].items()}
    flat = {key: v for key, v in model['inputs'].items() if key.startswith('acquire(')}
    expected = {f'acquire({s})#{i}': next(histories[s]) for i, s in enumerate(model['acquire_order'], 1)}
    require(flat == expected and not any(list(row) for row in histories.values()), 'phantom observations')
    return model


def check_witnesses(with_rust):
    commands = [('Python', [sys.executable, '-B', ROOT / 'aidc.py'])]
    if with_rust:
        commands.append(('Rust', [RUST]))
    for tool, cmd in commands:
        for src, name, order in [
            (INVERTED, 'try_offer', ['ready']),
            (FAIL_MULTI, 'log_pair', ['a', 'b', 'a']),
        ]:
            model = witness(cmd, src, 'E72')
            require(model['cause'] == 'false' and model['acquire_order'] == order, 'wrong witness order')
            signals = {k: {'reads': list(map(int, words))} for k, words in model['observations'].items()}
            if name == 'try_offer':
                require(
                    signals['ready']['reads'] == [0]
                    and model['actions'] == [dict(action='publish', resource='q')],
                    'expected first-read publication on zero',
                )
                args = [OFFER, signals['ready'], int(model['inputs']['payload'])]
            else:
                args = [signals['a'], signals['b'], int(model['inputs']['mode'])]
            out = run(compile_source(without_contracts(src)), name, args)
            require(
                [e[1] for e in out['events'] if e[0] == 'acquire'] == order
                and str(out['result']) == model['result'],
                'counterexample did not replay',
            )
        absent = witness(cmd, program('observed(s,1)==0'), 'E72')
        require(
            absent['cause'] == 'undefined' and absent['acquire_order'] == ['s'], 'bad missing-read witness'
        )
        wide = witness(cmd, program('result!=0xffff_ffff_ffff_ffff', width=64), 'E72')
        require(wide['observations'] == {'s': [str(2**64 - 1)]}, 'truncated observation')
        for width in (32, 64):
            example = split_prefix(width)
            for position in ('4294967303', '18446744073709551615'):
                failed = example.replace('observed(a,K)', f'observed(a,{position})')
                model = witness(cmd, failed, 'E72')
                require(model['cause'] == 'undefined', 'large literal aliased a short observation')
            flipped = example.replace('before(b,0,a,K)', 'before(a,K,b,0)')
            model = witness(cmd, flipped, 'E72')
            require(
                model['cause'] == 'false' and model['acquire_order'][7:9] == ['b', 'a'],
                'sibling read lost its actual position',
            )
            args = [dict(reads=list(map(int, model['observations'][s]))) for s in ('a', 'b')]
            args.extend(int(model['inputs'][name]) for name in ('mode', 'index'))
            result = run(compile_source(without_contracts(example)), 'choose', args)
            require(
                [e[1] for e in result['events'] if e[0] == 'acquire'] == model['acquire_order']
                and result['result'] == int(model['result']),
                'prefix witness did not replay',
            )
        print(f'PASS {tool} prefix: alternate site at index 7, full-width out-of-bounds indices')
        call = witness(cmd, CALL, 'E76')
        require(
            call['acquire_order'] == ['s']
            and call['observations'] == {'s': [call['arguments']['x']], 't': []}
            and 'result' not in call,
            'unreached observations after an invalid call',
        )
        print(
            f'PASS {tool} observations: replayed E72 ready=[0] and a,b,a, '
            'checked absent index, full u64 and E76 call prefix',
            flush=True,
        )


def mutations():
    from test_retry_facts import CELL, MASK, MERGE, NEXT, POLL

    corpus = Corpus()
    fixtures = (
        CELL,
        POLL,
        NEXT,
        MASK,
        MERGE,
        RETRY,
        CHOICE,
        MULTI,
        NESTED,
        DYNAMIC,
        EARLY,
        SAMPLE_CONTRACT,
    )
    for source in fixtures:
        for variant in token_changes(source, ('', '0', '@', 'x')):
            corpus.add(variant)
    print(f'PASS retry token mutations: {len(corpus.cases)} cases from {len(fixtures)} sources', flush=True)
    for mode in ('debug', 'release'):
        corpus.compare(OUT / mode / 'examples/check_corpus')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    parser.add_argument(
        '--all-positions',
        action='store_true',
        help='also compare fixed and dynamic selectors up to 256 reads',
    )
    parser.add_argument(
        '--mutations', action='store_true', help='also mutate every token of twelve examples'
    )
    args = parser.parse_args()
    if args.mutations and not args.rust:
        parser.error('--mutations requires --rust')
    compare('legacy fixture', old_cases(), args.rust)
    compare('observations', history_cases(), args.rust)
    check_witnesses(args.rust)
    check_proofs(args.rust)
    check_objects(args.rust)
    if args.all_positions:
        check_positions(args.rust)
    if args.mutations:
        mutations()


if __name__ == '__main__':
    main()
