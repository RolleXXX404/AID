#!/usr/bin/env python3
"""Check early Ark word-chain cases and replay both encoders' negative witnesses."""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]
from check import compile_source
from model import run
from mutation_model import arguments
from objectinfo import require
import solver_bridge
from test_history import without_contracts
from verification.aid_ark import MANIFEST
from verification.frontend import OUT
from verification.postconditions import rust
from verification.proof import z3_api
from verification.proof_cases import TARGET, prove, reader, reject
from verification.research.goal_profile import profile
from verification.rust_frontend import Corpus


def edits(source, procedure):
    if procedure == 'inspect':
        loop = 'for i in 12..63'
        require(source.count(loop) == 1, 'missing reserved range')
        yield source.replace(loop, 'for i in 12..62'), 62
        yield source.replace(loop, 'for i in 13..63'), 12
    else:
        for guard, index in [('guard size <= 2048', 63), ('guard gen != 0', 0)]:
            require(source.count(guard) == 1, 'missing return guard')
            yield source.replace(guard, f'store h[{index}]=gen; {guard}'), index


def verify_witnesses(corpus, source, proc, claim):
    for text, position in edits(source, proc):
        python = reject(corpus, text, 'E72')
        data = json.loads(
            rust('check', '-', '--target', TARGET, '--diagnostic-format=json', expected=1, source=text)
        )
        require(data['code'] == 'E72', 'native solver did not return a counterexample')
        module = compile_source(without_contracts(text), TARGET)
        for model in (python, data['counterexample']):
            require(model['condition'] == claim and model['cause'] == 'false', 'wrong failure reason')
            args = arguments(module.procs[proc], model['inputs'], {})
            out = run(module, proc, args)
            require(out['result'] == int(model['result']), 'result did not replay')
            if proc == 'inspect':
                require(out['result'] == 0 and args[0][position] != 0, 'missing reserved-word witness')
            else:
                require(
                    out['result'] != 0 and args[0][position] != out['objects']['h'][position],
                    'failure did not change the selected word',
                )


def verify(root, detailed):
    read = reader(root, MANIFEST)
    lib = z3_api()
    corpus = Corpus()
    records = []
    for case in ('inspect', 'inspect-guard', 'catalogue', 'zero-fill'):
        text = read(f'experiments/{case}.aid')
        proc, claim = ('inspect', 3) if case.startswith('inspect') else ('catalogue', 13)
        module = corpus.record(text, TARGET)
        require(module.ir == compile_source(without_contracts(text), TARGET).ir, 'proof changed IR')
        queries = prove(lib, text)[proc]
        for backend, data in queries.items():
            n = data.count(b'(check-sat')
            require(n == data.count(solver_bridge.CHAIN_CHECK.encode()), 'unexpected strategy')
            rec = dict(
                case=case,
                frontend=backend,
                requests=n,
                claim=claim,
                bytes=len(data),
                sha256=sha256(data).hexdigest(),
            )
            if detailed:
                rec['preprocessing'] = profile(data, claim)
            records.append(rec)
        verify_witnesses(corpus, text, proc, claim)
        print(f'PASS {case}: proof replay, unchanged IR, both witnesses in both encodings', flush=True)
    for mode in ('debug', 'release'):
        corpus.compare(OUT / mode / 'examples/check_corpus')
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ark', type=Path)
    parser.add_argument(
        '--profile', type=Path, help='profile the difficult claim of each case into a new JSON file'
    )
    args = parser.parse_args()
    if args.profile and (
        args.profile.exists() or args.profile.resolve().is_relative_to(args.ark.resolve())
    ):
        parser.error('choose a new report outside the case')
    rows = verify(args.ark, bool(args.profile))
    if args.profile:
        with args.profile.open('x', encoding='utf-8') as out:
            json.dump(
                dict(
                    z3=solver_bridge.version(),
                    target=TARGET,
                    manifest=MANIFEST,
                    warmup=2,
                    rounds=24,
                    rows=rows,
                ),
                out,
                indent=2,
            )
            out.write('\n')


if __name__ == '__main__':
    main()
