#!/usr/bin/env python3
"""AID Ark 1.0: independent proof replay and finite return/read-count probes."""

from __future__ import annotations

import argparse
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from check import compile_source
from model import run
from mutation_model import arguments, trace
from objectinfo import require
from syntax import AidError
from verification.frontend import OUT, RUST
from verification.proof import z3_api
from verification.proof_cases import TARGET, prove, reader, reject
from verification.research.ark_io import check_io
from verification.rust_frontend import Corpus

MANIFEST = '5a06e07e3ebcacaa7c7977ff827559a2f8d18190ffca26fa77fc207cefbc0664'
TAG = 7 * 16 + 13


def inputs(status, reads):
    src = dict(row=dict(status_tag=status, a=12, b=9), head=22, next=23)
    dst = dict(row=dict(gen=40, tag=4, a=0, b=0), tail=0xFFFFFFFF, next=0)
    return [src, dst, dict(reads=list(reads)), 7, 42]


def histories(module):
    counts = [0] * 4
    for words in product((0, TAG, TAG - 1, TAG + 16, TAG + 2**32), repeat=4):
        for status in (TAG, TAG + 2**32, TAG - 1):
            args = inputs(status, words)
            actual = run(module, 'deliver', args)
            first = next((k for k, val in enumerate(words) if val), None)
            if status != TAG:
                code, n = 1, 0
            elif first is None:
                code, n = 2, 4
            else:
                code, n = (0 if words[first] == TAG else 3), first + 1
            require(actual['result'] == code, 'unexpected deliver result')
            events = actual['events']
            require([e[1] for e in events if e[0] == 'acquire'] == ['ready'] * n, 'unexpected retry count')
            if code == 0:
                require(
                    actual['slots']['dst'] == dict(row=dict(gen=42, tag=TAG, a=12, b=9), tail=0, next=0),
                    'output',
                )
                require(actual['receipts']['src']['head'] == 23, 'head did not advance')
                require([e[1] for e in events if e[0] == 'release'] == ['dst', 'src'], 'release order')
            else:
                require(
                    actual['slots']['dst'] == args[1] and actual['receipts']['src'] == args[0],
                    'cursor changed',
                )
                require(all(e[0] not in ('release', 'write') for e in events), 'write on failure')
            counts[code] += 1
    require(counts == [156, 1250, 1, 468], 'unexpected distribution')
    print(f'PASS deliver: {sum(counts)} interpreter traces, counts {counts}', flush=True)


def check_cases(read):
    sources = {unit: read(f'aid/{unit}.aid') for unit in ('weave', 'image', 'machine', 'relay')}
    edits = json.loads(read('reports/mutations.json'))
    require(len(edits) == 20, 'expected 20 controls')
    lib = z3_api()
    corpus = Corpus()
    count = 0
    for name, text in sources.items():
        module = corpus.record(text, TARGET)
        if name == 'relay':
            histories(module)
        if name == 'machine':
            check_io(module, read)
        queries = prove(lib, text)
        n = sum(row['python'].count(b'(check-sat') for row in queries.values())
        print(f'PASS {name}: {n} queries, independent encoders and replay', flush=True)
        count += n
    require(count == 156, 'stale obligation count')
    for edit in edits:
        text = sources[edit['module']]
        require(edit['old'] in text, 'missing mutation')
        reject(corpus, text.replace(edit['old'], edit['new'], 1), edit['expected'])
    for mode in ('debug', 'release'):
        corpus.compare(OUT / mode / 'examples/check_corpus')


def answer(text, backend):
    """Prove exclusion or obtain a witness. Never interpret E74 as exclusion."""
    if backend == 'python':
        try:
            module = compile_source(text, TARGET)
        except AidError as ex:
            code, example = ex.code, getattr(ex, 'counterexample', None)
        else:
            return 'excluded', module
    else:
        try:
            proc = subprocess.run(
                [RUST, 'check', '-', '--target', TARGET, '--diagnostic-format=json'],
                input=text,
                text=True,
                capture_output=True,
                timeout=40,
            )
        except subprocess.TimeoutExpired:
            return 'UNKNOWN', None
        if proc.returncode == 0:
            require('deliver' in proc.stdout and not proc.stderr, 'malformed approval')
            return 'excluded', None
        require(proc.returncode == 1 and not proc.stdout, 'unexpected Rust exit')
        data = json.loads(proc.stderr)
        code, example = data['code'], data.get('counterexample')
    if code == 'E74':
        return 'UNKNOWN', None
    require(
        code == 'E72'
        and example
        and example['condition'] == 1
        and example['cause'] == 'false'
        and not example.get('modular'),
        f'not a concrete witness: {code}',
    )
    return 'reachable', example


def replay_witness(module, model, value, n):
    args = arguments(module.procs['deliver'], model['inputs'], model['observations'])
    observed = trace(module, 'deliver', args)
    require(observed['result'] == value == int(model['result']), 'wrong outcome')
    require(
        observed['acquire_order'] == model['acquire_order'] == ['ready'] * n, 'wrong number of observations'
    )
    require(
        observed['observations']['ready'] == list(map(int, model['observations']['ready'])), 'wrong words'
    )
    require(observed['actions'] == model['actions'], 'wrong resource actions')
    return dict(args=args, trace=observed)


def probe(text):
    # The original contract is checked separately. For this single
    # non-calling procedure change only the question, never the body.
    require(text.count('ensures [') == 1 and 'requires [' not in text, 'unexpected relay contract')
    start = text.index('ensures [')
    end = text.index('\n    ] {', start) + len('\n    ]')

    def ask(condition):
        return text[:start] + f'ensures [{condition}]' + text[end:]

    bound = ask('result <= 3 && reads(ready) <= 4')
    status, module = answer(bound, 'python')
    bounds = [status, answer(bound, 'rust')[0]]
    require('reachable' not in bounds, 'the proposed finite domain was exceeded')
    if 'UNKNOWN' in bounds:
        return dict(status='UNKNOWN', bounds=bounds)
    rows = []
    for value in range(4):
        feasible = []
        undecided = []
        shortest = None
        for n in range(5):
            query = ask(f'reads(ready) == {n} => result != {value}')
            results = [answer(query, lang) for lang in ('python', 'rust')]
            statuses = {status for status, _ in results}
            if 'UNKNOWN' in statuses:
                undecided.append(n)
                continue
            require(len(statuses) == 1, 'backend disagreement')
            if 'reachable' in statuses:
                feasible.append(n)
                examples = {
                    lang: replay_witness(module, model, value, n)
                    for lang, (_, model) in zip(('python', 'rust'), results, strict=True)
                }
                if shortest is None:
                    shortest = examples
        row = dict(result=value, counts=feasible, unknown=undecided)
        if undecided:
            row.update(status='UNKNOWN')
        elif feasible:
            row.update(status='reachable', minimum=min(feasible), maximum=max(feasible), shortest=shortest)
        else:
            row.update(status='unreachable')
        rows.append(row)
    samples = []
    for ready in ([0] * 4, [0] * 3 + [TAG]):
        outcome = trace(module, 'deliver', inputs(TAG, ready))
        samples.append(dict(ready=ready, result=outcome['result'], observations=outcome['observations']))
    status = 'UNKNOWN' if any(r['unknown'] for r in rows) else 'complete'
    return dict(status=status, rows=rows, samples=samples)


def outcomes(source):
    require(source.count('when grant == 0') == 1, 'unexpected retry guard')
    cases = [
        ('original', 'grant == 0', [[1, 2, 3, 4], [0], [4], [1, 2, 3, 4]], [2, 0]),
        ('never', 'grant != grant', [[1], [0], [], [1]], [3, 3]),
        ('always', 'grant == grant', [[], [0], [4], []], [2, 2]),
        ('inverted', 'grant != 0', [[], [0], [4], [1, 2, 3, 4]], [3, 3]),
    ]
    report = {}
    for name, condition, counts, outputs in cases:
        variant = source.replace('when grant == 0', f'when {condition}')
        data = report[name] = probe(variant)
        if data['status'] == 'complete':
            require([row['counts'] for row in data['rows']] == counts, 'unexpected feasible counts')
            require([s['result'] for s in data['samples']] == outputs, 'unexpected replay')
            print(f'PASS {name} codes 0..3 at counts {counts}, two inputs {outputs}', flush=True)
        else:
            print(f'UNKNOWN {name}', flush=True)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ark', type=Path)
    parser.add_argument(
        '--outcomes', type=Path, help='also write the bounded deliver report outside the case'
    )
    args = parser.parse_args()
    if args.outcomes and (
        args.outcomes.exists() or args.outcomes.resolve().is_relative_to(args.ark.resolve())
    ):
        parser.error('choose a new report outside the case')
    read = reader(args.ark, MANIFEST)
    check_cases(read)
    if args.outcomes:
        results = outcomes(read('aid/relay.aid'))
        report = dict(manifest=MANIFEST, target=TARGET, procedure='deliver', results=results)
        with args.outcomes.open('x', encoding='utf-8') as out:
            json.dump(report, out, indent=2)
            out.write('\n')
        if any(case['status'] != 'complete' for case in results.values()):
            raise SystemExit('UNKNOWN in outcome probes')


if __name__ == '__main__':
    main()
