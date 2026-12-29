#!/usr/bin/env python3
"""Recheck the external AID Scope cases as data. Never load code from its checkout."""

from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from math import ceil
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from check import compile_with_proofs
from model import run
from objectinfo import require
import solver_bridge
from syntax import AidError
from verification.bench_verifier import WARMUP, formulae, paired
from verification.frontend import OUT, RUST
from verification.proof import z3_api
from verification.rust_frontend import Corpus
from verification.system_contracts import replay

MANIFEST = '724abac3c939e899240503d7bdd9af1949e6356fbc39bcfe8349290ff51b6390'
TARGET = 'x86_64'
ACCEPTED_TAG = 'result != Readout.Busy => observed(meta, reads(meta) - 1 - reads(clock)) != 0'


def load_cases(root):
    manifest = (root / 'SHA256SUMS').read_bytes()
    require(sha256(manifest).hexdigest() == MANIFEST, 'expected AID Scope 1.0')
    hashes = {path: h for h, path in (line.split('  ', 1) for line in manifest.decode().splitlines())}

    def read(name):
        data = (root / name).read_bytes()
        require(sha256(data).hexdigest() == hashes[name], f'modified input: {name}')
        return data.decode('utf-8')

    initial = {k: read(f'experiments/{k}-original.aid') for k in ('reader', 'step', 'distill')}
    shipped = {k: read(f'aid/{k}.aid') for k in ('trace', 'segments', 'share', 'reader')}
    evidence = json.loads(read('reports/evidence.json'))
    return initial, shipped, evidence


def reject(corpus, text, expected, target=TARGET):
    try:
        corpus.record(text, target)
    except AidError as ex:
        require(ex.code == expected, f'{ex.code} instead of {expected}')
        if expected == 'E72':
            require(ex.counterexample is not None, 'missing witness')
            return ex.counterexample
        return None
    raise ValueError(f'expected {expected}')


def early_exit(text):
    require(text.count('when tag == 0') == 1, 'unexpected retry condition')
    return text.replace('when tag == 0', 'when tag != tag')


def reversed_reads(text):
    last = 'let last = acquire(meta);'
    final_field = 'let f = acquire(v);'
    pair = f'{final_field}\n    {last}'
    require(text.count(pair) == 1, 'unexpected final read')
    return text.replace(pair, f'{last}\n    {final_field}')


def sample_args(trace):
    row = dict(stamp=0, tag=0, **dict(zip('abcdef', range(1, 7), strict=True)))
    slot = dict(row=row, tail=2**32 - 1, next=0)
    return [slot, 2, 2**32 + 8, dict(reads=list(trace)), 200, 5, 0, 1, 0, 0, 0]


def sample_cases(corpus, initial, shipped, evidence):
    # Isolate sample from distill before comparing the two specifications.
    texts = initial.split('proc distill')[0], shipped.split('fn width_for')[0]
    modules = [corpus.record(text, TARGET) for text in texts]
    require(modules[0].ir == modules[1].ir, 'sample IR changed with the specification')
    mutants = [corpus.record(early_exit(text), TARGET) for text in texts]
    require(mutants[0].ir == mutants[1].ir, 'different early exit implementations')
    for text, count in zip(texts, (15, 25), strict=True):
        for comparison in ('last != tag', 'last == last'):
            reject(corpus, text.replace('last == tag', comparison), 'E72')
        reject(corpus, reversed_reads(text), 'E72')
        end = text.index('\n    ] {', text.index('ensures ['))
        stronger = text[:end] + ',\n        ' + ACCEPTED_TAG + text[end:]
        require(corpus.record(stronger, TARGET).ir == modules[0].ir, 'contract changed sample IR')
        witness = reject(corpus, early_exit(stronger), 'E72')
        require(witness['condition'] == count + 1 and witness['cause'] == 'false', 'wrong rejection')

    label = 8 << 32 | 3 << 24 | 2 << 16 | 1
    alphabet = (0, label, label + 1, label ^ 1 << 32, label ^ 1 << 16, label | 7 << 24)
    counts = Counter()
    changed = results = missed = 0
    for trace in product(alphabet, repeat=5):
        args = sample_args(trace)
        left, right = [run(m, 'sample', args) for m in modules]
        require(left == right, 'different model traces')
        first = next((i for i in range(4) if trace[i]), None)
        if first is None:
            code = 1
        elif trace[first] >> 32 != 8 or (trace[first] >> 16) & 255 != 2:
            code = 2
        elif (trace[first] >> 24) & 255 > 6:
            code = 3
        else:
            code = 0 if trace[first] == trace[first + 1] else 4
        require(left['result'] == code, 'unexpected result')
        reads = ['meta'] * (4 if first is None else first + 1)
        if code in (0, 4):
            reads += ['clock', *'pqrsuv', 'meta']
        require([ev[1] for ev in left['events'] if ev[0] == 'acquire'] == reads, 'acquisition order')
        if code == 0:
            expected = dict(
                row=dict(stamp=200, tag=trace[first], a=5, b=0, c=1, d=0, e=0, f=0), tail=0, next=0
            )
        else:
            expected = args[0]
            require(all(ev[0] not in ('release', 'write') for ev in left['events']), 'write on rejection')
        require(left['slots']['out'] == expected, 'wrong output')
        counts[str(code)] += 1
        mutant = run(mutants[0], 'sample', args)
        require((mutant != left) == (trace[0] == 0), 'unexplained trace difference')
        changed += mutant != left
        results += mutant['result'] != code
        missed += code == 0 and mutant['result'] != 0
    require(dict(counts) == evidence['histories'], 'unexpected sample distribution')
    print(
        f'PASS sample: {sum(counts.values())} histories, same IR, outcomes {dict(sorted(counts.items()))}'
    )
    require((changed, results, missed) == (1296, 780, 86), 'unexpected early exit differences')
    print(
        f'PASS early exit allowed by both: {changed} traces, {results} results, '
        f'{missed} missed publications, rejected by clauses 16 and 26'
    )


def prove(solver, text):
    _, proofs = compile_with_proofs(text, TARGET)
    result = {}
    for p in proofs:
        rust = subprocess.check_output(
            [RUST, 'prove', '-', '--target', TARGET, '--proc', p.procedure, '--format', 'smt2'],
            input=text.encode(),
            timeout=180,
        )
        queries = {'python': p.query.encode('ascii'), 'rust': rust}
        for data in queries.values():
            require(b'(set-logic QF_BV)' in data and b'(set-option :timeout 5000)' in data, 'wrong profile')
            replay(solver, data.decode('ascii'), p.conditions, bool(p.entry_requirements))
        result[p.procedure] = queries
    return result


def verify(root):
    corpus = Corpus()
    initial, shipped, evidence = load_cases(root)
    solver = z3_api()
    queries = {}
    for variant, group in [('initial', initial), ('shipped', shipped)]:
        for name, text in group.items():
            corpus.record(text, TARGET)
            entries = prove(solver, text)
            queries[variant, name] = entries
            print(f'PASS {variant} {name}: both encoders and replay', ', '.join(entries), flush=True)
    checks = sum(
        entry['python'].count(b'(check-sat')
        for (variant, _), group in queries.items()
        if variant == 'shipped'
        for entry in group.values()
    )
    require(checks == 82, 'unexpected number of checks')
    sample_cases(corpus, initial['reader'], shipped['reader'], evidence)
    for change in evidence['edits']:
        unit, old, new = (change[key] for key in ('module', 'old', 'new'))
        text = shipped[unit]
        require(old in text, 'missing control')
        edited = new.join(text.rsplit(old, 1)) if unit == 'share' else text.replace(old, new, 1)
        reject(corpus, edited, change['expected'])
    reject(corpus, shipped['reader'], 'E07', 'wasm32')
    for mode in ('debug', 'release'):
        corpus.compare(OUT / mode / 'examples/check_corpus')
    print(f'PASS Scope controls {len(evidence["edits"])} plus eight sample rejections and Wasm exclusion')
    return queries


def split_query(text):
    push = b'(push 1)\n'
    header, *checks = text.split(push)
    require(checks and b'(check-sat' not in header, 'unexpected feasibility query')
    for index, chunk in enumerate(checks):
        require(chunk.startswith(f'(assert (not claim{index}))\n'.encode()), 'claim order')
    return header, [push + part for part in checks]


def timed_replay(lib, header, checks):
    config = lib.Z3_mk_config()
    ctx = lib.Z3_mk_context(config)
    lib.Z3_del_config(config)
    try:
        require(lib.Z3_eval_smtlib2_string(ctx, header) == b'', 'unexpected reply on definitions')
        times = []
        for i, check in enumerate(checks, 1):
            start = perf_counter_ns()
            reply = lib.Z3_eval_smtlib2_string(ctx, check)
            times.append(perf_counter_ns() - start)
            require(reply and reply.strip() == b'unsat', f'claim {i}: {reply!r}')
        return times
    finally:
        lib.Z3_del_context(ctx)


def measure(queries, pairs):
    cpus = sorted(os.sched_getaffinity(0))
    require(len(cpus) == 1, 'pin the benchmark to one CPU with taskset -c')
    lib = z3_api()
    version = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    report = dict(
        compiler=version,
        z3=solver_bridge.version(),
        machine=platform.machine(),
        cpu=cpus,
        target=TARGET,
        warmup=WARMUP,
        pairs=pairs,
        manifest=MANIFEST,
        results=[],
    )
    # Each side includes the helper it actually depends on. No unrelated
    # procedure (in particular, distill alongside sample) is timed.
    selections = [
        ('sample', 'reader', 'reader', ['sample']),
        ('step', 'step', 'segments', ['judge', 'step']),
        ('distill', 'distill', 'reader', ['width_for', 'distill']),
    ]
    for proc, before, after, with_helpers in selections:
        for encoder in ('python', 'rust'):
            sides = [
                {proc: queries['initial', before][proc][encoder]},
                {name: queries['shipped', after][name][encoder] for name in with_helpers},
            ]
            chunks = [{name: split_query(q) for name, q in side.items()} for side in sides]
            timings = [{name: [] for name in side} for side in sides]

            def solve(which):
                start = perf_counter_ns()
                for name, (header, checks) in chunks[which].items():
                    timings[which][name].append(timed_replay(lib, header, checks))
                return perf_counter_ns() - start

            series = paired(pairs, solve)
            metrics = {}
            for i, label in enumerate(('initial', 'shipped')):
                group = metrics[label] = formulae(list(sides[i].values()))
                group['procedures'] = {}
                for name, (header, checks) in chunks[i].items():
                    samples = zip(*timings[i][name][WARMUP:], strict=True)
                    group['procedures'][name] = dict(
                        header_bytes=len(header),
                        claims=[
                            dict(
                                claim=j,
                                check_bytes=len(chunk),
                                status='unsat',
                                median_ns=median(values),
                                p95_ns=sorted(values)[ceil(0.95 * pairs) - 1],
                            )
                            for j, (chunk, values) in enumerate(zip(checks, samples, strict=True), 1)
                        ],
                    )
            report['results'].append(dict(encoder=encoder, case=proc, **metrics, **series))
            print(
                f'PASS {encoder} {proc} median ns {series["median_ns"]} p95 {series["p95_ns"]}', flush=True
            )
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scope', type=Path)
    parser.add_argument('--pairs', type=int, default=0, help='time alternating runs, requires --report')
    parser.add_argument('--report', type=Path, help='new JSON file outside the case')
    args = parser.parse_args()
    if args.pairs < 0 or bool(args.pairs) != bool(args.report):
        parser.error('specify --pairs N and --report together with N > 0')
    if args.report and (args.report.exists() or args.report.resolve().is_relative_to(args.scope.resolve())):
        parser.error('report must be a new file outside the case')
    queries = verify(args.scope)
    if args.pairs:
        data = measure(queries, args.pairs)
        with args.report.open('x', encoding='utf-8') as out:
            json.dump(data, out, indent=2)
            out.write('\n')


if __name__ == '__main__':
    main()
