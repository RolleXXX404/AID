"""Offline experiment on conjunction size. These replays cannot authorize code generation."""

from argparse import ArgumentParser
import json
import os
from pathlib import Path
from statistics import median
import subprocess
from time import perf_counter_ns

from check import compile_with_proofs
from objectinfo import require
import solver_bridge
from verification.frontend import RUST
from verification.lumen import digest, output, stats
from verification.mosaic import case, MANIFEST
from verification.proof import z3_api
from verification.proof_cases import split_query


def group(source, size):
    """Only combine adjacent original obligations, including all definedness guards."""
    prefix, singles = split_query(source)
    require(len(singles) == 136 and size in (1, 8, 136), 'unexpected proof layout')
    require(b'(set-option :timeout 5000)' in prefix, 'changed timeout')
    check = solver_bridge.BOUNDED_CONTEXT.encode()
    jobs = []
    for i, chunk in enumerate(singles):
        require(
            chunk == b'(push 1)\n(assert (not claim%d))\n%s\n(pop 1)\n' % (i, check),
            'changed solver command',
        )
    for start in range(0, len(singles), size):
        names = [b'claim%d' % i for i in range(start, start + size)]
        term = names[0] if size == 1 else b'(and ' + b' '.join(names) + b')'
        jobs.append(b'(push 1)\n(assert (not ' + term + b'))\n' + check + b'\n(pop 1)\n')
    require(len(jobs) * size == len(singles), 'incomplete groups')
    if size == 1:
        require(prefix + b''.join(jobs) == source, 'baseline drift')
    return prefix, jobs


def replay(lib, prefix, jobs, size):
    times = []
    start = perf_counter_ns()
    cfg = lib.Z3_mk_config()
    ctx = lib.Z3_mk_context(cfg)
    lib.Z3_del_config(cfg)
    try:
        require(lib.Z3_eval_smtlib2_string(ctx, prefix) == b'', 'unexpected reply to definitions')
        for index, check in enumerate(jobs):
            begin = perf_counter_ns()
            response = lib.Z3_eval_smtlib2_string(ctx, check)
            times.append(perf_counter_ns() - begin)
            require(response in (b'unsat\n', b'unknown\n'), 'expected a confirmed input with no SAT claims')
            if response == b'unknown\n':
                return dict(
                    status='UNKNOWN',
                    first=index * size + 1,
                    last=(index + 1) * size,
                    elapsed_ns=perf_counter_ns() - start,
                    queries_ns=times,
                )
        return dict(status='unsat', elapsed_ns=perf_counter_ns() - start, queries_ns=times)
    finally:
        lib.Z3_del_context(ctx)


def measure(programs, rounds):
    lib = z3_api()
    results = {}
    for lang, source in programs.items():
        results[lang] = {}
        for size in (1, 8, 136):
            head, jobs = group(source, size)
            data = head + b''.join(jobs)
            results[lang][size] = dict(bytes=len(data), sha256=digest(data), count=len(jobs), runs=[])
    # The all-in-one question has its own status. It never replaces a timed-out
    # query in the verified compiler or one of the two measured alternatives.
    for lang, source in programs.items():
        trial = replay(lib, *group(source, 136), 136)
        results[lang][136]['runs'].append(trial)
        print(f'{lang} one group of 136: {trial["status"]}', flush=True)
    for n in range(rounds):
        for lang in list(programs) if n % 2 == 0 else list(reversed(programs)):
            for size in (1, 8) if n % 2 == 0 else (8, 1):
                sample = replay(lib, *group(programs[lang], size), size)
                results[lang][size]['runs'].append(sample)
                print(lang, n + 1, size, sample['status'], sample['elapsed_ns'], 'ns', flush=True)
    complete = True
    for lang, data in results.items():
        if any(s['status'] != 'unsat' for k in (1, 8) for s in data[k]['runs']):
            complete = False
            print(f'UNKNOWN {lang}: no speedup reported', flush=True)
            continue
        singles, groups = ([s['elapsed_ns'] for s in data[k]['runs']] for k in (1, 8))
        data[1]['duration_ns'] = stats(singles)
        data[8]['duration_ns'] = stats(groups)
        ratios = [a / b for a, b in zip(singles, groups, strict=True)]
        data[8]['median_ratio'] = median(ratios)
        print(
            f'PASS {lang}: {rounds} paired full replays, groups of eight {median(ratios):.2f}x', flush=True
        )
    return results, complete


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mosaic', type=Path)
    parser.add_argument('--json', type=Path, required=True)
    parser.add_argument('--rounds', type=int, default=4)
    args = parser.parse_args()
    require(args.rounds >= 2 and not args.rounds % 2, 'use an even number of pairs')
    output(args.json, args.mosaic)
    text = case(args.mosaic)('aid/pixels.aid')
    _, proofs = compile_with_proofs(text)
    (primary,) = [p for p in proofs if p.procedure == 'mos_pack']
    rust = subprocess.check_output(
        [RUST, 'prove', '-', '--proc', 'mos_pack', '--format', 'smt2'], input=text.encode(), timeout=360
    )
    groups, complete = measure({'python': primary.query.encode(), 'rust': rust}, args.rounds)
    report = dict(
        manifest=MANIFEST,
        source=digest(text.encode()),
        affinity=sorted(os.sched_getaffinity(0)),
        rounds=args.rounds,
        timeout_ms=solver_bridge.TIMEOUT_MS,
        z3=solver_bridge.version(),
        encodings=groups,
    )
    with args.json.open('x') as out:
        json.dump(report, out, sort_keys=True, indent=2)
        out.write('\n')
    if not complete:
        raise SystemExit(2)


if __name__ == '__main__':
    main()
