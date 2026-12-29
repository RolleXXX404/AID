#!/usr/bin/env python3
"""Compare compact specs with independent explicit clauses on Ark, Lumen and Scope."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import sys
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]

from aidllvm import emit_bundle
from check import compile_source
from model import run
from mutation_model import arguments, trace
from mutation_sites import Body
from objectinfo import require
import solver_bridge
from syntax import AidError
from test_families import BASIC, COPY, PREFIX, LIBRARY, family_cases
from test_shifted import shifted_cases
from verification import aid_ark, aid_scope
from verification.bench_verifier import formulae
from verification.frontend import OUT, checked_ir
from verification.lumen import case, output, stats
from verification.postconditions import rust
from verification.proof import z3_api
from verification.proof_cases import TARGET, prove, reader, split_query, timed_replay
from verification.research.ark_words import formulations
from verification.rust_frontend import Corpus, token_changes


def parser_controls():
    corpus = Corpus()
    for source, expected in [*family_cases(), *shifted_cases()]:
        corpus.add(source)
        require(corpus.cases[-1][2].split()[0] == expected, 'targeted case changed status')
    targeted = len(corpus.cases)
    for source in (BASIC, COPY, PREFIX, LIBRARY):
        for text in token_changes(source, ('', '0', '@', 'all', 'in')):
            corpus.add(text)
    print(f'PASS targeted={targeted}, token edits={len(corpus.cases) - targeted}', flush=True)
    for mode in ('debug', 'release'):
        corpus.compare(OUT / mode / 'examples/check_corpus')


def fork_sources(read):
    source = read('aid/raster.aid')
    # Keep the actual helper and only the procedure under test.
    fork = (
        source[: source.index('proc over16')]
        + source[source.index('proc fork16') : source.index('proc diff16')]
    )
    terms = [
        'permit == 1 => cast[i] == (base[i] & RGB)',
        'permit != 1 => cast[i] == 0',
        'local[i] <= RGB',
        'priv[i] >> 24 == 255 => local[i] == (priv[i] & RGB)',
    ]
    first = fork.index('permit == 1 =>')
    last = fork.index('] {', first)
    explicit = ', '.join(term.replace('[i]', f'[{i}]') for term in terms for i in range(16))
    require(explicit.split() == fork[first:last].split(), 'Lumen claim order changed')
    compact = ',\n        '.join('all i in 0..16 { ' + term + ' }' for term in terms)
    return fork, fork[:first] + compact + '\n    ' + fork[last:]


def reject(source):
    try:
        compile_source(source, TARGET)
    except AidError as ex:
        require(ex.code == 'E72', str(ex))
        py = ex.counterexample
        pos = ex.token.line, ex.token.col
    else:
        raise ValueError('mutation accepted')
    result = json.loads(
        rust('check', '-', '--target', TARGET, '--diagnostic-format=json', expected=1, source=source)
    )
    require(result['code'] == 'E72' and (result['line'], result['column']) == pos, 'wrong Rust rejection')
    rs = result['counterexample']
    for k in ('condition', 'family', 'cause'):
        require(py.get(k) == rs.get(k), 'mismatched E72 detail')
    return py, rs


def routes(source):
    module = compile_source(source, TARGET)
    body = Body(source, module, 'fork16')
    store = 'store cast[i] = base[i] & mask;'
    require(source.count(store) == 1, 'unexpected fork body')
    for index in range(16):
        # Alter exactly one route, preserve all four spec families and the helper.
        changed = source.replace(
            store, f'if i == {index} {{ store cast[i] = priv[i] & mask; }} else {{ {store} }}'
        )
        test = compile_source(body.interpreted_source(changed), TARGET)
        for w in reject(changed):
            require(
                w['condition'] == index + 2
                and w.get('family') == dict(binder='i', index=index)
                and w['cause'] == 'false',
                'wrong bad route',
            )
            args = arguments(test.procs['fork16'], w['inputs'], {})
            result = run(test, 'fork16', args)
            expected = run(module, 'fork16', args)
            require(result['result'] == expected['result'] == 16 and args[-1] == 1, 'routing precondition')
            require(
                [
                    j
                    for j, (a, b) in enumerate(
                        zip(result['objects']['cast'], expected['objects']['cast'], strict=True)
                    )
                    if a != b
                ]
                == [index],
                'replay failed',
            )
    print(
        'PASS fork16: 16 wrong routes, precise index, both encoders, 32 concrete witness replays',
        flush=True,
    )


def scope_sources(read):
    text = read('aid/reader.aid').split('fn width_for')[0]
    end = text.index('\n    ] {', text.index('ensures ['))
    # Strengthen all exits, including invalid tags without a confirmation.
    # No upper bound or predicate is inferred from the retry statement.
    term = 'reads(meta) > i + 1 + reads(clock) => observed(meta,i) == 0'
    explicit = ',\n        '.join(
        f'reads(meta) > {i} + 1 + reads(clock) => observed(meta,{i}) == 0' for i in range(4)
    )
    return tuple(
        text[:end] + ',\n        ' + aid_scope.ACCEPTED_TAG + ',\n        ' + part + text[end:]
        for part in (explicit, 'all i in 0..TRIES { ' + term + ' }')
    )


def prefix_controls(source):
    for n in (1, 4, 16, 32):
        text = PREFIX.replace('TRIES: u64 = 4', f'TRIES: u64 = {n}')
        mod = compile_source(text, TARGET)
        checked_ir(text, mod, True)
        for words, code in [([0] * n, 1), ([0] * (n - 1) + [42, 42], 0), ([0] * (n - 1) + [42, 0], 2)]:
            actual = trace(mod, 'sample', [{'reads': words}, {'reads': [59]}])
            require(actual['result'] == code, 'wrong confirmation')
            require(actual['observations']['meta'] == words, 'wrong polls')
            require(actual['observations']['data'] == ([] if code == 1 else [59]), 'wrong data read')
            checks = [] if code == 1 else ['data', 'meta']
            require(actual['acquire_order'] == ['meta'] * n + checks, 'wrong read order')
        reject(text.replace('stamp == 0', 'stamp != stamp'))
        reject(
            text.replace(
                'let value = acquire(data);\n    let confirm = acquire(meta);',
                'let confirm = acquire(meta);\n    let value = acquire(data);',
            )
        )
    for edit in (aid_scope.reversed_reads, aid_scope.early_exit):
        reject(edit(source))
    print(
        'PASS prefix: 1/4/16/32 last success, exhausted, changed, early exit, reversed confirmation, including Scope controls',
        flush=True,
    )


def compare(solver, name, sides, rounds):
    queries = []
    baseline = None
    for src in sides:
        mod = compile_source(src, TARGET)
        ir = checked_ir(src, mod, True)
        require(baseline is None or baseline == ir, 'different IR')
        baseline = ir
        queries.append(prove(solver, src)[name])
    require(queries[0] == queries[1], f'{name} has different queries')
    data = dict(
        source_bytes=[len(t.encode()) for t in sides], ir_sha256=sha256(baseline.encode()).hexdigest()
    )
    for encoder, query in queries[0].items():
        chunks = split_query(query)
        samples = []
        for i in range(rounds + 2):
            start = perf_counter_ns()
            timed_replay(solver, *chunks)
            elapsed = perf_counter_ns() - start
            if i >= 2:
                samples.append(elapsed)
        data[encoder] = dict(**formulae([query]), **stats(samples), samples_ns=samples)
        print(
            f'PASS {name} {encoder} identical SMT bytes={len(query)} requests={len(chunks[1])} replay_ns={stats(samples)}',
            flush=True,
        )
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--parser', action='store_true', help='run the standalone token corpus only')
    parser.add_argument('--ark', type=Path)
    parser.add_argument('--scope', type=Path)
    parser.add_argument('--lumen', type=Path)
    parser.add_argument('--json', type=Path)
    parser.add_argument('--rounds', type=int, default=10)
    args = parser.parse_args()
    if args.parser:
        parser_controls()
        return
    if not all([args.ark, args.scope, args.lumen]) or args.rounds < 1:
        parser.error('pass the three input directories and a positive round count')
    output(args.json, args.ark, args.scope, args.lumen)
    solver = z3_api()
    sources = {
        'stripe': formulations(reader(args.ark, aid_ark.MANIFEST)('aid/weave.aid')),
        'fork16': fork_sources(case(args.lumen)),
        'sample': scope_sources(reader(args.scope, aid_scope.MANIFEST)),
    }
    result = dict(
        z3=solver_bridge.version(),
        target=TARGET,
        cpu=sorted(os.sched_getaffinity(0)),
        machine=platform.machine(),
        unit='ns',
        warmup=2,
    )
    result['results'] = {name: compare(solver, name, sides, args.rounds) for name, sides in sources.items()}
    for target in ('aarch64', 'x86_64', 'riscv64', 'wasm32'):
        for name in ('stripe', 'fork16', 'sample'):
            if target == 'wasm32' and name == 'sample':
                continue
            modules = [compile_source(text, target, loops='keep') for text in sources[name]]
            for text, m in zip(sources[name], modules, strict=True):
                checked_ir(text, m, True)
            require(modules[0].ir == modules[1].ir, 'different kept loops')
            for level in range(4):
                require(
                    emit_bundle(modules[0].ir, target, level) == emit_bundle(modules[1].ir, target, level),
                    'changed machine code',
                )
    print(
        'PASS keep: 44 pairs of IR/assembly/objects O0-O3, three native targets plus Wasm for memory-only procedures',
        flush=True,
    )
    routes(sources['fork16'][1])
    prefix_controls(sources['sample'][1])
    if args.json:
        with args.json.open('x') as out:
            json.dump(result, out, indent=2, sort_keys=True)
            out.write('\n')


if __name__ == '__main__':
    main()
