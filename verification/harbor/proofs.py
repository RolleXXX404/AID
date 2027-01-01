"""Matched trials of the Harbor guards in a running compiler, with and without proof reuse."""

import argparse
from math import ceil
from pathlib import Path
from statistics import median

from objectinfo import require
from verification.harbor import read_case
from verification.harbor.intervals import variants, change
from verification.proof_edits import PYTHON, RUST, process


def benchmark(label, exe, group, name, pair, expected, samples, *, changed=None):
    flags = ['--group-claims', str(group)]
    counts = (expected, expected) if type(expected) is int else expected
    for cache in (False, True):
        # Warm each distinct set of formulas separately before recording.
        # Alternate each pair's order to balance position and thermal drift.
        data = [[], []]
        meta = {}
        with process(exe, flags + ([] if cache else ['--cache-bytes', '0'])) as submit:
            for i in range(-1, samples):
                for which in (1, 0) if i % 2 else (0, 1):
                    result, ms = submit(pair[which])
                    require(result['ok'] and result['group_size'] == group, 'proof rejected')
                    procs = result['procedures']
                    conditions = sum(p['conditions'] for p in procs)
                    size = sum(p['smt_bytes'] for p in procs)
                    queries = sum(p['queries'] for p in procs)
                    require(conditions == counts[which] and queries > 0, 'coverage changed')
                    if group == 1:
                        require(queries == counts[which], 'unexpected group size one count')
                    require(
                        meta.setdefault(which, (size, queries)) == (size, queries), 'unstable query shape'
                    )
                    if i >= 0:
                        require(result['solver_queries'] == (0 if cache else queries), 'unexpected reuse')
                        data[which].append(round(ms, 6))
            if cache:
                if changed is not None:
                    allowed, bad = changed
                    accepted, _ = submit(allowed)
                    require(accepted['ok'] and accepted['solver_queries'] > 0, 'bad weak control')
                elif name == 'gate':
                    bad = change(pair[1], 'guard input.command in 1..13', 'guard input.command in 0..13')
                else:
                    bad = change(
                        pair[1], 'guard h == ticket else return 0;', 'guard h == ticket else return 1;'
                    )
                problem, _ = submit(bad)
                require(not problem['ok'] and problem['error']['code'] == 'E72', 'stale proof accepted')
                for text in pair:
                    row, _ = submit(text)
                    require(
                        row['ok'] and row['solver_queries'] == 0, 'failed edit spoiled a proven revision'
                    )
        for side, elapsed in enumerate(data):
            size, queries = meta[side]
            print(
                'PASS',
                label,
                name,
                group,
                'repeat' if cache else 'fresh',
                ('strong' if changed is not None else 'range') if side else 'base',
                size,
                'SMT bytes',
                queries,
                'queries',
                queries if cache else 0,
                'reused',
                f'median {median(elapsed):.3f} ms p95 {sorted(elapsed)[ceil(samples * 0.95) - 1]:.3f} ms',
                elapsed,
                flush=True,
            )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--samples', type=int, default=20)
    parser.add_argument(
        '--obligations', action='store_true', help='compare 27 and 36 claims on the same body'
    )
    options = parser.parse_args()
    require(options.samples > 0, 'positive sample count required')
    files = read_case(options.source)
    if options.obligations:
        from verification.harbor.obligations import strengthened, policies

        source = files['src/port.aid'].decode()
        pair = (source, strengthened(source))
        changed = tuple(policies(text)['premature'] for text in pair)
        for group in (1, 8):
            for label, exe in [('Python', PYTHON), ('Rust', RUST)]:
                benchmark(label, exe, group, 'port', pair, (27, 36), options.samples, changed=changed)
                print('PASS', label, group, 'unchanged edit: weaker proved, stronger E72, both recovered')
        return
    base, updated, _ = variants(files)
    for group in (1, 8):
        for name, expected in (('port', 27), ('gate', 13)):
            for label, exe in [('Python', PYTHON), ('Rust', RUST)]:
                benchmark(label, exe, group, name, (base[name], updated[name]), expected, options.samples)


if __name__ == '__main__':
    main()
