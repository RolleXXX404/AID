"""Recheck both contract sets, local changes and rollback in one editing session."""

import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path

from objectinfo import require
from proof_profile import Session
from verification.proof_edits import PYTHON, RUST, benchmark_source, process
from verification.serpent import application, changed, steering
from verification.serpent_variant import corruptions, original_change, substitute, variant


def trials(old, full, edits):
    for name, e in sorted(edits.items()):
        status = 'E76' if name == 'wrong-delta' else e['status']
        yield name, changed(old, e), e['status'], changed(full, e), status
    for name, pattern, replacement in corruptions():
        yield (
            name,
            original_change(old, name, pattern, replacement),
            'OK',
            substitute(full, pattern, replacement),
            'E72',
        )


def run(name, cli, group, old, full, mutations):
    steps = []
    with process(cli, ['--group-claims', str(group), '--require-sumsq', 'radius']) as submit:

        def check(title, text, claims, misses):
            row, ms = submit(text)
            require(
                row['ok'] and row['sumsq'] == ['radius'],
                f'{name} {title} {row.get("error", {}).get("code")}',
            )
            procs = row['procedures']
            require(sum(r['conditions'] for r in procs) == claims, 'incomplete contract set')
            active = [r['procedure'] for r in procs if not r['reused']]
            if misses is not None:
                require(active == misses, f'{name} {title}: changed dependencies {active}')
            counts = row['solver_queries'], row['reused_queries']
            steps.append((title, counts, active))
            print(
                name,
                group,
                title,
                claims,
                'claims',
                *counts,
                'queries new / reused',
                sum(r['smt_bytes'] for r in procs),
                'SMT bytes',
                f'{ms:.3f} ms',
                flush=True,
            )
            return active

        require(len(check('base', old, 230, None)) == 27, 'cache was not empty')
        check('base repeat', old, 230, [])
        active = check('stronger', full, 292, None)
        require(
            'tick' in active
            and 'archive' in active
            and 'turnBack' in active
            and 'hunt' in active
            and 'prepared' in active
            and 'radius' not in active,
            'missing invalidation',
        )
        print('Rechecked', *active, flush=True)
        check('stronger repeat', full, 292, [])
        body, law = steering(full)
        check('implementation', body, 292, ['steer'])
        check('contract', law, 292, ['steer', 'tick'])
        counts = [Counter(), Counter()]
        for key, before, a, after, b in mutations:
            seen = []
            for i, (text, expected) in enumerate([(before, a), (after, b)]):
                row, _ = submit(text)
                actual = 'OK' if row['ok'] else row['error']['code']
                require(
                    actual == expected, f'{name} group {group} {key} {i}: expected {expected}, got {actual}'
                )
                counts[i][actual] += 1
                seen.append(actual)
                if row['ok']:
                    require(
                        row['sumsq'] == ['radius']
                        and sum(p['conditions'] for p in row['procedures']) == 230,
                        'unexpected accepted revision',
                    )
                    steps.append((key, i, actual))
                else:
                    issue = row['error']
                    steps.append((key, i, actual, issue['line'], issue['column']))
            print(name, group, key, *seen, flush=True)
            # Especially important when the rejected edit had been proved
            # in the immediately preceding, less restrictive source.
            row, _ = submit(full)
            require(
                row['ok'] and row['solver_queries'] == 0 and row['sumsq'] == ['radius'],
                'failed edit evicted the stronger proof',
            )
        check('base revert', old, 230, [])
        check('stronger revert', full, 292, [])
        require((counts[0]['OK'], counts[1]['OK']) == (9, 0), 'unexpected number of survivors')
        print(name, group, 'before', dict(counts[0]), 'after', dict(counts[1]), flush=True)
    return steps


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    options = parser.add_mutually_exclusive_group()
    options.add_argument('--group', choices=(1, 8), type=int)
    options.add_argument(
        '--samples', type=int, help='measure paired edits on the strengthened game in groups of 8'
    )
    args = parser.parse_args()
    base, edits = application(args.source)
    with Session():
        full = variant(base)
    print('SHA256', sha256(base.encode()).hexdigest(), sha256(full.encode()).hexdigest(), flush=True)
    if args.samples is not None:
        require(1 <= args.samples <= 32, 'expected 1..32 samples')
        benchmark_source(full, args.samples, claims=292, queries=128, contract_queries=16)
        return
    mutants = list(trials(base, full, edits))
    require(len(mutants) == 17 and len({k for k, *_ in mutants}) == 17, 'missing controls')
    for group in [args.group] if args.group is not None else (1, 8):
        p = run('Python', PYTHON, group, base, full, mutants)
        r = run('Rust', RUST, group, base, full, mutants)
        require(p == r, 'different invalidation, diagnostics or recovery')
        print(
            'PASS group',
            group,
            '17 comparisons, exact recovery and diagnostic positions in both',
            flush=True,
        )


if __name__ == '__main__':
    main()
