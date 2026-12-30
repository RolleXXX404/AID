#!/usr/bin/env python3
"""Exercise structural mutations and every CLI replay against a pinned external case."""

from collections import Counter
import argparse
from itertools import permutations, product
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from objectinfo import require
from semantic_verify import replay
from verification.frame_gate import command
from verification.proof_cases import reader
from verification.vector.kernels import VESPER
from verification.vesper import with_channels, with_priority


def rejected(item, clause):
    require(item['classification'] == 'contract_rejected', 'expected a contract rejection')
    for diagnostic in item['frontends'].values():
        c = diagnostic.get('counterexample', {})
        require(
            diagnostic.get('code') == 'E72' and c.get('cause') == 'false' and c.get('condition') == clause,
            'wrong diagnostic or condition',
        )


def priority(item, full):
    site = item['site']
    order = tuple(site['order'])
    require([c['code'] for c in site['checks']] == [3, 4, 5], 'unexpected refusal codes')
    if full:
        rejected(item, 24 if order[0] == 1 else 23)
    else:
        require(
            item['classification'] == 'different' and 'result' in item['witness']['changed'],
            'missing return-code difference',
        )
    require(
        [c['failed'] for c in item['conflicts']] == [[1, 2], [1, 3], [2, 3], [1, 2, 3]], 'missing conflict'
    )
    for conflict in item['conflicts']:
        require(conflict['status'] == 'reachable', 'conflict not reached')
        pair = conflict['witness']
        request, job, log, epoch, grant, _ = pair['input']
        packet = request['row']
        # Determine the actual priority independently of both mutated
        # bodies and their encoded predicates.
        attempt = grant['reads']
        stamps = epoch['reads']
        require(
            len(stamps) == 2
            and stamps[0] == packet['id'] != 0
            and 1 <= len(attempt) <= 4
            and attempt[-1] == stamps[0]
            and stamps[0] not in attempt[:-1],
            'wrong retry prefix',
        )
        errors = (stamps[1] != packet['id'], packet['plane'] >= 4, packet['base'] + 921600 >= 1 << 64)
        failed = [i + 1 for i, yes in enumerate(errors) if yes]
        require(failed == conflict['failed'], 'unexpected input for a conflict')
        for side, priority in (('original', (1, 2, 3)), ('mutant', order)):
            out = pair[side]
            require(out['result'] == 2 + next(i for i in priority if i in failed), 'wrong status')
            require(
                out['receipts']['src'] == request and out['slots'] == dict(job=job, log=log),
                'changed a resource on refusal',
            )
            require(
                out['acquire_order'] == ['epoch'] + ['grant'] * len(attempt) + ['epoch'],
                'unexpected signal order',
            )
            require(
                [a['action'] for a in out['actions']] == ['cancel', 'cancel', 'retain']
                and all(c['initial'] == c['final'] for c in out['cursors'].values()),
                'wrong disposition',
            )
    return order


def store_bit(item, full):
    site = item['site']
    lane, bit = site['index'], site['bit']
    require(
        site['resource'] == 'dst'
        and len(site['iterations']) == 1
        and site['iterations'][0]['value'] == lane,
        'incorrect store coordinates',
    )
    endpoint = bit == 0 and lane in (0, 15)
    if full or endpoint:
        rejected(item, (2 if lane == 0 else 3) if endpoint else lane + 4)
        traces = item['counterexamples'].values()
    else:
        require(item['classification'] == 'different', 'expected a surviving bit change')
        traces = [item['witness']]
    for pair in traces:
        expected = [
            0xFF000000 | ((x & 255) << 16) | (x & 0xFF00) | ((x >> 16) & 255) for x in pair['input'][0]
        ]
        require(pair['original']['objects']['dst'] == expected, 'original color mismatch')
        expected[lane] ^= 1 << bit
        require(
            pair['mutant']['objects']['dst'] == expected and pair['changed'] == ['objects'],
            'changed more than one bit or one iteration',
        )
    return lane, bit


def totals(queries):
    records = list(queries)
    return dict(bytes=sum(x['bytes'] for x in records), queries=sum(x['queries'] for x in records))


def verify(folder, source, proc, operator, inspect, expected, full, rust):
    flags = ['--rust'] if rust else []
    prefix = proc + ('_strong' if full else '_original')
    src = folder / (prefix + '.aid')
    report = folder / (prefix + '.json')
    src.write_text(source, encoding='utf-8')
    command(
        'verify',
        '--mutate',
        src,
        '--proc',
        proc,
        '--operator',
        operator,
        '--budget-ms',
        '900000',
        *flags,
        '-o',
        report,
    )
    data = json.loads(report.read_text(encoding='utf-8'))
    rows = data['mutations']
    require(
        data['status'] == 'complete' and not data['truncated'] and len(rows) == len(expected),
        'incomplete mutation enumeration',
    )
    require({inspect(item, full) for item in rows} == expected, 'wrong mutation sites')
    for item in rows:
        result = json.loads(command('replay', report, '--case', item['id'], *flags))
        require(
            result['verified']
            and result['classification'] == item['classification']
            and result['checked_frontends'] == list(item['frontends']),
            'wrong replay outcome',
        )
        for key in ('site', 'witness', 'counterexamples', 'conflicts'):
            require(result.get(key) == item.get(key), f'{item["id"]} changed {key}')
    # Keep embedded source and concrete histories in the temporary directory.
    print(
        json.dumps(
            dict(
                case=prefix,
                counts=dict(Counter(m['classification'] for m in rows)),
                cli_replays=len(rows),
                frontends=list(data['frontends']),
                module_proof=data['frontends']['python'],
                relation=totals(m['relation'] for m in rows if 'relation' in m),
                conflicts=totals(c['query'] for m in rows for c in m.get('conflicts', [])),
                pinned=totals(t['recheck'] for m in rows for t in m.get('counterexamples', {}).values()),
                timings=data['timings'],
            ),
            sort_keys=True,
        ),
        flush=True,
    )
    return data['frontends']['python'].get('ir_sha256')


def archive(read, rust):
    """Recheck the original version 1 records including every violation stamp."""
    for stem, expected in (('weak', 'different'), ('dispatch', 'contract_rejected')):
        report = json.loads(read(f'reports/{stem}.json'))
        rows = report['mutations']
        require(len(rows) == 200 and report['status'] == 'complete', 'incomplete archived report')
        counts = Counter()
        historical = 0
        for item in rows:
            try:
                check = replay(report, item['id'], rust)
            except Exception as error:
                raise ValueError(f'{stem} {item["id"]} did not replay') from error
            require(
                check['verified'] and check['classification'] == item['classification'], 'changed result'
            )
            require(
                check['checked_frontends'] == (['python', 'rust'] if rust else ['python']),
                'missing frontend',
            )
            counts[check['classification']] += 1
            historical += len(check.get('current_rechecks', {}))
        require(counts == {'static_rejected': 84, expected: 116}, 'unexpected classification counts')
        print(
            f'PASS {stem} 200 archived replays {dict(counts)}, {historical} previous command fingerprints',
            flush=True,
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('project', type=Path)
    parser.add_argument('--rust', action='store_true')
    parser.add_argument('--archive', action='store_true', help='only replay all 400 historical mutations')
    args = parser.parse_args()
    read = reader(args.project, VESPER)
    if args.archive:
        archive(read, args.rust)
        return
    queue = read('aid/queue.aid')
    terrain = read('aid/terrain.aid')
    strip = terrain[terrain.index('fn rgba') : terrain.index('proc map_cell')]
    orders = set(permutations((1, 2, 3))) - {(1, 2, 3)}
    bits = set(product(range(16), range(0, 32, 8)))
    print('Vesper SHA256SUMS', VESPER, flush=True)
    with TemporaryDirectory() as work:
        for proc, operator, inspect, expected, sources in (
            ('dispatch', 'priority', priority, orders, (queue, with_priority(queue))),
            ('convert16', 'store_bit', store_bit, bits, (strip, with_channels(strip))),
        ):
            hashes = [
                verify(Path(work), source, proc, operator, inspect, expected, bool(i), args.rust)
                for i, source in enumerate(sources)
            ]
            if args.rust:
                require(hashes[0] and hashes[0] == hashes[1], 'strengthening postconditions changed IR')
    print('PASS 138 CLI replays, 40 simultaneous failure scenarios, 128 individual bit changes')


if __name__ == '__main__':
    main()
