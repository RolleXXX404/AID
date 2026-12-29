"""Recompute the archived native and proof statistics without compiling or timing code."""

from copy import deepcopy
from math import ceil
from statistics import median
import json
from pathlib import Path

from objectinfo import require

LOGS = Path(__file__).resolve().parents[2] / 'logs'
MODES = ['serial', 'serial_simd', 'tile', 'tile_simd']
AUTO_MODES = ['serial', 'tile_simd', 'tile', 'auto_simd']
KERNELS = {'matmul', 'transform'}


def read(name):
    return json.loads((LOGS / f'2026-12-29-matrix-{name}.json').read_text())


def recompute(samples):
    return {'median': median(samples), 'p95': sorted(samples)[ceil(len(samples) * 0.95) - 1]}


def integer(x):
    return type(x) is int and x > 0


def check_run(record, rounds, calls, modes):
    require(set(record['results']) == KERNELS, 'missing kernel')
    for paths in record['results'].values():
        require(set(paths) == {'success', 'early', 'last'}, 'missing execution path')
        for data in paths.values():
            raw = data['raw_ns']
            require(
                len(raw) == rounds and all(len(r) == 4 and all(map(integer, r)) for r in raw),
                'incomplete timing',
            )
            expected = {name: recompute([r[pos] / calls for r in raw]) for pos, name in enumerate(modes)}
            require(data['ns_per_call'] == expected, 'changed call statistics')
            speed = {}
            for name, i, j in [('simd', 1, 3), ('scalar', 0, 2), ('packed_vs_scalar', 0, 3)]:
                speed[name] = dict(
                    ratio=median(r[i] / r[j] for r in raw), wins=sum(r[i] > r[j] for r in raw)
                )
            require(data['speedups'] == speed, 'changed pairing')


def confirm(row, level, rounds, calls, proofs, modes=MODES):
    require(row['host'] == 'aarch64' and row['profile'] == 'neon' and row['cpu'] == 6, 'different host')
    require(
        row['rounds'] == rounds
        and row['reps'] == calls
        and row['level'] == level
        and row['modes'] == modes,
        'budget changed',
    )
    require([x['link'] for x in row['runs']] == ['direct', 'reverse'], 'link layout missing')
    for run in row['runs']:
        check_run(run, rounds, calls, modes)
    require(row['proof_rounds'] == proofs and row['proof_warmups'] == 2, 'wrong solver budget')
    require(
        set(row['proofs']) == {f'{k}_{stage}' for k in KERNELS for stage in ('base', 'raw', 'target')},
        'incomplete replay',
    )
    for data in row['proofs'].values():
        times = data['raw_ns']
        require(
            len(times) == proofs and integer(data['queries']) and integer(data['bytes']), 'bad proof sample'
        )
        require(all(len(r) == data['queries'] and all(map(integer, r)) for r in times), 'missing query')
        require(data['sum_ns'] == recompute([sum(t) for t in times]), 'changed proof statistics')
    return 2 * 2 * 3 * rounds, 6 * proofs


def negative(result):
    for fault in ('time', 'ratio', 'link', 'proof', 'size'):
        d = deepcopy(result)
        group = d['runs'][0]['results']['matmul']['success']
        if fault == 'time':
            group['raw_ns'].pop()
        elif fault == 'ratio':
            group['speedups']['simd']['ratio'] += 1
        elif fault == 'link':
            d['runs'][1]['link'] = 'direct'
        elif fault == 'proof':
            d['proofs']['transform_base']['raw_ns'][0].pop()
        else:
            d['proofs']['matmul_target']['queries'] += 1
        try:
            confirm(d, 3, 72, 262144, 24)
        except ValueError:
            continue
        raise ValueError(f'accepted damaged {fault} record')


def objects(standard):
    machine = read('a64')
    execution = read('targets')
    records = {}
    tallies = {'native': 0, 'node': 0, 'qemu': 0, 'rust_controls': 0}
    for row in execution['rows']:
        for key, value in row['executions'].items():
            require(key in tallies and integer(value), 'unexpected execution')
            tallies[key] += value
        for name, value in row['results'].items():
            key = (row['target'], row['profile'], row['level'], name)
            require(key not in records and integer(value['queries']), 'invalid verified object record')
            records[key] = value['sha256']
    require(execution['builds'] == len(records) == 216, 'incomplete code matrix')
    require(
        tallies == execution['summary'] == dict(native=8, node=8, qemu=36, rust_controls=3), 'bad totals'
    )
    require(execution['calls_per_run'] == 7169, 'different executable corpus')
    expected = {
        ('aarch64', profile, opt, name)
        for name in KERNELS
        for opt in range(4)
        for profile in (None, 'neon')
    }
    for row in machine['results']:
        key = ('aarch64', row['profile'], row['opt'], row['name'])
        require(
            key in expected and row['object_sha256'] == records[key], 'machine proof for a different object'
        )
        expected.remove(key)
        require(row['proof']['status'] == 'unsat', 'inconclusive object replay')
        if row['opt'] >= 2:
            mode = 'tile' if row['name'] == 'matmul' else 'serial'
            if row['profile']:
                mode += '_simd'
            image = standard[row['opt']]['code'][row['name']][mode]
            require(
                image['sha256'] == records[key] and image['instructions'] == row['instructions'],
                'measurement and object proof differ',
            )
    require(not expected and len(machine['controls']) == 8, 'missing A64 case')
    print('PASS 216 builds, 16 AArch64 symbol digests, eight exact timing controls')


def main():
    blocks = proofs = 0
    standard = {}
    for name, level, rounds, calls in [
        ('o2', 2, 48, 131072),
        ('o3', 3, 48, 131072),
        ('o3-repeat', 3, 72, 262144),
    ]:
        row = read(name)
        b, p = confirm(row, level, rounds, calls, 24)
        blocks += b
        proofs += p
        if level in standard:
            require(standard[level]['code'] == row['code'], 'different objects on repeat')
            for key, trial in row['proofs'].items():
                require(
                    standard[level]['proofs'][key]['sha256'] == trial['sha256'], 'different proof script'
                )
        standard[level] = row
        print('PASS', name, b, 'paired blocks and', p, 'proof batches')
    negative(standard[3])
    objects(standard)
    cases = read('shapes')
    require([item['extent'] for item in cases] == list(range(1, 9)), 'missing extent')
    for item in cases:
        b, p = confirm(item, 3, 24, 65536, 1)
        blocks += b
        proofs += p
        for key in KERNELS:
            if (item['extent'], key) in ((3, 'transform'), (4, 'matmul')):
                require(item['code'][key] == standard[3]['code'][key], 'different extent control')
    split = read('first-guard')
    require(
        [(r['level'], r['extent']) for r in split] == [(2, 7), (2, 8), (3, 7), (3, 8)], 'wrong guard trials'
    )
    for row in split:
        b, p = confirm(row, row['level'], 48, 65536, 2, AUTO_MODES)
        blocks += b
        proofs += p
        for name in KERNELS:
            trial = row['code'][name]
            require(
                (trial['tile_simd'] == trial['auto_simd']) == (name == 'transform'),
                'guard identity control',
            )
            if row['level'] == 3:
                require(
                    trial['tile_simd'] == cases[row['extent'] - 1]['code'][name]['tile_simd'],
                    'different tile',
                )
    print(f'PASS {blocks} blocks of four, {proofs} proof batches, eight extents and five refusals')
    print('exit 0')


if __name__ == '__main__':
    main()
