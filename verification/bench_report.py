#!/usr/bin/env python3
"""Recompute the reported medians and wins from complete, local paired samples."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from statistics import median

ROOT = Path(__file__).resolve().parents[1]
GUARDS = ['unfused', 'aid', 'rust', 'matched']
ACCESS = ['split', 'combined', 'fixed', 'rust_split', 'rust_pair', 'rust_fixed']


def require(condition, message):
    if not condition:
        raise ValueError(message)


def times(rows, count, columns):
    require(len(rows) == count and all(len(row) == columns and
            all(type(v) is int and v > 0 for v in row) for row in rows), 'invalid samples')


def build(data):
    for name, digest in data['sources'].items():
        path = (ROOT / ('' if 'base' in data else 'examples') / name).resolve()
        require(path.is_relative_to(ROOT / 'examples') and sha256(path.read_bytes()).hexdigest() == digest,
                f'wrong measurement source {name}')
    wanted = {'notify', 'queue'} if 'base' in data else {'backend', 'bundle', 'unchanged', 'one edit'}
    require(set(data['results']) == wanted and data['pairs'] >= 8 and data['pairs'] % 2 == 0,
            'missing benchmark workload or unbalanced pairs')
    for test, record in data['results'].items():
        rows = record['pairs_ns']
        times(rows, data['pairs'], 2)
        samples = [median(column) for column in zip(*rows, strict=True)]
        ratio = median(a/b for a, b in rows)
        wins = sum(a > b for a, b in rows)
        gain = ratio >= 1.05 and wins * 4 >= len(rows) * 3
        require(record['median_ns'] == samples and record['wins'] == wins
                and record['median_ratio'] == ratio and record['clear_gain'] is gain,
                f'wrong paired result: {test}')
        print(f'{test:16} {samples[0]/1e6:8.3f} {samples[1]/1e6:8.3f} ms  '
              f'{ratio:.3f}x  wins {wins}/{len(rows)}  clear={gain}')


def native(data):
    names = data['order']
    require(names in (GUARDS, ACCESS), 'unexpected column order')
    count, iters = data['blocks'], data['iterations']
    require(count >= 2*len(names) and count % len(names) == 0 and iters > 0, 'unbalanced blocks')
    ratios = (['unfused/aid', 'rust/aid', 'matched/aid'] if names == GUARDS else
              ['split/combined', 'split/fixed', 'combined/fixed', 'rust_split/split',
               'rust_pair/combined', 'rust_fixed/fixed'])
    require(data.get('ratios', ratios) == ratios, 'unexpected comparison order')
    comparisons = [tuple(names.index(v) for v in key.split('/')) for key in ratios]
    tests = ({'bytes_valid', 'bytes_mixed', 'queue_8', 'queue_valid', 'queue_mixed', 'client_local'}
             if names == GUARDS else {'ready', 'edges', 'client_8'})
    require(set(data['functions']) == (set(GUARDS) if names == GUARDS else {'aid', 'rust'}),
            'unexpected implementations')
    table = json.loads((ROOT / 'reviewed.json').read_text(encoding='utf-8'))['aarch64']
    for name, digest in data['functions']['aid'].items():
        require(table[name]['sha256'] == digest, f'unexpected measured function: {name}')
    print('Ratios', ', '.join(ratios))
    checksums = {}
    for layout in ('forward', 'reverse'):
        part = data[layout]
        expected = {f'{label}_{symbol}' for label, group in data['functions'].items() for symbol in group}
        require(set(part['addresses']) == expected and set(part['measurements']) == tests,
                'incomplete layout')
        for test, rec in part['measurements'].items():
            require(checksums.setdefault(test, rec['checksum']) == rec['checksum'], 'layouts disagree')
            rows = rec['blocks_ns']
            times(rows, count, len(names))
            med = [median(col)/iters for col in zip(*rows, strict=True)]
            factors, wins = [], []
            for a, b in comparisons:
                factors.append(median(row[a]/row[b] for row in rows))
                wins.append(sum(row[a] > row[b] for row in rows))
            require(rec['median_ns_per_iteration'] == med and rec['median_ratios'] == factors
                    and rec['wins'] == wins, f'bad summary {layout}/{test}')
            detail = ' '.join(f'{r:.3f}x({w}/{count})' for r, w in zip(factors, wins, strict=True))
            print(f'{layout:8} {test:14} {detail}')


def check(path):
    data = json.loads(path.read_text(encoding='utf-8'))
    require(data['dirty'] is False and re.fullmatch('[a-f0-9]{40}', data['revision']),
            'expected a clean source revision')
    print(path.name, data['revision'][:7], 'CPU', data['affinity'])
    if 'blocks' in data:
        native(data)
    else:
        build(data)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', nargs='+', type=Path)
    for source in parser.parse_args().input:
        check(source)
