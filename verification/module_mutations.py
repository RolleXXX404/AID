#!/usr/bin/env python3
"""Check all generated changes and repeat their decisions on equivalent module spellings."""

import argparse
import json
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]

from objectinfo import require
from semantic_verify import analyze, replay
from test_mutation_limits import limits


def record(directory, label, report, rust):
    path = directory / f'{label}.json'
    with path.open('x', encoding='utf-8') as file:
        json.dump(report, file, indent=2, ensure_ascii=False)
        file.write('\n')
    loaded = json.loads(path.read_text(encoding='utf-8'))
    for item in loaded['mutations']:
        trial = replay(loaded, item['id'], rust=rust)
        require(
            trial['verified']
            and trial['classification'] == item['classification']
            and trial['checked_frontends'] == (['python', 'rust'] if rust else ['python']),
            f'wrong witness for {label} {item["id"]}',
        )
    print(f'PASS {label}: {len(loaded["mutations"])} replays {loaded["counts"]}', flush=True)


def check_limits(directory, rust):
    expected = None
    for label, source, operand in limits():
        report = analyze(source, rust=rust)
        require(
            report['status'] == 'complete' and not report['truncated'] and len(report['mutations']) == 9,
            f'missing mutations in {label}',
        )
        changes = [m for m in report['mutations'] if m['operator'] == 'limit']
        require(len(changes) == 2, 'missing limit alternatives')
        for change, value in zip(changes, ('3', '5'), strict=True):
            (edit,) = change['edits']
            require(
                edit['original'] == operand
                and edit['replacement'] == value
                and change['classification'] == 'different',
                f'wrong limit span or classification in {label}',
            )
        decisions = [(m['operator'], m['classification']) for m in report['mutations']]
        if expected is None:
            expected = decisions
        require(decisions == expected, 'module spelling changed decisions')
        record(directory, 'limit-' + label, report, rust)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    parser.add_argument('-o', '--output', type=Path, help='new output directory')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='aid-module-mutations-') as name:
        directory = args.output or Path(name)
        if args.output:
            directory.mkdir()
        check_limits(directory, args.rust)


if __name__ == '__main__':
    main()
