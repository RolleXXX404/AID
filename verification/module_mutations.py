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
from test_mutation_calls import ABSTRACT, callers, chains, unrolled
from test_mutation_limits import integer_uses, limits
from verification.frame_gate import command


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


def check_calls(directory, rust):
    for label, source, proc, callee, condition in callers():
        report = analyze(source, proc=proc, operators=['invert'], rust=rust)
        require(
            report['status'] == 'complete' and report['counts']['contract_rejected'] == 1,
            f'{label}: lost E76',
        )
        (item,) = report['mutations']
        for frontend, diag in item['frontends'].items():
            data = item['counterexamples'][frontend]
            require(
                diag['code'] == 'E76'
                and data['failed_call'] == callee
                and data['recheck']['condition'] == condition
                and int(data['arguments']['n']) >= 4
                and data['acquire_order'] == (['a'] if label == 'signals' else []),
                f'{frontend}: imprecise E76 for {label}',
            )
        record(directory, 'call-' + label, report, rust)


def check_completed_calls(directory, rust):
    for label, source, code, names in chains():
        report = analyze(source, operators=['invert'], rust=rust)
        require(
            report['status'] == 'complete' and report['counts']['contract_rejected'] == 1,
            f'{label}: lost {code}',
        )
        (item,) = report['mutations']
        for frontend, diag in item['frontends'].items():
            proof = item['counterexamples'][frontend]
            completed = proof['recheck']['completed_calls']
            require(
                diag['code'] == code and [row['callee'] for row in completed] == names,
                f'{frontend}: wrong completed calls in {label}',
            )
            if code == 'E76':
                require(
                    proof['failed_call'] == 'hw::bounded' and int(proof['arguments']['n']) >= 4,
                    'wrong failing call',
                )
                require(
                    proof['acquire_order'] == (['first'] if label == 'signal' else []), 'wrong prefix reads'
                )
                expected = '0' if label == 'same-name' else proof['arguments']['n']
                if label == 'wide':
                    require(expected == str(2**64 - 1), 'truncated u64 helper value')
                require(
                    all(s['result'] == s['arguments']['n'] == expected for s in completed),
                    'unconfirmed helper arguments or result',
                )
        record(directory, 'chain-' + label, report, rust)
    control = analyze(ABSTRACT, operators=['invert'], rust=rust)
    (item,) = control['mutations']
    require(
        control['status'] == 'UNKNOWN'
        and item['classification'] == 'UNKNOWN'
        and 'concrete helper results' in item['reason']
        and all(d['code'] == 'E76' for d in item['frontends'].values()),
        'a purely abstract violation cannot be replayed as a concrete counterexample',
    )
    with (directory / 'chain-abstract.json').open('x', encoding='utf-8') as file:
        json.dump(control, file, indent=2, ensure_ascii=False)
        file.write('\n')
    print('PASS abstract helper control: E76 remains UNKNOWN without a real witness', flush=True)


def check_unrolled(directory, rust):
    for label, src, index, total in unrolled():
        report = analyze(src, operators=['invert'], rust=rust)
        require(
            report['status'] == 'complete' and report['counts']['contract_rejected'] == 1,
            'missing unrolled E76',
        )
        item = report['mutations'][0]
        for lang, diagnostic in item['frontends'].items():
            proof = item['counterexamples'][lang]
            selected = proof['recheck']['expanded_call']
            require(
                diagnostic['code'] == 'E76'
                and selected['instance'] == index
                and selected['instances'] == total,
                f'{lang}: wrong unrolled call',
            )
            require(
                len(proof['recheck'].get('completed_calls', [])) == index - 1
                and int(proof['arguments']['n']) >= 4,
                'wrong earlier calls or arguments',
            )
            if label == 'second':
                require(
                    proof['acquire_order'] == ['first', 'probe', 'probe'],
                    'a later read entered the witness',
                )
        record(directory, 'loop-' + label, report, rust)


def check_integer_uses(directory, rust):
    expected = {}
    for kind, label, src, operand in integer_uses():
        report = analyze(src, operators=[kind], rust=rust)
        items = report['mutations']
        require(
            report['status'] == 'complete' and len(items) == (3 if kind == 'boundary' else 4),
            f'missing {kind} change for {label}',
        )
        actual = [edit['replacement'] for m in items for edit in m['edits'] if edit['original'] == operand]
        require(actual == (['5', '7'] if kind == 'boundary' else ['1']), 'wrong constant alternatives')
        decisions = [m['classification'] for m in items]
        require(decisions == expected.setdefault(kind, decisions), 'inconsistent integer decisions')
        record(directory, kind + '-' + label, report, rust)


def check_files(directory, rust):
    flags = ['--rust'] if rust else []
    with tempfile.TemporaryDirectory(prefix='aid-module-files-') as name:
        lib = Path(name) / 'hw.aid'
        src = Path(name) / 'caller.aid'
        lib.write_text(
            'module hw {pub const TRIES: u32=4; pub fn s(n:u32)->u32 requires [n<4]=n;}', encoding='ascii'
        )
        src.write_text(
            'use hw::TRIES as N; use hw::s as convert;\n'
            'proc f(x:u32)->u32 uses[] { guard x<4 else return 0; return convert(x); }\n'
            'proc poll(s:signal<u32>)->u32 uses[acquire(s)] { do {let v=acquire(s);} '
            'when v==0 limit N exhausted return 0; return 1; }',
            encoding='ascii',
        )
        for proc, operator, count in [('f', 'invert', 1), ('poll', 'limit', 2)]:
            path = directory / f'files-{operator}.json'
            command(
                'verify',
                src,
                '--module',
                lib,
                '--mutate',
                '--proc',
                proc,
                '--operator',
                operator,
                *flags,
                '-o',
                path,
            )
            report = json.loads(path.read_text(encoding='utf-8'))
            require(
                report['status'] == 'complete' and len(report['mutations']) == count,
                'incomplete file analysis',
            )
            require(
                [entry['name'] for entry in report['files']] == ['hw.aid', 'caller.aid'], 'wrong file map'
            )
            for item in report['mutations']:
                result = json.loads(command('replay', path, '--case', item['id'], *flags))
                require(result['verified'], 'failed multi-file CLI replay')
                if operator == 'limit':
                    require(
                        item['edits'][0]['original'] == 'N' and item['classification'] == 'different',
                        'wrong alias span',
                    )
                else:
                    require(result['counterexamples']['python']['failed_call'] == 'hw::s', 'lost origin')
    print('PASS two-file CLI: 2 aliased limits and 1 aliased E76', flush=True)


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
        check_integer_uses(directory, args.rust)
        check_calls(directory, args.rust)
        check_completed_calls(directory, args.rust)
        check_unrolled(directory, args.rust)
        check_files(directory, args.rust)


if __name__ == '__main__':
    main()
