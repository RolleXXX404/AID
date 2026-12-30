#!/usr/bin/env python3
"""Exercise the two supplied FrameGate contracts using the public mutation CLI."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from objectinfo import require

LAB = ROOT / 'verification/lab'
PLAN = LAB / 'framegate.json'


def command(*args, expected=(0,)):
    result = subprocess.run(
        [sys.executable, '-B', ROOT / 'aidc.py', *args], capture_output=True, timeout=1250
    )
    require(
        result.returncode in expected and not result.stderr,
        f'CLI returned {result.returncode}: {result.stderr[:600]!r}',
    )
    return result.stdout


def check_full(plan, data, outcome):
    """Distinguish a missing proof budget from a changed decision."""
    unresolved = [m for m in data['mutations'] if m['classification'] == 'UNKNOWN']
    if data['status'] != 'complete' or data['truncated'] or unresolved:
        reasons = sorted({m.get('reason') or 'unknown' for m in unresolved})
        cause = ', '.join(reasons) or data.get('reason') or 'truncated scan'
        raise ValueError(f'full scan incomplete: {len(unresolved)} unresolved mutations ({cause})')
    require(len(data['mutations']) >= len(plan['mutations']), 'incomplete generator')
    for item in plan['mutations']:
        matches = [m for m in data['mutations'] if m['mutant_sha256'] == item['mutant_sha256']]
        require(len(matches) == 1 and matches[0]['classification'] == outcome, 'plan result changed')


def exercise(directory, rust, all_sites):
    flags = ['--rust'] if rust else []
    selected = json.loads(PLAN.read_text(encoding='ascii'))
    cases = {case['id'] for case in selected['cases']}
    seen = {}
    for stem, outcome in [('FrameGate', 'different'), ('FrameGateHistory', 'contract_rejected')]:
        src = LAB / f'{stem}.aid'
        out = directory / f'{stem}.json'
        command('verify', '--mutate', src, '--plan', PLAN, '--budget-ms', '600000', *flags, '-o', out)
        report = json.loads(out.read_text(encoding='utf-8'))
        require(
            report['status'] == 'complete'
            and report['counts'][outcome] == 7
            and len(report['mutations']) == 7
            and {m['id'] for m in report['mutations']} == cases,
            f'incorrect seven-site result: {report["counts"]}',
        )
        seen[stem] = report
        for item in report['mutations']:
            label = item['id']
            result = json.loads(command('replay', out, '--case', label, *flags))
            require(result['verified'] and result['classification'] == outcome, 'wrong replay outcome')
            if outcome == 'different':
                pair = result['witness']
                require(pair['changed'] and pair == item['witness'], 'missing observed difference')
                if label == 'buffer':
                    require(
                        [pair[v]['slots']['cmd']['row']['surface'] for v in ('original', 'mutant')]
                        == [303, 101],
                        'wrong buffer witness',
                    )
                if label == 'extra-ready':
                    require(
                        pair['mutant']['acquire_order'] == ['ready', 'route', 'ready'], 'wrong extra read'
                    )
                if label == 'early-route':
                    require(
                        pair['mutant']['acquire_order'] == ['ready'] * 4 + ['route'], 'wrong failure read'
                    )
            else:
                for tool, diagnostic in item['frontends'].items():
                    require(
                        diagnostic['code'] == 'E72'
                        and diagnostic['counterexample']['cause'] in ('false', 'undefined'),
                        f'{stem} {label} {tool}: missing E72',
                    )
                    require(
                        result['counterexamples'][tool] == item['counterexamples'][tool],
                        f'{stem} {label} {tool}: replay did not use the reported inputs',
                    )
            print(f'PASS {stem} {label}: {outcome}, replay verified', flush=True)
        if all_sites:
            full = directory / f'{stem}-full.json'
            command('verify', '--mutate', src, '--budget-ms', '900000', *flags, '-o', full, expected=(0, 2))
            data = json.loads(full.read_text(encoding='utf-8'))
            print(f'{stem} full {data["status"]}: {data["counts"]}', flush=True)
            check_full(report, data, outcome)
            strong = stem == 'FrameGateHistory'
            require(
                len(data['mutations']) == 83
                and data['counts']
                == dict(
                    static_rejected=28,
                    contract_rejected=55 if strong else 17,
                    different=0 if strong else 38,
                    equivalent=0,
                    UNKNOWN=0,
                ),
                f'{stem}: changed default generator or classifications',
            )
    for tool, item in seen['FrameGate']['frontends'].items():
        other = seen['FrameGateHistory']['frontends'][tool]
        if tool == 'python':
            require((item['queries'], other['queries']) == (9, 19), 'initial clauses changed')
        if rust:
            require(item['ir_sha256'] == other['ir_sha256'], 'strengthening changed the executable IR')
    print('PASS 14 CLI replays, 7 distinct changes and 7 contract rejections', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    parser.add_argument('--all-sites', action='store_true', help='also try every generated variant')
    parser.add_argument('-o', '--output', type=Path, help='new output directory')
    args = parser.parse_args()
    if args.output:
        args.output.mkdir()
        exercise(args.output, args.rust, args.all_sites)
    else:
        with tempfile.TemporaryDirectory(prefix='aid-framegate-') as tmp:
            exercise(Path(tmp), args.rust, args.all_sites)


if __name__ == '__main__':
    main()
