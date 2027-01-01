#!/usr/bin/env python3
"""Recount the published nine-ring EL0 matrices without replaying the guest."""
import argparse
from pathlib import Path
import re
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verification.core_revisions import NOTIFICATION_REVISION, PINS, REVISION

PROFILE = [('direct', 'A0', '4K', n) for n in (1, 2, 4, 8, 12)] + [('UEFI/ACPI', 'A2', '16K', 12)]
CAPS = {1: 8, 2: 10, 4: 14, 8: 4125, 16: 38, 32: 70, 64: 134, 128: 262, 256: 518}
FIXED = '@aid:user name=init text="AID fixed n=8 sq_checks=4129 cq_checks=4130"'
STAMP = '34cfbafaedfe08fff92a339a190be5bc4529cf214112fde8d90ffe3205fe241e'
NOTIFICATION_STAMP = 'de20cee4f379c35ffa2963a22aa9ae58bc5b94ab01545874a3288cbf2335218c'
MATRICES = {
    REVISION: (STAMP, (604, 615, 620, 620, 620, 593)),
    NOTIFICATION_REVISION: (NOTIFICATION_STAMP, (612, 625, 630, 630, 630, 603)),
}
RING_FIELDS = frozenset('n sq cq cancel retain full wake reverse stream start end'.split())


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify(text, *, revision=REVISION[:7]):
    """Check counts from raw lines, then compare them with summaries and any report tables."""
    require(revision in PINS and PINS[revision] in MATRICES, 'unsupported core revision')
    expected = PINS[revision]
    return verify_matrix(text, expected, *MATRICES[expected])


def verify_matrix(text, revision, source_stamp, expected_checks):
    """Recount the same nine ring capacities on an explicitly identified kernel."""
    records = text.rstrip().splitlines()
    archives = [line for line in records if line.startswith('aid-core ') and line.endswith('(Git archive)')]
    require(len(expected_checks) == len(PROFILE) and archives == [f'aid-core {revision} (Git archive)'],
            'different or ambiguous core archive')
    if records and records[-1].startswith('Report: '):
        records.pop()
    if text.startswith('# Прогон'):
        require(records[-2:] == ['PASS: complete experiment', '```'], 'unfinished run')
    else:
        require(records and (records[-1] in ('PASS: complete experiment', 'exit 0')
                            or records[-1].endswith(', exit 0')), 'unfinished run')
    require('AID live FAIL' not in text and 'с локальными изменениями' not in text, 'failed or dirty run')
    seeded = 'TEST ONLY: nonzero initial SQ/CQ cursors' in text
    clients = [line for line in records if line.startswith('PASS live client:')]
    profiles = {f'PASS live client: {7+2*fixed+modular} functions, '
                f'{324+72*fixed+72*modular} bytes match the packaged init': (fixed, modular)
                for fixed in (False, True) for modular in (False, True)}
    require(len(clients) == 1 and clients[0] in profiles, 'unexpected client')
    fixed, modular = profiles[clients[0]]
    if text.startswith('# Прогон'):
        summary = text.split('## Вывод', 1)[0]
        pins = [line for line in summary.splitlines() if line.startswith('- AID Core ')]
        require(pins == [f'- AID Core `{revision}`.'], 'different or ambiguous core in summary')
        table = [line for line in summary.splitlines() if line.startswith(('| direct |', '| UEFI/ACPI |'))]
        require(len(table) == 2 * len(PROFILE), 'wrong number of boot or ring rows')
        require(
            '**Результат — успех, код 0.**' in summary
            and all(f'`{field}=0`' in summary for field in ('rings', 'polls', 'user_leaked')),
            'missing successful status or cleanup summary',
        )
        if fixed:
            require(
                '24774 вызовов выбора строки SQ и 24780 вызовов выбора строки CQ' in summary,
                'wrong fixed-call summary',
            )
    stamp = (
        'restored disposable archive, source stamp'
        if seeded
        else 'unchanged abi, boot, kernel, tools/aidctl and user/sys'
    )
    stamps = [line for line in records if line.startswith(
        ('PASS restored disposable archive, source stamp:', 'PASS unchanged abi, boot, kernel, tools/aidctl and user/sys:')
    )]
    require(stamps == [f'PASS {stamp}: {source_stamp}'], 'missing or ambiguous source stamp')
    lines = [
        line
        for line in records
        if line.startswith(
            (
                '@aid:user name=init text="AID live SQ/CQ',
                '@aid:user name=init text="AID fixed',
                '@aid:objs ',
                '@aid:pools ',
                'PASS LIVE ',
                'PASS ROLLOVER ',
                'PASS EL0 ',
                'PASS SEEDED EL0 ',
            )
        )
        or (line.startswith('@aid:user ') and ' text="AID modular' in line)
    ]
    width = 13 + int(fixed) + int(modular)
    require(len(lines) == len(PROFILE) * width, 'wrong number of events')
    totals = {k: 0 for k in ('sq', 'cq', 'cancel', 'retain', 'full', 'reverse', 'stream')}
    wakes = []
    probes = []
    for i, (boot, level, granule, cpus) in enumerate(PROFILE):
        group = lines[i * width : (i + 1) * width]
        if modular:
            probe = re.fullmatch(
                r'@aid:user name=init text="AID modular n=8 calls=([1-9][0-9]{0,2}) '
                r'ready=3 exhausted=([1-9][0-9]{0,2})"',
                group.pop(3),
            )
            require(
                probe and 4 <= int(probe[1]) <= 601 and int(probe[1]) == 3 + int(probe[2]),
                'invalid modular CQ counts or placement',
            )
            probes.append(int(probe[1]))
        if fixed:
            require(group.pop(3) == FIXED, 'wrong fixed-call counts or placement')
        sq = cq = wake = 0
        for line, (n, expected) in zip(group[:9], CAPS.items(), strict=True):
            fields = re.fullmatch(r'@aid:user name=init text="AID live SQ/CQ (.+)"', line)
            require(fields, 'not a ring event')
            items = fields[1].split()
            require(len(items) == len(RING_FIELDS)
                    and all(re.fullmatch(r'[a-z]+=(?:0|[1-9][0-9]{0,9})', field) for field in items),
                    'invalid ring word')
            row = {k: int(v) for k, v in (field.split('=') for field in items)}
            require(row.keys() == RING_FIELDS and row['n'] == n, 'bad fields or ring order')
            require(
                row['sq'] == row['cq'] == expected and row['cancel'] == row['full'] == 2,
                'bad transfer count',
            )
            require(
                (row['retain'], row['reverse'], row['stream']) == ((5, 2, 4096) if n == 8 else (4, 0, 0)),
                'bad retry or stream count',
            )
            require(1 <= row['wake'] <= 8195 if n == 8 else row['wake'] == 0, 'bad wakeup count')
            require(
                row['start'] == (2**32 - (30 if n == 8 else n) if seeded else 0)
                and row['end'] == row['start'] + expected - int(seeded) * 2**32,
                'bad rollover',
            )
            sq += row['sq']
            cq += row['cq']
            wake += row['wake']
            for name in totals:
                totals[name] += row[name]
        for line, prefix, names in [(group[9], '@aid:objs ', ('rings', 'polls')),
                                    (group[10], '@aid:pools ', ('user_leaked', 'root_used'))]:
            require(line.startswith(prefix), 'out-of-order cleanup')
            for name in names:
                require([w for w in line.split() if w.startswith(name + '=')] == [name + '=0'],
                        f'wrong cleanup: {name}')
        kind = 'ROLLOVER' if seeded else 'LIVE'
        mode = 'SEEDED EL0' if seeded else 'EL0'
        require(group[11] == f'PASS {kind} {boot} {level} {cpus} vCPU: sq={sq} cq={cq} '
                f'wake={wake} rings=0 polls=0 user_leaked=0', 'summary differs from counters')
        checks = expected_checks[i]
        require(group[12] == f'PASS {mode} {boot} {level} {granule} {cpus} vCPU: '
                f'AID Language IPC OK 262144, init passed={checks}, exit=0, done=ok', 'wrong EL0 outcome')
        if text.startswith('# Прогон'):
            require(f'| {boot} | {level} | {cpus} | {sq} | {cq} | {wake} |' in table
                    and f'| {boot} | {level} | {granule} | {cpus} | 262144 | {checks} |' in table,
                    'report table disagrees with log')
        wakes.append(wake)
    if modular:
        calls = sum(probes)
        ready = 3 * len(probes)
        if text.startswith('# Прогон'):
            require(f'выполнено {calls} вызовов `observe_cq`. Готовых ответов — {ready}, '
                    f'исчерпаний четырёх попыток — {calls-ready}.' in summary,
                    'wrong modular summary')
        totals.update(probes=probes, ready=ready, exhausted=calls-ready)
    return dict(seeded=seeded, fixed=fixed, modular=modular, boots=len(wakes), rings=len(wakes)*len(CAPS),
                **totals, wake=wakes)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--revision', choices=PINS, default=REVISION[:7],
                        help='expected local AID Core snapshot, default %(default)s')
    parser.add_argument('log', type=Path, nargs='+')
    args = parser.parse_args()
    for path in args.log:
        try:
            print(path.name, verify(path.read_text(encoding='utf-8'), revision=args.revision))
        except (ValueError, OSError) as exc:
            parser.error(f'{path}: {exc}')
