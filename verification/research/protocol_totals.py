#!/usr/bin/env python3
"""Verify the stored AID Core 23f58dc matrices and split the race outcomes by launch policy."""

import argparse
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from verification.guest_totals import PROFILE, require, verify_matrix
from verification.research.protocol_abi import REVISION
from verification.research.protocol_guest import CASES, LEGACY_CASES, STAMP

PROBES = {
    'afdf5196cd6aaefdbb1c2b8bdf55cd81b6f639c364c1911c0a795a43e1074b55': 'immediate',
    'ec6f5b7b873e59c692d65c4641cf151e31b18349aab57543ab2e03cb72fe637c': 'mixed',
    '2af27dca19ca5900eb7b0254c8d0fa7f941b27584985dfa08f1db6cc96ed60ff': 'one-shot',
}
ADAPTER = '4f1d51c7a61681068183d438f3fa0bfc8545ca355b6c1ab4bb738976bcae2b25'
EL0_TESTS = (619, 632, 637, 637, 637, 610)


def verify(text):
    lines = text.splitlines()
    require(lines.count(f'aid-core {REVISION} (Git archive)') == 1, 'missing pinned source')
    require(lines[-1].endswith(', exit 0') and ', clean local clone' in lines[1], 'incomplete run')
    digests = [s.split()[-1] for s in lines if s.startswith('EL0 probe SHA-256 ')]
    require(len(digests) == 1 and digests[0] in PROBES, 'wrong probe revision')
    policy = PROBES[digests[0]]
    protected = policy == 'one-shot'
    adapters = [s for s in lines if s.startswith('One-shot adapter SHA-256')]
    require(
        adapters == ([f'One-shot adapter SHA-256 {ADAPTER}'] if protected else []), 'wrong one-shot adapter'
    )
    cases = CASES if protected else LEGACY_CASES
    schedules = [f'@aid:user name=init text="AID P3 {item} sq=3 cq=3 overflow=0"' for item in cases]
    tests = tuple(n + len(cases) - len(LEGACY_CASES) for n in EL0_TESTS)
    base = verify_matrix(text, REVISION, STAMP, tests)
    require(not base['seeded'] and base['modular'] and base['fixed'], 'wrong client profile')
    expected_prefix = 'announced=31 ' if policy != 'immediate' else ''
    if protected:
        expected_prefix += 'late_pending=0 '
    race_pattern = re.compile(
        r'@aid:user name=init text="AID race threads=2 peer_cpu=(\d+) trials=64 controls=2 '
        + expected_prefix
        + r'cancelled=(\d+) mask=(\d+) sq=64 cq=64 overflow=0"'
    )
    events = [
        s
        for s in lines
        if s.startswith(('PASS LIVE ', 'PASS P3 ', 'PASS EL0 '))
        or (s.startswith('@aid:user ') and (' text="AID P3' in s or ' text="AID race' in s))
    ]
    width = len(cases) + 4
    transfers = len(cases) * 3 + 64
    require(len(events) == width * len(PROFILE), 'wrong number of schedule events')
    init_hashes = set()
    counts = {mode: {'cancel': 0, 'signal': 0} for mode in ('controls', 'immediate', 'announced')}
    per_boot = []
    for i, (_, level, _, cpus) in enumerate(PROFILE):
        group = events[i * width : (i + 1) * width]
        require(
            group[0].startswith('PASS LIVE ') and group[-1].startswith('PASS EL0 '),
            'wrong schedule position',
        )
        require(group[1:-3] == schedules, 'wrong schedule, tag, status or order')
        hit = race_pattern.fullmatch(group[-3])
        require(hit is not None, 'incomplete race')
        cpu, number, mask = map(int, hit.groups())
        require(
            0 <= cpu < cpus and 0 <= mask < 2**64 and mask & 3 == 2 and number == mask.bit_count(),
            'invalid race counters',
        )
        for index in range(64):
            mode = (
                'controls'
                if index < 2
                else 'announced'
                if policy != 'immediate' and index % 2
                else 'immediate'
            )
            counts[mode]['cancel' if mask & (1 << index) else 'signal'] += 1
        check = re.fullmatch(
            f'PASS P3 {level} {cpus} vCPU: {len(cases)} isolated schedules and 64 two-thread trials, '
            f'SQ={transfers} CQ={transfers}, ' + r'init SHA-256 ([0-9a-f]{64})',
            group[-2],
        )
        require(check is not None, 'wrong schedule summary')
        init_hashes.add(check[1])
        per_boot.append({'level': level, 'cpus': cpus, 'cancel': number, 'signal': 64 - number})
    require(len(init_hashes) == 1, 'init changed across boots')
    extra = len(PROFILE) * transfers
    return dict(
        policy=policy,
        live=base,
        protocol_rings=(len(cases) + 1) * len(PROFILE),
        protocol_sq=extra,
        protocol_cq=extra,
        sq=base['sq'] + extra,
        cq=base['cq'] + extra,
        race=counts,
        boots=per_boot,
    )


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('log', type=Path, nargs='+')
    for path in parser.parse_args().log:
        print(path.name, json.dumps(verify(path.read_text(encoding='utf-8')), sort_keys=True))
