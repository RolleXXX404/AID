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
from verification.research.protocol_guest import CASES, STAMP

PROBES = {
    'afdf5196cd6aaefdbb1c2b8bdf55cd81b6f639c364c1911c0a795a43e1074b55': 'immediate',
    'ec6f5b7b873e59c692d65c4641cf151e31b18349aab57543ab2e03cb72fe637c': 'mixed',
}
EL0_TESTS = (619, 632, 637, 637, 637, 610)
SCHEDULES = [f'@aid:user name=init text="AID P3 {item} sq=3 cq=3 overflow=0"' for item in CASES]


def verify(text):
    base = verify_matrix(text, REVISION, STAMP, EL0_TESTS)
    require(not base['seeded'] and base['modular'] and base['fixed'], 'wrong client profile')
    lines = text.splitlines()
    require(lines.count(f'aid-core {REVISION} (Git archive)') == 1, 'missing pinned source')
    require(lines[-1].endswith(', exit 0') and ', clean local clone' in lines[1], 'incomplete run')
    digests = [s.split()[-1] for s in lines if s.startswith('EL0 probe SHA-256 ')]
    require(len(digests) == 1 and digests[0] in PROBES, 'wrong probe revision')
    policy = PROBES[digests[0]]
    expected_prefix = 'announced=31 ' if policy == 'mixed' else ''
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
    require(len(events) == 10 * len(PROFILE), 'wrong number of schedule events')
    init_hashes = set()
    counts = {mode: {'cancel': 0, 'signal': 0} for mode in ('controls', 'immediate', 'announced')}
    per_boot = []
    for i, (_, level, _, cpus) in enumerate(PROFILE):
        group = events[i * 10 : (i + 1) * 10]
        require(
            group[0].startswith('PASS LIVE ') and group[-1].startswith('PASS EL0 '),
            'wrong schedule position',
        )
        require(group[1:7] == SCHEDULES, 'wrong schedule, tag, status or order')
        hit = race_pattern.fullmatch(group[7])
        require(hit is not None, 'incomplete race')
        cpu, number, mask = map(int, hit.groups())
        require(
            0 <= cpu < cpus and 0 <= mask < 2**64 and mask & 3 == 2 and number == mask.bit_count(),
            'invalid race counters',
        )
        for index in range(64):
            mode = (
                'controls' if index < 2 else 'announced' if policy == 'mixed' and index % 2 else 'immediate'
            )
            counts[mode]['cancel' if mask & (1 << index) else 'signal'] += 1
        check = re.fullmatch(
            f'PASS P3 {level} {cpus} vCPU: 6 isolated schedules and 64 two-thread trials, SQ=82 CQ=82, '
            + r'init SHA-256 ([0-9a-f]{64})',
            group[8],
        )
        require(check is not None, 'wrong schedule summary')
        init_hashes.add(check[1])
        per_boot.append({'level': level, 'cpus': cpus, 'cancel': number, 'signal': 64 - number})
    require(len(init_hashes) == 1, 'init changed across boots')
    extra = len(PROFILE) * (3 * len(CASES) + 64)
    return dict(
        policy=policy,
        live=base,
        protocol_rings=7 * len(PROFILE),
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
