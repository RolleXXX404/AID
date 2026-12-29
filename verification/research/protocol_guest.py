#!/usr/bin/env python3
"""Replay selected schedules at EL0 on local AID Core in a disposable archive."""

import argparse
from hashlib import sha256
from pathlib import Path
import re
import shutil
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from objectinfo import require
from verification.aid_core import build_object, cargo_env, example_module, snapshot
from verification.el0 import DIRECT, UEFI, boot_installed, install_probe, source_stamp
from verification.ipc_elf import extract_init
from verification.live import prepare
from verification.research.protocol_abi import DIGESTS, REVISION, Client, core_manifest

PROBE = Path(__file__).with_name('notification_probe.rs')
STAMP = 'de20cee4f379c35ffa2963a22aa9ae58bc5b94ab01545874a3288cbf2335218c'
LEGACY_CASES = (
    'slot-tag old=0 next=0 probe=0 third_taken=0',
    'unique-tag old=4294967296 next=8589934592 probe=1 third_taken=0',
    'shared-notify tag=8589934592 old_signal=1 new_signal=0 accepted=1',
    'fresh-notify old_signal=1 pending=0 new_signal=1 accepted=1',
    'drained old_signal=1 drained=1 pending=0 new_signal=1 accepted=1',
    'cancel-all matches=2 repeat=0 cancelled=2',
)
CASES = (
    *LEGACY_CASES[:2],
    'unsafe-shared old_signal=1 new_signal=0 accepted=1',
    *LEGACY_CASES[3:],
    'late-before old_signal=1 pending=0 new_signal=1 accepted_new=1',
    'shared-notify old_signal=1 pending=0 new_signal=1 accepted_new=1',
    'burst old_signal=3 pending=0 new_signal=1 accepted_new=1',
    'silent old_signal=0 pending=0 new_signal=1 accepted_new=1',
    'early-cancel early=0 cancel=1 old_signal=1 pending=0 new_signal=1 accepted_new=1',
)


def attach(core):
    init = core / 'user/init/src'
    require(
        not (core / '.git').exists() and init.resolve() == core.resolve() / 'user/init/src',
        'expected a disposable archive',
    )
    main = init / 'main.rs'
    code = main.read_text(encoding='utf-8')
    point = '    aid_live::test(&mut t, log, clock, proc_h, ctl_h, online);'
    require(code.count(point) == 1 and not (init / PROBE.name).exists(), 'unexpected EL0 layout')
    main.write_text(
        code.replace(
            point,
            point + '\n    aid_live::notification_probe(&mut t, log, proc_h, ctl_h);'
            '\n    aid_live::notification_race(&mut t, log, proc_h, ctl_h, clock, (main_core + 1) % online);',
        ),
        encoding='utf-8',
    )
    shutil.copyfile(PROBE, init / PROBE.name)
    with (init / 'aid_live.rs').open('a', encoding='utf-8') as out:
        out.write('\ninclude!("notification_probe.rs");\n')


def check_cases(log):
    expected = [f'@aid:user name=init text="AID P3 {message} sq=3 cq=3 overflow=0"' for message in CASES]
    events = [line for line in log if line.startswith('@aid:user ') and ' text="AID P3' in line]
    require(events == expected, 'wrong schedule, tag or CQ result')
    last = [line for line in log if line.startswith('@aid:user name=init text="AID live SQ/CQ n=256 ')]
    require(
        len(last) == 1
        and log.index(last[0]) < log.index(events[0])
        and log.index(events[-1]) < log.index('@aid:init exit=0'),
        'misplaced P3 events',
    )
    return events


def check_race(log, smp):
    races = [s for s in log if s.startswith('@aid:user ') and ' text="AID race' in s]
    require(len(races) == 1, 'missing or duplicate race')
    match = re.fullmatch(
        r'@aid:user name=init text="AID race threads=2 peer_cpu=([0-9]+) trials=64 controls=2 '
        r'announced=31 late_pending=0 cancelled=([0-9]+) mask=([0-9]+) sq=64 cq=64 overflow=0"',
        races[0],
    )
    require(match is not None, 'incomplete race')
    cpu, count, mask = map(int, match.groups())
    require(
        cpu < smp and mask < 1 << 64 and mask & 3 == 2 and count == mask.bit_count(), 'wrong race counters'
    )
    require(
        log.index(check_cases(log)[-1]) < log.index(races[0]) < log.index('@aid:init exit=0'),
        'misplaced race',
    )
    return races[0]


def boot(core, work, rust, runs):
    for filename, digest in DIGESTS.items():
        require(sha256((core / filename).read_bytes()).hexdigest() == digest, 'unexpected core archive')
    require(source_stamp(core) == STAMP, 'unexpected kernel or ABI before experiment')
    obj = build_object(work, 'ipc', 'aarch64', 2, rust=rust)
    live = prepare(example_module, rust=rust, modular=True, specialized=True)
    compiled = Client(rust)
    for name, binding in [('post_notify', 'notify'), ('accept_cqe', 'completion')]:
        digest = sha256(live.objects[binding]).hexdigest()
        require(
            digest == compiled.artifacts[name]['aarch64_o2_elf_sha256'], f'{name} differs from model ELF'
        )
        print(f'{name} AArch64 O2 ELF SHA-256 {digest}', flush=True)
    install_probe(core, obj, live)
    attach(core)
    print(f'EL0 probe SHA-256 {sha256(PROBE.read_bytes()).hexdigest()}', flush=True)
    adapter = core / 'user/init/src/one_shot.rs'
    print(f'One-shot adapter SHA-256 {sha256(adapter.read_bytes()).hexdigest()}', flush=True)

    def verify(report, profile, smp):
        for line in check_cases(report['data']['log']):
            print(line, flush=True)
        print(check_race(report['data']['log'], smp), flush=True)
        package = (core / 'target/aid/boot-release.pkg').read_bytes()
        count = 3 * len(CASES) + 64
        print(
            f'PASS P3 {profile.level} {smp} vCPU: {len(CASES)} isolated schedules and 64 two-thread trials, SQ={count} CQ={count}, '
            f'init SHA-256 {sha256(extract_init(package)).hexdigest()}',
            flush=True,
        )

    boot_installed(core, obj, cargo_env(), runs, live, extra_check=verify)
    require(source_stamp(core) == STAMP, 'changed kernel or ABI after experiment')
    print(f'PASS unchanged abi, boot, kernel, tools/aidctl and user/sys: {STAMP}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repository', type=Path)
    parser.add_argument('--rust', action='store_true')
    parser.add_argument('--smp', nargs='+', type=int, choices=(1, 2, 4, 8, 12), default=[1])
    parser.add_argument('--uefi', action='store_true', help='also run A2 with ACPI and 12 vCPUs')
    args = parser.parse_args()
    runs = [(DIRECT, n) for n in args.smp] + ([(UEFI, 12)] if args.uefi else [])
    core_manifest(args.repository)
    with tempfile.TemporaryDirectory(prefix='aid-notifications-') as tmp:
        work = Path(tmp)
        core = snapshot(args.repository, work, revision=REVISION)
        boot(core, work, args.rust, runs)


if __name__ == '__main__':
    main()
