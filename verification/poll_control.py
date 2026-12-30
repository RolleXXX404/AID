"""Alternate unmodified and live EL0 boots in two independent local archives."""

import argparse
from hashlib import sha256
from pathlib import Path
import tempfile

from verification.aid_core import (
    NOTIFICATION_REVISION,
    REVISION,
    build_object,
    cargo_env,
    example_module,
    snapshot,
)
from verification.el0 import DIRECT, MARKER, aidctl, check_report, check_stock, install_probe, source_stamp
from verification.ipc_elf import check_elf, extract_init
from verification.live import check_log, prepare


def compare(repository: Path, folder: Path, pairs: int, *, stock_only=False, revision=REVISION):
    env = cargo_env()
    guests = {}
    stamp = None
    order = ('stock',) if stock_only else ('stock', 'live')
    for name in order:
        root = folder / name
        root.mkdir()
        core = snapshot(repository, root, revision=revision)
        if stamp is None:
            stamp = source_stamp(core)
        if name == 'live':
            client = prepare(example_module, rust=True, specialized=True, modular=True)
            obj = build_object(folder, 'ipc', 'aarch64', 2, rust=True)
            install_probe(core, obj, client)
        aidctl(core, env, 'build', '--release', '--level', 'a0')
        init = extract_init((core / 'target/aid/boot-release.pkg').read_bytes())
        if stamp != source_stamp(core):
            raise ValueError('common core sources differ')
        if name == 'live':
            linked = check_elf(init, linked=True, client=client.code)
            if linked != check_elf(obj.read_bytes(), linked=False):
                raise ValueError('linked client changed')
        print(name, 'init', sha256(init).hexdigest(), 'core', stamp, flush=True)
        guests[name] = core, init

    # No retries. A failure stops this experiment and remains a failure.
    for i in range(pairs):
        for name in reversed(order) if i % 2 else order:
            core, init = guests[name]
            label = 'run' if stock_only else 'pair'
            print(f'{label} {i + 1} {name}', flush=True)
            report = aidctl(
                core,
                env,
                'run',
                '--release',
                '--cpu',
                DIRECT.cpu,
                '--level',
                'a0',
                '--smp',
                '4',
                '--timeout',
                '300',
            )
            if (
                stamp != source_stamp(core)
                or extract_init((core / 'target/aid/boot-release.pkg').read_bytes()) != init
            ):
                raise ValueError('guest changed across boots')
            if name == 'stock':
                checks = check_stock(report, 4)
                print(f'PASS stock init={checks}', flush=True)
            else:
                checks = check_report(report, 4)
                count, wakes, _ = check_log(
                    report['data']['log'], MARKER, rollover=False, specialized=True, modular=True
                )
                print(f'PASS live init={checks} sq={count} cq={count} wake={wakes}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repository', type=Path)
    revisions = {rev[:7]: rev for rev in (REVISION, NOTIFICATION_REVISION)}
    parser.add_argument('--revision', choices=revisions, default=REVISION[:7])
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--pairs', type=int, default=3)
    modes.add_argument('--stock-only', type=int, metavar='BOOTS', help='run the original init in isolation')
    args = parser.parse_args()
    stock = args.stock_only is not None
    count = args.stock_only if stock else args.pairs
    if count < 1:
        parser.error('expected at least one boot per image')
    with tempfile.TemporaryDirectory(prefix='aid-poll-') as folder:
        compare(args.repository, Path(folder), count, stock_only=stock, revision=revisions[args.revision])


if __name__ == '__main__':
    main()
