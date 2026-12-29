"""Rebuild all seven Lumen profiles and test the original consumer and privacy controls."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from aidllvm import version
from loopir import POLICIES
from verification.lumen import case, output, report
from verification.lumen.builds import matrix
from verification.lumen.display import compose
from verification.lumen.execution import CROSS, native, qemu, web
from verification.native import native_target
from objectinfo import require


def execute(args, read, folder, builds):
    expected = compose(read)
    host = native_target()
    results = {}
    for mode in POLICIES:
        work = folder / mode
        checksum = native(read, work)
        row = dict(host=host, native=checksum)
        if args.ubsan:
            require(native(read, work, ubsan=True) == checksum, 'UBSan output changed')
            row['ubsan'] = True
        if args.asan_cc:
            require(native(read, work, asan_cc=args.asan_cc) == checksum, 'ASan output changed')
            row['asan'] = True
        row['wasm'] = web(read, work, expected)
        results[mode] = row
        print(
            f'PASS {mode}: {host}, Node, 320 pairs, 512 changes, 54-tile control, DOM, recovery, CLI',
            flush=True,
        )
    total = 0
    if args.cross:
        for label in CROSS:
            for mode in POLICIES:
                cpus = qemu(read, folder / mode, label)
                results[mode].setdefault('user_mode', {})[label] = cpus
                total += len(cpus)
            print(
                f'PASS QEMU user-mode {label}: {len(POLICIES)} policies, {len(cpus)} CPU profiles',
                flush=True,
            )
        require(total == 49, 'missing guest execution')
    print(
        f'PASS 7 native and 7 Web runs, UBSan={args.ubsan}, ASan+UBSan={bool(args.asan_cc)}, QEMU={total}'
    )
    report(args.json, llvm=version(), builds=builds, executions=results)
    print('exit 0')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lumen', type=Path)
    parser.add_argument('--json', type=Path)
    parser.add_argument('--cross', action='store_true')
    parser.add_argument('--ubsan', action='store_true')
    parser.add_argument('--asan-cc', type=Path, help='host C compiler with working ASan and UBSan runtimes')
    args = parser.parse_args()
    output(args.json, args.lumen)
    if args.asan_cc:
        args.asan_cc = args.asan_cc.absolute()
    read = case(args.lumen)
    with TemporaryDirectory(prefix='aid-lumen-') as tmp:
        folder = Path(tmp)
        builds = matrix(read, folder)
        execute(args, read, folder, builds)


if __name__ == '__main__':
    main()
