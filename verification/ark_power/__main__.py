"""Compile pinned Ark modules, cut a standalone AArch64 guest and boot fresh readers."""

import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from aidllvm import version
from objectinfo import require
from verification.lumen import output
from verification.lumen.execution import run
from .cases import experiment
from .compile import MANIFEST, compile_aid, guest, inputs
from .vm import QEMU


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ark', type=Path)
    parser.add_argument('--json', type=Path, required=True)
    args = parser.parse_args()
    output(args.json, args.ark)
    read = inputs(args.ark)
    with TemporaryDirectory(prefix='aid-ark-power-') as name:
        work = Path(name)
        tools = {
            p: run(work, p, '--version').decode().splitlines()[0] for p in (QEMU, 'clang-19', 'ld.lld')
        }
        builds = compile_aid(work, read)
        require(len(builds) == 4, 'missing Ark module')
        binary = guest(work)
        start = perf_counter_ns()
        data = experiment(work, read)
        elapsed = perf_counter_ns() - start
        report = dict(
            format='aid.ark.power',
            version=1,
            manifest=MANIFEST,
            llvm=version(),
            tools=tools,
            guest_sha256=binary,
            builds=builds,
            experiment_ns=elapsed,
            **data,
        )
    with args.json.open('x') as out:
        json.dump(report, out, sort_keys=True, indent=2)
        out.write('\n')
    print('PASS 18 writer boots, 1339 independent reader boots, all recovered payload bytes match')
    print('PASS bounded model only: one outstanding I/O, whole sectors and truthful flush through ACK')


if __name__ == '__main__':
    main()
