#!/usr/bin/env python3
"""Compare AID guard fusion with both Rust algorithms on the local AArch64 CPU."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from aidllvm import version
from objectinfo import ELF_HEADER, SEGMENT, require
from verification.aid_core import HERE, snapshot
from verification.size import compare_variants, variants

TESTS = ('bytes_valid', 'bytes_mixed', 'queue_8', 'queue_valid', 'queue_mixed', 'client_local')
ORDER = ('unfused', 'aid', 'rust', 'matched')
ACCESS_TESTS = ('ready', 'edges', 'client_8')
ACCESS_ORDER = ('split', 'combined', 'fixed', 'rust_split', 'rust_pair', 'rust_fixed')


def output(*args):
    return subprocess.check_output(args, text=True, timeout=30, cwd=ROOT).strip()


def link(work, versions, records, reverse, *, driver='bench_native.c'):
    objects = []
    labels = tuple(versions)
    for label in (labels[::-1] if reverse else labels):
        mapping = work / f'{label}.names'
        mapping.write_text(''.join(f'{name} {label}_{name}\n' for name in records[label]))
        for i, obj in enumerate(versions[label]):
            dest = work / f'{label}_{i}.o'
            subprocess.run(['objcopy', '--redefine-syms', mapping, obj, dest],
                           check=True, timeout=30)
            objects.append(dest)
    binary = work / ('reverse' if reverse else 'forward')
    subprocess.run(['cc', '-O2', '-std=c11', '-Wall', '-Wextra', '-Werror', '-fno-lto',
                    '-no-pie', '-Wl,-z,noexecstack', HERE / driver,
                    *objects, '-o', binary], check=True, timeout=45)
    # Check every function in the actual timed binary after relabeling and linking.
    image = binary.read_bytes()
    ident, kind, arch, _, _, ph, _, _, _, step, count, *_ = ELF_HEADER.unpack_from(image)
    require(ident[:6] == b'\x7fELF\x02\x01' and kind == 2 and arch == 183
            and step == SEGMENT.size, 'unexpected benchmark ELF header')
    segments = [SEGMENT.unpack_from(image, ph + step*i) for i in range(count)]
    table = [line.split() for line in output('nm', '-gS', '--defined-only', binary).splitlines()]
    addresses = {}
    for label in labels:
        for name, info in records[label].items():
            symbol = f'{label}_{name}'
            matches = [s for s in table if len(s) == 4 and s[2:] == ['T', symbol]]
            require(len(matches) == 1, f'missing or duplicate {symbol}')
            addr, size = (int(value, 16) for value in matches[0][:2])
            offsets = [pos + addr - start for typ, flags, pos, start, _, limit, _, _ in segments
                       if typ == 1 and flags == 5 and start <= addr and addr + size <= start + limit]
            require(len(offsets) == 1 and size == info['bytes'], f'wrong size or segment: {symbol}')
            code = image[offsets[0]:offsets[0] + size]
            require(sha256(code).hexdigest() == info['sha256'], f'linked code changed: {symbol}')
            if label == 'aid' and name in ('sq_space', 'sq_offset', 'cq_space', 'cq_offset',
                                           'sq_write_offset', 'cq_read_offset'):
                require(addr % 16 == 0, f'linked function lost its required alignment: {symbol}')
            addresses[symbol] = addr
    return binary, addresses


def access_versions(core, work):
    from aidllvm import emit
    from check import compile_source
    from verification.access import ACCESS, NAMES as access_names
    from verification.native import compile_examples
    from verification.size import NAMES, measure, rust_baseline
    from specialize import specialize
    inputs = compile_examples(work, 'aarch64', 2)
    src = ACCESS.read_text(encoding='utf-8')
    for tag, text in [('access', src), ('fixed', specialize(src, 'n', 8))]:
        path = work / f'{tag}.o'
        path.write_bytes(emit(compile_source(text).ir, 'aarch64', 'obj', 2))
        inputs.append(path)
    all_names = NAMES + access_names + tuple(n + '__n_8' for n in access_names)
    versions = {'aid': inputs, 'rust': [rust_baseline(core, work, access=True)]}
    return versions, {label: measure(objects, all_names) for label, objects in versions.items()}


def summary(rows, count, pairs):
    scales = [median(column) / count for column in zip(*rows, strict=True)]
    ratios = [median(row[i]/row[j] for row in rows) for i, j in pairs]
    wins = [sum(row[i] > row[j] for row in rows) for i, j in pairs]
    return dict(blocks_ns=rows, median_ns_per_iteration=scales, median_ratios=ratios, wins=wins)


def run(binary, rounds, count, tests, order, pairs):
    proc = subprocess.run([binary, str(rounds), str(count)], capture_output=True, check=True,
                          text=True, timeout=900)
    data = {t: [] for t in tests}
    checksums = {}
    for line in proc.stdout.splitlines():
        task, block, checksum, *times = map(int, line.split())
        require(0 <= task < len(tests), 'unknown workload')
        name = tests[task]
        require(checksums.setdefault(name, checksum) == checksum, 'checksum changed')
        require(block == len(data[name]) and len(times) == len(order) and min(times) > 0, 'bad sample')
        data[name].append(times)
    require(all(len(samples) == rounds for samples in data.values()), 'missing samples')
    results = {}
    print('workload      ' + ''.join(f'{label:>11}' for label in order) + '   ratios and wins')
    for test, rows in data.items():
        rec = summary(rows, count, pairs)
        rec['checksum'] = checksums[test]
        results[test] = rec
        values = ''.join(f'{val:11.3f}' for val in rec['median_ns_per_iteration'])
        ratios = ''.join(f'{val:9.3f}' for val in rec['median_ratios'])
        print(f'{test:14}{values}{ratios}   {rec["wins"]}', flush=True)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repository', type=Path)
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--blocks', type=int)
    parser.add_argument('--access', action='store_true', help='six-way access path comparison at N=8')
    parser.add_argument('--iterations', default=524288, type=int)
    parser.add_argument('--output', type=Path, help='save samples to a new JSON file')
    args = parser.parse_args()
    if platform.machine() != 'aarch64' or sys.platform != 'linux':
        parser.error('requires native AArch64 Linux, no emulation')
    tests, order = (ACCESS_TESTS, ACCESS_ORDER) if args.access else (TESTS, ORDER)
    pairs = ((0, 1), (0, 2), (1, 2), (3, 0), (4, 1), (5, 2)) if args.access else ((0, 1), (2, 1), (3, 1))
    if args.blocks is None:
        args.blocks = 36 if args.access else 32
    if not 2 * len(order) <= args.blocks <= 512 or args.blocks % len(order):
        parser.error(f'use a multiple of {len(order)} from {2 * len(order)} to 512')
    if not 2048 <= args.iterations <= 2**28 or args.iterations % 2048:
        parser.error('iterations must be a multiple of 2048 up to 2^28')
    if args.output and args.output.exists():
        parser.error('output already exists')
    info = dict(utc=datetime.now(timezone.utc).isoformat(), revision=output('git', 'rev-parse', 'HEAD'),
                dirty=bool(output('git', 'status', '--porcelain')), host=platform.machine(),
                rustc=output('rustc', '-vV'), cc=output('cc', '--version').splitlines()[0],
                llvm=version(), target='aarch64', opt=2, blocks=args.blocks, warmup=len(order),
                iterations=args.iterations, order=order,
                ratios=[f'{order[i]}/{order[j]}' for i, j in pairs])
    print('Ratios:', ', '.join(info['ratios']), flush=True)
    results = {}
    with tempfile.TemporaryDirectory(prefix='aid-measure-') as tmp:
        work = Path(tmp)
        core = snapshot(args.repository, work)
        if args.access:
            versions, records = access_versions(core, work)
        else:
            versions = variants(core, work)
            records = compare_variants(versions)
        info['functions'] = {k: {n: v['sha256'] for n, v in rec.items()} for k, rec in records.items()}
        driver = 'bench_access.c' if args.access else 'bench_native.c'
        binaries = [link(work, versions, records, reverse, driver=driver) for reverse in (False, True)]
        if args.cpu is not None:
            os.sched_setaffinity(0, {args.cpu})
        info['affinity'] = sorted(os.sched_getaffinity(0))
        for binary, addresses in binaries:
            name = binary.name
            print(f'{name}, {len(addresses)} linked functions checked, {args.blocks} blocks', flush=True)
            data = run(binary, args.blocks, args.iterations, tests, order, pairs)
            info[name] = dict(addresses=addresses, measurements=data)
            results[name] = data
    for test in tests:
        left, right = (layout[test] for layout in results.values())
        require(left['checksum'] == right['checksum'], f'{test}: layouts disagree')
        gains = [all(item['median_ratios'][i] >= 1.05 and
                     item['wins'][i] * 4 >= 3 * args.blocks for item in (left, right))
                 for i in range(len(pairs))]
        print(f'{test} stable gains in ratio order: {gains}')
    if args.output:
        with args.output.open('x', encoding='utf-8') as file:
            json.dump(info, file, indent=2)
            file.write('\n')


if __name__ == '__main__':
    main()
