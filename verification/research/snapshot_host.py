#!/usr/bin/env python3
"""Call the unchanged AArch64 AID snapshot symbols in a two-thread Linux harness."""

import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from abi import interface
from aidllvm import emit, version
from check import compile_source
from objectinfo import elf_sections, functions, require
from verification.frontend import checked_ir
from verification.publication import instructions
from verification.research.litmus_native import invoke

DRIVER = Path(__file__).with_suffix('.c')
SOURCES = ('Snapshot', 'OrderBA')


def linked_symbol(binary, symbol):
    result = invoke('objdump', '--disassemble=' + symbol, binary)
    require(result.count(f'<{symbol}>:') == 1, f'missing or duplicate {symbol}')
    rows = re.findall(r'(?m)^\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+(.+)$', result)
    require(
        rows and all(int(addr, 16) == int(rows[0][0], 16) + 4 * i for i, (addr, _, _) in enumerate(rows)),
        'noncontiguous linked instructions',
    )
    return b''.join(int(raw, 16).to_bytes(4, 'little') for _, raw, _ in rows), [
        op.partition('//')[0].strip() for _, _, op in rows
    ]


def build(work, stem, rust):
    path = ROOT / f'verification/lab/{stem}.aid'
    source = path.read_text(encoding='ascii')
    mod = compile_source(source, 'aarch64')
    obj = emit(checked_ir(source, mod, rust), 'aarch64', 'obj', 2)
    (code,) = (
        data for name, _, _, _, data in functions(obj, elf_sections(obj, 'aarch64')) if name == 'snapshot'
    )
    order = [op for op in instructions(obj, 'snapshot') if op.startswith('ldar ')]
    expected = (
        ['ldar w8, [x0]', 'ldar w9, [x1]'] if stem == 'Snapshot' else ['ldar w8, [x1]', 'ldar w9, [x0]']
    )
    require(order == expected and len(code) == 20, 'wrong AID reader')
    (work / 'snapshot.h').write_text(interface(mod, 'c'), encoding='ascii')
    (work / 'snapshot.o').write_bytes(obj)
    exe = work / stem
    invoke(
        'gcc',
        '-O2',
        '-fno-lto',
        '-std=c11',
        '-Wall',
        '-Wextra',
        '-Werror',
        '-pthread',
        '-I',
        work,
        DRIVER,
        work / 'snapshot.o',
        '-Wl,-z,noexecstack',
        '-o',
        exe,
    )
    linked, asm = linked_symbol(exe, 'snapshot')
    require(linked == code, 'AID bytes changed at link time')
    _, writer = linked_symbol(exe, 'writer')
    stores = [op.split()[0] for op in writer if re.match(r'st\w*\s+w\d+,', op)]
    require(stores == ['str', 'stlr', 'stlr'], 'unrecognised writer stores')
    return exe, {
        'file': path.relative_to(ROOT).as_posix(),
        'source_sha256': sha256(path.read_bytes()).hexdigest(),
        'elf_sha256': sha256(obj).hexdigest(),
        'exe_sha256': sha256(exe.read_bytes()).hexdigest(),
        'symbol': 'snapshot',
        'symbol_sha256': sha256(code).hexdigest(),
        'bytes': code.hex(),
        'reader': asm,
        'writer': writer,
        'samples': [],
    }


def parse(raw, count):
    rows = [list(map(int, line.split())) for line in raw.splitlines()]
    require(
        len(rows) == 64
        and all(
            len(r) == 4 and r[0] == i and min(r) >= 0 and sum(r[1:]) == (count + 63 - i) // 64
            for i, r in enumerate(rows)
        ),
        'invalid sample distribution',
    )
    return {
        'early': sum(r[1] for r in rows),
        'stale': sum(r[2] for r in rows),
        'fresh': sum(r[3] for r in rows),
        'delay_early_stale_fresh': rows,
    }


def run(args):
    require(
        platform.machine() == 'aarch64' and platform.system() == 'Linux', 'expected an AArch64 Linux host'
    )
    require(1 <= args.rounds <= 20 and 64 <= args.iterations <= 10_000_000, 'invalid run size')
    a, b = args.cpus if args.cpus else sorted(os.sched_getaffinity(0))[:2]
    require(a != b and {a, b} <= os.sched_getaffinity(0), 'select two distinct available CPUs')
    info = {
        'format': 'aid.snapshot.host',
        'version': 1,
        'utc': datetime.now(timezone.utc).isoformat(),
        'machine': platform.machine(),
        'os': platform.system(),
        'gcc': invoke('gcc', '-dumpfullversion'),
        'llvm': version(),
        'driver_sha256': sha256(DRIVER.read_bytes()).hexdigest(),
        'frontends': ['python', 'rust'] if args.rust else ['python'],
        'initial': {'epoch': 0, 'payload': 7},
        'delay_nops_per_step': 8,
        'final': {'epoch': 1, 'payload': 42},
        'iterations': args.iterations,
        'rounds': args.rounds,
        'binaries': {},
    }
    with tempfile.TemporaryDirectory(prefix='aid-snapshot-') as name:
        work = Path(name)
        binaries = {}
        for stem in SOURCES:
            binaries[stem], info['binaries'][stem] = build(work, stem, args.rust)
        for i in range(args.rounds):
            reader, writer = (a, b) if i % 2 == 0 else (b, a)
            for stem in SOURCES[:: 1 if i % 4 in (0, 3) else -1]:
                sample = parse(
                    invoke(binaries[stem], str(args.iterations), str(reader), str(writer)), args.iterations
                )
                info['binaries'][stem]['samples'].append(dict(reader=reader, writer=writer, **sample))
                print(
                    f'{stem} reader={reader} writer={writer} early={sample["early"]} '
                    f'stale={sample["stale"]} fresh={sample["fresh"]}',
                    flush=True,
                )
    return info


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    parser.add_argument('--rounds', type=int, default=4)
    parser.add_argument('--iterations', type=int, default=1_000_000)
    parser.add_argument('--cpus', type=int, nargs=2)
    parser.add_argument('-o', '--output', type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists() or args.output.is_symlink():
        parser.error('choose a new output file')
    report = run(args)
    with args.output.open('x', encoding='utf-8') as file:
        json.dump(report, file, indent=2)
        file.write('\n')
    if any(v['stale'] for v in report['binaries']['Snapshot']['samples']):
        raise SystemExit('unexpected old payload after epoch in the ordered reader')
