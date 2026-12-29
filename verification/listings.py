#!/usr/bin/env python3
"""Compare reviewed symbol bytes with separately assembled listings and fresh objects."""
from pathlib import Path
import json
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from aidllvm import emit
from bundle import listing_path
from check import compile_source
from objectinfo import inspect_elf, MACHINES
from specialize import specialize
from verification.access import ACCESS


def sources():
    for stem in ('ipc', 'memory', 'ring', 'queue', 'notify', 'completion'):
        yield stem, (ROOT / 'examples' / f'{stem}.aid').read_text(encoding='utf-8')
    source = ACCESS.read_text(encoding='utf-8')
    yield 'access', source
    yield 'access8', specialize(source, 'n', 8)
    for group, stems in [('protocol', ('dispatch', 'forward')),
                         ('systems', ('submission', 'ack', 'observe')),
                         ('contracts', ('bounds', 'relay', 'fanout', 'sq', 'cq'))]:
        for stem in stems:
            yield stem, (ROOT / 'examples' / group / f'{stem}.aid').read_text(encoding='ascii')
    # Keep the original approval bound to the exact enumerated source.
    yield 'retry', (ROOT / 'verification/lab/RetryEnumerated.aid').read_text(encoding='ascii')
    yield 'retry_all', (ROOT / 'examples/systems/retry.aid').read_text(encoding='ascii')


def main():
    cc = shutil.which('clang-19') or shutil.which('clang')
    if not cc:
        raise SystemExit('Clang with native AArch64, RISC-V and x86 targets required')
    refs = json.loads((ROOT / 'reviewed.json').read_text(encoding='utf-8'))
    if set(refs) != set(MACHINES):
        raise ValueError('incomplete target coverage')
    with tempfile.TemporaryDirectory(prefix='aid-listings-') as tmp:
        obj = Path(tmp) / 'listing.o'
        for target in MACHINES:
            flags = ['-march=rv64ima', '-mabi=lp64', '-mno-relax'] if target == 'riscv64' else []
            seen = set()
            for stem, source in sources():
                path = listing_path(stem, target)
                subprocess.run([cc, '-target', f'{target}-unknown-elf', *flags, '-c',
                                ROOT / path, '-o', obj], check=True, timeout=30)
                module = compile_source(source, target)
                for data in (obj.read_bytes(), emit(module.ir, target, 'obj', 2)):
                    meta, _ = inspect_elf(data, target, refs)
                    if {s['name'] for s in meta['functions']} != set(module.exports):
                        raise ValueError(f'{path}: wrong function set')
                    for symbol in meta['functions']:
                        if symbol['reference'] != path:
                            raise ValueError(f"{path}: review required for {symbol['name']}")
                        seen.add(symbol['name'])
            if seen != set(refs[target]):
                raise ValueError(f'{target}: untested reference')
            print(f'PASS {target}: {len(seen)} reviewed functions, listings == fresh O2')


if __name__ == '__main__':
    main()
