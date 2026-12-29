#!/usr/bin/env python3
"""Run the small publication tests on the current AArch64 Linux host. Optional."""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from objectinfo import require
from verification.research.memory_model import CASES, FILES, observation, run, study


def invoke(*cmd, cwd=None, timeout=300):
    p = subprocess.run(cmd, cwd=cwd, timeout=timeout, text=True, capture_output=True)
    require(
        p.returncode == 0 and not p.stderr.strip(),
        f'{cmd[0]} returned {p.returncode} or generated warnings: {p.stderr[:500]}',
    )
    return p.stdout.strip()


def native_input(case, text):
    # litmus7 types a virtual register uniformly across its input and result.
    # X0 starts as a pointer. Name the final W0 result W10 in the harness.
    if case.startswith('Snapshot'):
        require(text.count('CSEL W0,') == 1 and text.count('1:X0=0)') == 1, 'reader changed')
        return text.replace('CSEL W0,', 'CSEL W10,').replace('1:X0=0)', '1:X10=0)')
    return text


def registers(row):
    return tuple(sorted(row.replace('1:X10=', '1:X0=').rstrip(';').split('; ')))


def canonical_instruction(text):
    row = ''.join(text.partition('//')[0].lower().split())
    return re.sub(r'#0x[0-9a-f]+', lambda m: '#' + str(int(m[0][1:], 16)), row)


def linked_trial(source, emitted, disassembly):
    """Verify both contiguous inline test bodies in the executable after GCC allocated registers."""
    parts = {0: [], 1: []}
    actor = None
    for line in emitted.splitlines():
        if line.startswith('#START _litmus_P'):
            actor = int(line.rsplit('P', 1)[1])
            require(actor in parts and not parts[actor], 'missing or duplicated participant')
        elif line.strip():
            require(actor in parts, 'missing litmus thread label')
            parts[actor].append(canonical_instruction(line))
    rows = [s.rstrip(';').split('|') for s in source.splitlines() if '|' in s][1:]
    windows = {}
    for actor, actual in parts.items():
        expected = [canonical_instruction(row[actor]) for row in rows]
        mapping = {}
        require(len(expected) == len(actual) > 0, 'wrong number of instructions')
        for before, after in zip(expected, actual, strict=True):
            # Wn and Xn are views of one register. Preserve its width and identity.
            regex = r'([wx])(\d+)'
            require(re.sub(regex, r'\1N', before) == re.sub(regex, r'\1N', after), 'changed instruction')
            for (_, src), (_, dst) in zip(re.findall(regex, before), re.findall(regex, after), strict=True):
                require(mapping.setdefault(src, dst) == dst, 'inconsistent allocation')
        require(len(set(mapping.values())) == len(mapping), 'unexpected register alias')
        body = re.search(rf'(?m)^[0-9a-f]+ <P{actor}>:\n((?:[ \t]+[^\n]*\n)+)', disassembly + '\n')
        require(body is not None, f'missing P{actor} symbol in the native executable')
        code = re.findall(r'(?m)^\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+(.+)$', body[1])
        windows_found = []
        for i in range(len(code) - len(actual) + 1):
            chunk = code[i : i + len(actual)]
            if [canonical_instruction(s) for _, _, s in chunk] == actual:
                address = int(chunk[0][0], 16)
                require(
                    all(int(a, 16) == address + 4 * j for j, (a, _, _) in enumerate(chunk)),
                    'noncontiguous test',
                )
                blob = b''.join(int(raw, 16).to_bytes(4, 'little') for _, raw, _ in chunk)
                windows_found.append({'address': address, 'bytes': blob.hex(), 'registers': mapping})
        require(len(windows_found) == 1, 'native test sequence absent or ambiguous')
        windows[f'P{actor}'] = windows_found[0]
    return windows


def histogram(case, text, total, model):
    label = 'AID' + case
    lines = text.splitlines()
    require(lines[0] == f'Test {label} Allowed', 'wrong native case')
    match = re.fullmatch(r'Histogram \((\d+) states?\)', lines[1])
    require(match is not None, 'missing histogram')
    n = int(match[1])
    counts = {}
    for line in lines[2 : 2 + n]:
        hit = re.fullmatch(r'(\d+)\s*([:*])>(.+;)', line)
        require(hit is not None, f'invalid histogram entry {line!r}')
        value, flag, row = hit.groups()
        require(
            row in model['states'] and row not in counts and int(value) > 0, 'unmodelled register result'
        )
        require((flag == '*') == (row in model['matching']), 'wrong condition in histogram')
        counts[row] = int(value)
    require(len(counts) == n and sum(counts.values()) == total, 'incomplete native run')
    stale = sum(counts.get(row, 0) for row in model['matching'])
    expected = 'Never' if not stale else 'Always' if stale == total else 'Sometimes'
    for key in [
        f'Positive: {stale}, Negative: {total - stale}',
        f'Hash={model["herd_hash"]}',
        f'Observation {label} {expected} {stale} {total - stale}',
    ]:
        require(lines.count(key) == 1, f'missing or incorrect result {key}')
    return {'histogram': counts, 'matching': stale, 'samples': total}


def prepare(directory, models, size, runs):
    out = directory / 'out'
    out.mkdir()
    program = {}
    for case in CASES:
        path = directory / f'AID{case}.litmus'
        source = (FILES / path.name).read_text(encoding='ascii')
        body = native_input(case, source)
        path.write_text(body, encoding='ascii')
        expected = models[case]
        predicate = body.splitlines()[-1]
        model = observation(run('-model', 'aarch64.cat', path, cwd=directory), case, predicate)
        for key in ('states', 'matching'):
            require(
                set(map(registers, model[key])) == set(map(registers, expected[key])),
                f'changed {case} outcomes after register allocation',
            )
        program[case] = model
    args = [
        'litmus7',
        '-mach',
        'aarch64',
        '-gcc',
        'gcc',
        '-ccopts=-O2 -march=armv8-a',
        '-s',
        str(size),
        '-r',
        str(runs),
        '-a',
        '2',
        '-o',
        'out',
        *[f'AID{case}.litmus' for case in CASES],
    ]
    invoke(*args, cwd=directory)
    require({p.stem[3:] for p in out.glob('AID*.c')} == set(CASES), 'generator omitted an input')
    invoke('make', '-j2', cwd=out)
    return args, program


def native(args):
    require(
        platform.machine().lower() in ('aarch64', 'arm64') and platform.system() == 'Linux',
        'run on a native AArch64 Linux host',
    )
    require(1 <= args.size <= 100_000 and 1 <= args.runs <= 1_000, 'invalid size or run count')
    report = study(args.rust)
    with tempfile.TemporaryDirectory(prefix='aid-litmus-') as name:
        work = Path(name)
        command, program = prepare(work, report['cases'], args.size, args.runs)
        out = work / 'out'
        result = {
            'format': 'aid.aarch64.host',
            'version': 1,
            'utc': datetime.now(timezone.utc).isoformat(),
            'os': platform.system(),
            'machine': platform.machine(),
            'gcc': invoke('gcc', '-dumpfullversion'),
            'litmus7': invoke('litmus7', '-version'),
            'herd7': report['herd7'],
            'command': command,
            'model': report['model'],
            'snapshot_result_register': 'W10',
            'cases': {},
        }
        for case in CASES:
            stem = 'AID' + case
            src = work / (stem + '.litmus')
            exe = out / (stem + '.exe')
            asm = (out / (stem + '.t')).read_text(encoding='ascii')
            windows = linked_trial(src.read_text(encoding='ascii'), asm, invoke('objdump', '-d', exe))
            record = histogram(case, invoke('./' + exe.name, cwd=out), args.size * args.runs, program[case])
            result['cases'][case] = {
                'source_sha256': report['cases'][case]['sha256'],
                'harness_input_sha256': sha256(src.read_bytes()).hexdigest(),
                'exe_sha256': sha256(exe.read_bytes()).hexdigest(),
                'herd_hash': program[case]['herd_hash'],
                'assembly': asm.splitlines(),
                'windows': windows,
                **record,
            }
            print(f'Host {case}: {record["matching"]}/{record["samples"]}', flush=True)
        return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--size', type=int, default=10_000)
    parser.add_argument('--runs', type=int, default=100)
    parser.add_argument('--rust', action='store_true')
    parser.add_argument('-o', '--output', type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists() or args.output.is_symlink():
        parser.error('choose a new output file')
    report = native(args)
    with args.output.open('x', encoding='utf-8') as file:
        json.dump(report, file, indent=2)
        file.write('\n')
