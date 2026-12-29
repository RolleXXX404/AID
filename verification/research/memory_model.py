#!/usr/bin/env python3
"""Check AArch64 litmus tests against emitted instructions and run local herd7."""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from aidllvm import emit, version
from check import compile_source
from objectinfo import inspect_elf, require
from verification.aid_core import example_module
from verification.frontend import checked_ir
from verification.publication import instructions
from verification.research.protocol_abi import Client

HERE = Path(__file__).resolve().parent
FILES = HERE / 'litmus'
BASES = ('SnapshotAB', 'SnapshotBA', 'Publish', 'Reclaim')
NEGATIVES = ('NoAcquire', 'Relaxed')
CASES = (*BASES, *(stem + change for stem in ('Snapshot', 'Publish', 'Reclaim') for change in NEGATIVES))
INITIAL = {
    'Snapshot': 'epoch=0;payload=0;0:X0=payload;0:X1=epoch;1:X0=epoch;1:X1=payload;',
    'Publish': 'tail=0;int64_trow=0;0:X0=row;0:X1=tail;0:X2=1;int64_t0:X3=42;1:X0=tail;1:X1=row;int64_t1:X9;',
    'Reclaim': 'head=0;int64_trow=1;0:X0=row;0:X1=head;0:X2=1;int64_t0:X8;1:X0=head;1:X1=row;int64_t1:X3=2;',
}


def run(*args, cwd=None):
    cmd = ['herd7', *args]
    p = subprocess.run(cmd, capture_output=True, text=True, cwd=cwd, timeout=60)
    require(p.returncode == 0 and not p.stderr.strip(), f'herd7 failed or warned: {p.stderr[:500]}')
    return p.stdout.strip()


def artifacts(rust):
    out = {}
    for variant, stem in (('SnapshotAB', 'Snapshot'), ('SnapshotBA', 'OrderBA')):
        path = ROOT / 'verification/lab' / f'{stem}.aid'
        src = path.read_text(encoding='utf-8')
        module = compile_source(src, 'aarch64')
        ir = checked_ir(src, module, rust)
        record = {
            'file': path.relative_to(ROOT).as_posix(),
            'source_sha256': sha256(src.encode()).hexdigest(),
            'llvm_ir_sha256': sha256(ir.encode()).hexdigest(),
            'symbol': 'snapshot',
            'profiles': {},
        }
        for opt in (1, 2, 3):
            obj = emit(ir, 'aarch64', 'obj', opt)
            code = instructions(obj, 'snapshot')
            info, _ = inspect_elf(obj, 'aarch64', {})
            require(len(code) == 5 and code[-1] == 'ret', 'expected a four-instruction reader and RET')
            record['profiles'][f'O{opt}'] = {
                'elf_sha256': sha256(obj).hexdigest(),
                'symbol_sha256': info['functions'][0]['sha256'],
                'instructions': code,
            }
        out[variant] = record
    out.update(Client(rust).artifacts)
    src, mod = example_module('memory', 'aarch64')
    obj = emit(checked_ir(src, mod, rust), 'aarch64', 'obj', 2)
    distance = instructions(obj, 'distance')
    require(distance == ['ldar w8, [x0]', 'sub w0, w8, w1', 'ret'], 'unrecognised tail observation')
    out['distance'] = {
        'file': 'examples/memory.aid',
        'source_sha256': sha256(src.encode()).hexdigest(),
        'aarch64_o2_elf_sha256': sha256(obj).hexdigest(),
        'instructions': distance,
    }
    for op, access in [('post_notify', 'stp x8, x3, [x0]'), ('accept_cqe', 'ldr x8, [x0]')]:
        code = out[op]['instructions']
        require(code.index(access) < code.index('stlr w2, [x1]'), f'unexpected {op} cursor release')
    return out


def expected(case, code):
    if case.startswith('Snapshot'):
        family = 'Snapshot'
        epoch, data = (9, 8) if case == 'SnapshotBA' else (8, 9)
        first, second = (1, 0) if epoch == 9 else (0, 1)
        p0 = ['MOV W2,#42', 'STR W2,[X0]', 'MOV W3,#1', 'STLR W3,[X1]']
        p1 = [f'LDAR W8,[X{first}]', f'LDAR W9,[X{second}]', f'CMP W{epoch},#0', f'CSEL W0,WZR,W{data},EQ']
        predicate = rf'exists (1:X{epoch}=1 /\ 1:X{data}=0 /\ 1:X0=0)'
        key = case if case in BASES else 'SnapshotAB'
        for profile in code[key]['profiles'].values():
            require(
                [compact(c) for c in profile['instructions'][:-1]] == [compact(c) for c in p1],
                'litmus reader differs from the decoded snapshot body',
            )
    elif case.startswith('Publish'):
        family = 'Publish'
        p0 = ['STR X3,[X0]', 'STLR W2,[X1]']
        p1 = ['LDAR W8,[X0]', 'LDR X9,[X1]']
        predicate = r'exists (1:X8=1 /\ 1:X9=0)'
    else:
        family = 'Reclaim'
        p0 = ['LDR X8,[X0]', 'STLR W2,[X1]']
        p1 = ['LDAR W9,[X0]', 'STR X3,[X1]']
        predicate = r'exists (1:X9=1 /\ 0:X8=2)'
    if case.endswith('Relaxed'):
        p0[-1] = p0[-1].replace('STLR', 'STR')
    if case.endswith('NoAcquire'):
        p1[0] = p1[0].replace('LDAR', 'LDR')
    return family, p0, p1, predicate


def compact(s):
    return ''.join(s.upper().split())


def validate(text, case, code):
    family, p0, p1, predicate = expected(case, code)
    lines = text.splitlines()
    require(lines[0] == 'AArch64 AID' + case and lines[1] == '{', 'wrong litmus name or architecture')
    start = lines.index('}')
    require(''.join(''.join(lines[2:start]).split()) == INITIAL[family], 'wrong initial state')
    require(compact(lines[start + 1]) == 'P0|P1;', 'wrong participant order')
    rows = lines[start + 2 : -1]
    require(len(rows) == len(p0) == len(p1), 'unexpected litmus length')
    for actual, a, b in zip(rows, p0, p1, strict=True):
        require(compact(actual) == compact(f'{a}|{b};'), 'unexpected litmus instructions')
    require(lines[-1] == predicate, 'wrong stale-value condition')
    return predicate


def observation(raw, case, predicate):
    label = 'AID' + case
    lines = raw.splitlines()
    kind = 'Never' if case in ('SnapshotAB', 'Publish', 'Reclaim') else 'Sometimes'
    positive = int(kind == 'Sometimes')
    n = 3 + positive
    require(
        len(lines) == n + 9
        and lines[0] == f'Test {label} Allowed'
        and lines[1] == f'States {n}'
        and lines[n + 2 : n + 7]
        == [
            'Ok' if positive else 'No',
            'Witnesses',
            f'Positive: {positive} Negative: 3',
            'Condition ' + predicate,
            f'Observation {label} {kind} {positive} 3',
        ]
        and lines[-2].startswith('Time ' + label + ' ')
        and re.fullmatch('Hash=[0-9a-f]{32}', lines[-1]),
        f'unknown or incomplete herd7 outcome for {case}: {raw[:500]}',
    )
    states = lines[2 : n + 2]
    require(len(set(states)) == n, 'duplicated register outcome')
    # Re-evaluate the formula on the listed final registers, independently of the verdict.
    terms = set(re.findall(r'[01]:X\d+=\d+', predicate))
    matches = [row for row in states if terms.issubset(set(row.rstrip(';').split('; ')))]
    require(len(terms) >= 2 and len(matches) == positive, 'wrong register witness')
    return {
        'outcome': kind,
        'condition': predicate,
        'states': states,
        'matching': matches,
        'positive': positive,
        'negative': 3,
        'herd_hash': lines[-1][5:],
    }


def study(rust):
    library = Path(run('-libdir')).resolve()
    cat = library / 'aarch64.cat'
    catalog = {p.name: sha256(p.read_bytes()).hexdigest() for p in sorted(library.glob('*.cat'))}
    require('aarch64.cat' in catalog, 'missing local AArch64 model')
    code = artifacts(rust)
    report = {
        'format': 'aid.aarch64.litmus',
        'version': 1,
        'herd7': run('-version'),
        'llvm': version(),
        'frontends': ['python', 'rust'] if rust else ['python'],
        'model': {
            'name': cat.name,
            'sha256': catalog[cat.name],
            'library_sha256': sha256(json.dumps(catalog, sort_keys=True).encode()).hexdigest(),
        },
        'artifacts': code,
        'cases': {},
    }
    for case in CASES:
        path = FILES / f'AID{case}.litmus'
        source = path.read_text(encoding='ascii')
        predicate = validate(source, case, code)
        raw = run('-model', cat, path, cwd=library)
        result = observation(raw, case, predicate)
        report['cases'][case] = {
            'file': path.relative_to(ROOT).as_posix(),
            'sha256': sha256(source.encode()).hexdigest(),
            **result,
        }
        print(f'{case:<21} {result["outcome"]} {result["positive"]} {result["negative"]}', flush=True)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    parser.add_argument('-o', '--output', type=Path)
    args = parser.parse_args()
    result = study(args.rust)
    if args.output:
        with args.output.open('x', encoding='utf-8') as file:
            json.dump(result, file, indent=2)
            file.write('\n')
