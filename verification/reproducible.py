#!/usr/bin/env python3
"""Verify two independent build directories per source, target and optimization level."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from aidllvm import TARGETS


def matrix(protocol):
    if not protocol:
        for target in TARGETS:
            for opt in (0, 2):
                yield ROOT / 'examples/wire/msg_info.aid', target, opt
        return
    folder = ROOT / 'examples/contracts'
    for target in TARGETS:
        if target == 'wasm32':
            yield folder / 'bounds.aid', target, 2
            yield ROOT / 'verification/protocol_wasm.aid', target, 2
        else:
            for name in ('bounds', 'cq', 'fanout', 'relay', 'sq'):
                yield folder / f'{name}.aid', target, 2
            for name in ('submission', 'ack', 'observe', 'retry'):
                yield ROOT / 'examples/systems' / f'{name}.aid', target, 2


def check_build(work, path, source, target, opt, protocol):
    work.mkdir(parents=True)
    path.write_bytes(source)
    output = work / 'objects'
    options = [] if target == 'wasm32' else ['--reviewed' if protocol else '--closed']
    subprocess.run(
        [
            sys.executable,
            '-B',
            ROOT / 'aidc.py',
            'build',
            path,
            '--target',
            target,
            f'-O{opt}',
            *options,
            '-o',
            output,
        ],
        cwd=work,
        check=True,
        stdout=subprocess.PIPE,
        timeout=60,
    )
    subprocess.run(['sha256sum', '-c', '--quiet', 'SHA256SUMS'], cwd=output, check=True, timeout=30)
    files = {item.name: item.read_bytes() for item in output.iterdir()}
    if protocol:
        report = json.loads(files['report.json'])
        if target != 'wasm32' and not report.get('review'):
            raise RuntimeError('missing reviewed release identity')
        inputs = {name for name in files if name.endswith('.smt2')}
        if not inputs or len(inputs) != len(report['proofs']):
            raise RuntimeError('missing or additional proof files')
        for proof in report['proofs']:
            name = f'proof-{proof["procedure"]}.smt2'
            smt = files[name]
            inputs.remove(name)
            if (
                proof['status'] != 'proved'
                or proof['query_sha256'] != sha256(smt).hexdigest()
                or proof['conditions'] + int(bool(proof.get('entry_sat'))) != smt.count(b'(check-sat')
            ):
                raise RuntimeError('invalid proof manifest')
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        '--protocol',
        action='store_true',
        help='compare proof-bearing builds, including all reviewed native contracts',
    )
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='aid-repeat-') as tmp:
        for src, target, opt in matrix(args.protocol):
            source = src.read_bytes()
            copies = []
            for i, folder in enumerate(('work-one', 'work two')):
                work = Path(tmp) / folder / target / str(opt) / src.stem
                copies.append(
                    check_build(work, work / f'input-{i}.aid', source, target, opt, args.protocol)
                )
            a, b = copies
            changed = sorted(name for name in set(a) | set(b) if a.get(name) != b.get(name))
            if changed:
                raise RuntimeError(f'{src.name} {target} O{opt}: different files {changed}')
            print(f'PASS {src.name} {target} O{opt}: {len(a)} identical files in both builds', flush=True)


if __name__ == '__main__':
    main()
