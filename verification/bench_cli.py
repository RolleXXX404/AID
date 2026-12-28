#!/usr/bin/env python3
"""Measure a fresh Python process and checked directory against the previous AID release."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from aidllvm import version
from check import compile_source
from verification.bench_build import paired, git, WARM_UP
from verification.fusion import verify_example

BASE = 'f39a85251da6dd8ebe05f4c1a75897fe982d753f'


def extract(tmp, revision):
    folder = tmp / revision
    folder.mkdir()
    archive = tmp / 'source.tar'
    subprocess.run(['git', '--no-replace-objects', 'archive', '--format=tar',
                    f'--output={archive}', revision], cwd=ROOT, timeout=30, check=True,
                   env=dict(os.environ, GIT_ALLOW_PROTOCOL='file', GIT_NO_LAZY_FETCH='1'))
    subprocess.run(['tar', '-xf', archive, '-C', folder], check=True, timeout=30)
    archive.unlink()
    return folder


def read_checked(folder, filename, reference):
    report = json.loads((folder / 'report.json').read_text(encoding='utf-8'))
    if (report['undefined_symbols'] or not report['require_closed']
            or report['optimization'] != 2 or report['target']['name'] != 'aarch64'):
        raise ValueError(f'{filename}: wrong audited profile')
    files = {path.name: path.read_bytes() for path in folder.iterdir()}
    for name, metadata in report['files'].items():
        data = files[name]
        if len(data) != metadata['bytes'] or sha256(data).hexdigest() != metadata['sha256']:
            raise ValueError(f'{filename}: invalid bundle contents')
    if files['raw.ll'] != reference:
        raise ValueError(f'{filename}: unexpected raw IR')
    if not all(s['reference'] for s in report['object']['functions']):
        raise ValueError(f'{filename}: unrecognized machine code')
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pairs', type=int, default=24)
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.pairs < 8 or args.pairs % 2:
        parser.error('use an even number of pairs >= 8')
    if args.output and args.output.exists():
        parser.error('output already exists')
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    current = git('rev-parse', 'HEAD')
    report = dict(utc=datetime.now(timezone.utc).isoformat(), base=BASE, revision=current,
                  host=platform.machine(), python=platform.python_version(), llvm=version(),
                  target='aarch64', opt=2, affinity=sorted(os.sched_getaffinity(0)),
                  pairs=args.pairs, warmup=WARM_UP, dirty=bool(git('status', '--porcelain')),
                  sources={}, results={})
    with tempfile.TemporaryDirectory(prefix='aid-startup-') as tmp:
        work = Path(tmp)
        old, new = (extract(work, rev) for rev in (BASE, current))
        print('Fresh processes, build --closed, AArch64 O2')
        print('Median wall milliseconds     base   changed   paired ratio   wins')
        for stem in ('notify', 'queue'):
            filename = f'examples/{stem}.aid'
            source = (new / filename).read_bytes()
            if source != (old / filename).read_bytes():
                raise ValueError(f'{filename}: source changed')
            report['sources'][filename] = sha256(source).hexdigest()
            refs = [compile_source(source.decode(), fuse_guards=flag).ir.encode() for flag in (False, True)]
            if stem == 'queue':
                verify_example(stem, 'aarch64', source.decode())

            def launch(i, tree):
                dst = work / f'{stem}-{tree.name}-{i}'
                subprocess.run([sys.executable, '-B', 'aidc.py', 'build', filename,
                                '-O2', '--target', 'aarch64', '--closed', '-o', dst],
                               cwd=tree, check=True, timeout=60, stdout=subprocess.DEVNULL)
                return dst

            def check(before, after):
                a, b = [read_checked(folder, filename, ref)
                        for folder, ref in zip((before, after), refs, strict=True)]
                same = ['abi.json', 'source.aid', 'module.h', 'module.rs']
                if stem == 'notify':
                    same += ['raw.ll', 'module.o', 'module.s', 'disassembly.txt']
                return set(a) == set(b) and all(a[key] == b[key] for key in same)

            report['results'][stem] = paired(filename, args.pairs, lambda i: i,
                                             lambda i: launch(i, old), lambda i: launch(i, new), check)
    if args.output:
        with args.output.open('x', encoding='utf-8') as file:
            json.dump(report, file, indent=2)
            file.write('\n')


if __name__ == '__main__':
    main()
