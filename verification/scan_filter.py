"""Create a separate local Scan build for the spectrum test and time it."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import statistics
import subprocess

from objectinfo import require
from verification.frontend import ROOT
from verification.native import native_target

MANIFEST = '2e6499c89e11190d080ece1cfd80ec650ea89d206e18366cf84888dbd2a1b737'


def copy_case(source, dest):
    """Copy only pinned application assets. Do not copy any bundled tools or binaries."""
    source = source.resolve()
    data = (source / 'SHA256SUMS').read_bytes()
    require(sha256(data).hexdigest() == MANIFEST, 'expected Scan at 94eb386')
    require(not dest.resolve().is_relative_to(source), 'working copy must be separate')
    dest.mkdir()
    (dest / 'reports').mkdir()
    for line in data.decode().splitlines():
        digest, raw = line.split('  ', 1)
        file = Path(raw)
        if file.parts[0] not in ('web', 'tools', 'tests', 'native', 'src', 'examples', 'build.py'):
            continue
        path = source / file
        require(not path.is_symlink() and path.resolve().is_relative_to(source), 'unexpected source path')
        content = path.read_bytes()
        require(sha256(content).hexdigest() == digest, f'unexpected input {file}')
        target = dest / file
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open('xb') as output:
            output.write(content)


def prepare(source, dest):
    copy_case(source, dest)
    target = native_target()
    require(target in ('aarch64', 'x86_64'), 'expected a Linux host with C11')
    for name in ('build.py', 'tests/ir.py'):
        path = dest / name
        text = path.read_text().replace('x86_64', target)
        if name == 'build.py':
            marker = "sample project back'"
            require(text.count(marker) == 1, 'missing export list')
            text = text.replace(marker, "sample project back filter_spectrum'")
        path.write_text(text)
    lib = (ROOT / 'examples/arithmetic/filter512.aid').read_text('ascii')
    with (dest / 'src/spectrum.aid').open('a') as f:
        f.write('\n' + lib[lib.index('fn reverse_bin(') :])
    # Both variants still have the original single-bin function. Keep it
    # available to the supplied tests and to the paired benchmark.
    p = dest / 'web/engine.mjs'
    code = p.read_text()
    a = code.index('      for(let j=0;j<D;j++){', code.index('  filtered(taper)'))
    b = code.index('      this.fft(true,this.filteredBins);', a)
    require('check(api.ramp(' in code[a:b], 'missing JS frequency loop')
    p.write_text(
        code[:a]
        + """      check(api.filter_spectrum(z.ptr,this.tw[1].ptr,taper,plan[i].gain,da,this.filteredBins.ptr),'Filter');
"""
        + code[b:]
    )
    p = dest / 'native/reconstruct.c'
    code = p.read_text()
    a = code.index('        for(unsigned j=0;j<D;j++){', code.index('        fft(0,freq);'))
    b = code.index('        fft(1,filtered);', a)
    require('require(!ramp(' in code[a:b], 'missing C frequency loop')
    p.write_text(
        code[:a]
        + """        require(!filter_spectrum(freq,roots[1],taper,frame[i].gain,
                       (Real)(meta.degrees*(PI/180)/meta.views),filtered),"filter");
"""
        + code[b:]
    )
    print('PASS copied pinned Scan inputs and selected filter_spectrum in local JS and C hosts', flush=True)


def summarize(data):
    result = json.loads(data)
    print(json.dumps(result), flush=True)
    stats = []
    for times in result['times']:
        require(len(times) == 40 and min(times) > 0, 'incomplete timing data')
        stats.append((statistics.median(times), sorted(times)[37]))
    (before, p95), (after, p95_new) = stats
    print(
        f'{result["profile"]} {result["precision"]} median/p95 us: '
        f'{before:.3f}/{p95:.3f} -> {after:.3f}/{p95_new:.3f}, ratio {before / after:.3f}',
        flush=True,
    )


def benchmark(dest):
    dest = dest.resolve()
    for precision in ('f32', 'f64'):
        temp = dest / 'build' / ('bench-' + precision + '.bin')
        require(not temp.exists(), 'use a new working copy for a new benchmark')
        folder = dest / 'build' / ('native-' + precision)
        client = folder.parent / ('bench-' + precision)
        require(not client.exists(), 'benchmark executable already exists')
        node = subprocess.check_output(
            ['node', Path(__file__).with_suffix('.mjs'), dest, precision], cwd=dest, timeout=150
        )
        summarize(node)
        flags = ['-DSINGLE'] if precision == 'f32' else []
        subprocess.run(
            [
                'cc',
                '-std=c11',
                '-O3',
                '-Wall',
                '-Wextra',
                '-Werror',
                '-ffp-contract=off',
                *flags,
                '-I',
                folder,
                Path(__file__).with_suffix('.c'),
                folder / 'module.o',
                '-o',
                client,
            ],
            check=True,
            timeout=60,
        )
        summarize(subprocess.check_output([client, temp], cwd=dest, timeout=120))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    create = sub.add_parser('prepare', help='create a fresh copy without building it')
    create.add_argument('source', type=Path)
    create.add_argument('dest', type=Path)
    measure = sub.add_parser('bench', help='run the separately built trusted client')
    measure.add_argument('dest', type=Path)
    args = parser.parse_args()
    if args.command == 'prepare':
        prepare(args.source, args.dest)
    else:
        benchmark(args.dest)


if __name__ == '__main__':
    main()
