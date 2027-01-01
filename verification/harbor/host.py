"""Prepare an isolated source tree for the supplied Harbor tests on Linux."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct
from tempfile import TemporaryDirectory

from objectinfo import require
from verification.harbor import MANIFEST, read_case
from verification.native import native_target
from verification.c11 import exercise


def prepare(source, dest):
    files = read_case(source)
    require(not dest.resolve().is_relative_to(source.resolve()), 'choose a new path outside the snapshot')
    host = native_target()
    require(host in ('aarch64', 'x86_64'), 'need an AArch64 or x86-64 host')
    dest.mkdir()
    for name, data in files.items():
        if name.startswith(('src/', 'tools/', 'web/')) or name == 'reproduce.sh':
            f = dest / name
            f.parent.mkdir(exist_ok=True, parents=True)
            with f.open('xb') as stream:
                stream.write(data)

    def adapt(name, old, new, expected=1):
        script = dest / 'tools' / name
        text = script.read_text()
        require(text.count(old) == expected, f'{name} adaptation no longer applies')
        script.write_text(text.replace(old, new))

    # Keep gate/ as the original x86-64 reference. Link fresh local
    # objects for the native tests, keeping target-specific C declarations.
    adapt('build.sh', '--target x86_64 --format', f'--target {host} --format')
    adapt(
        'build.sh',
        'build gate x86_64 gate --closed',
        'build gate x86_64 gate --closed\nbuild gate aarch64 gate-aarch64 --closed\nbuild gate riscv64 gate-riscv64 --closed',
    )
    if host == 'aarch64':
        adapt('build.sh', 'cc -shared build/x86_64/', 'cc -shared build/aarch64/')
        adapt('build.sh', 'build/{gate,x86_64}', 'build/{gate-aarch64,aarch64}')
        adapt('cross.py', "'x86_64 native'", "'aarch64 native'")
    adapt('cross.py', "t+'-linux-gnu-as',*flags", "'clang-19','--target='+t+'-linux-gnu','-c',*flags")
    adapt(
        'cross.py',
        "assert sp.check_output(['node'",
        "Path('reports/inputs.bin').write_bytes((tmp/'data').read_bytes())\n        "
        "Path('reports/outputs.bin').write_bytes(want)\n        assert sp.check_output(['node'",
    )
    adapt('browser.py', 'shutil.which("chromium")', 'os.environ.get("CHROMIUM",shutil.which("chromium"))')
    require(not (dest / 'build').exists(), 'expected only source files')
    print('PASS 168 inputs', MANIFEST, 'native', host, 'no imported objects')


def table(dest, folder):
    with (folder / 'rows.h').open('x') as out:
        for label in ('inputs', 'outputs'):
            data = (dest / 'reports' / (label + '.bin')).read_bytes()
            require(len(data) == 4801 * 48, 'wrong number of rows')
            expected = {
                'inputs': '64af44172c59bae26b0fba157603b7a9a2906ed6598d177cf5c802791c5e7caf',
                'outputs': '679832c460c74161c15f2e872563a9b7f6290e134a52b5ccc04796caf6715253',
            }
            require(sha256(data).hexdigest() == expected[label], f'unexpected {label} stream')
            print('PASS', label, len(data), sha256(data).hexdigest(), flush=True)
            print('static const uint32_t ' + label + '[] = {', file=out)
            for row in struct.iter_unpack('<12I', data):
                print(','.join(str(k) + 'u' for k in row) + ',', file=out)
            print('};', file=out)


def compare(source, dest):
    inputs = read_case(source)
    for target in ('aarch64', 'riscv64', 'x86_64', 'wasm32', 'gate'):
        files = ['raw.ll', 'target.ll', 'module.s', 'module.o', 'abi.json']
        if target == 'wasm32':
            files += ['module.wasm', 'module.mjs', 'module.d.mts']
        else:
            files += ['module.h', 'module.rs']
        for f in files:
            name = 'build/' + target + '/' + f
            require((dest / name).read_bytes() == inputs[name], f'different {name}')
        print('PASS', target, *files, flush=True)
    for name in ('port', 'gate'):
        path = f'src/{name}.aid'
        require(inputs[path] == (dest / path).read_bytes(), 'case source changed')
    for name, data in sorted(inputs.items()):
        if not name.startswith('reports/') or not name.endswith('.json'):
            continue
        old = json.loads(data)
        new = json.loads((dest / name).read_bytes())
        if name == 'reports/cross.json':
            require(
                new['targets']
                == [native_target() + ' native', 'wasm32 Node', 'aarch64 QEMU user', 'riscv64 QEMU user'],
                'unexpected host or guest list',
            )
            old['targets'] = new['targets']
        if name == 'reports/ui.json':
            print('Chromium', new['chromium'], flush=True)
            old['chromium'] = new['chromium']
        require(json.dumps(old, sort_keys=True) == json.dumps(new, sort_keys=True), f'{name} mismatch')
        print('PASS report', name, flush=True)
    # The host name is embedded into the page. No other change is expected.
    page = (dest / 'Harbor.html').read_bytes()
    before = inputs['Harbor.html']
    if native_target() == 'aarch64':
        require(before.count(b'x86_64 native') == 1, 'unknown target metadata')
        before = before.replace(b'x86_64 native', b'aarch64 native')
    require(page == before, 'different standalone page')
    print(
        'PASS standalone page except native target label', len(page), sha256(page).hexdigest(), flush=True
    )
    with TemporaryDirectory() as work:
        folder = Path(work)
        table(dest, folder)
        directory = dest / 'build/x86_64'
        (folder / 'module.h').write_bytes((directory / 'module.h').read_bytes())
        exercise(
            folder,
            'x86_64',
            [(directory / 'module.o').resolve()],
            True,
            native_target(),
            driver=Path(__file__).with_name('rows.c'),
        )
        print('PASS x86-64 4801 rows, 230448 output bytes')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['prepare', 'compare'])
    parser.add_argument('source', type=Path)
    parser.add_argument('dest', type=Path)
    args = parser.parse_args()
    (prepare if args.action == 'prepare' else compare)(args.source, args.dest)


if __name__ == '__main__':
    main()
