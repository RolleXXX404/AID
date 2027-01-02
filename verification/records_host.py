"""Check the optional record helpers with freshly built Wasm and generated metadata."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from bundle import build
from check import compile_source
from finite_check import evaluate
from model import run
from objectinfo import require
from proof_profile import Session
from verification.frontend import ROOT, checked_ir


def remap(root):
    source = ROOT / 'examples/models/tickets.aid'
    original = source.read_text(encoding='ascii')
    specification = source.with_suffix('.json').read_bytes()
    permuted = original.replace(
        'Delay = 7; Complete = 11; Deliver = 23; Poll = 0;',
        'Delay = 23; Complete = 7; Deliver = 0; Poll = 11;',
    ).replace('head: u32; delayed: u32; paid: u32;', 'paid: u32; head: u32; delayed: u32;')
    graph = evaluate(original.encode(), specification, graph=True, rust=True)
    require(graph['status'] == 'closed' and graph['states'] == 7, 'unexpected ticket model')
    names = ('deliver', 'unchecked')
    reference = compile_source(original)
    rows = [
        dict(before=state, action=action, step=name, expected=run(reference, name, [state, code]))
        for state in graph['graph']['states']
        for action, code in graph['actions'].items()
        for name in names
    ]
    (root / 'tickets.json').write_text(json.dumps(rows), encoding='ascii')
    for label, src in [('original', original), ('permuted', permuted)]:
        m = compile_source(src, 'wasm32')
        ir = checked_ir(src, m, True)
        path = root / label
        build(m, src.encode(), path, 3, False, wasm_export=names)
        require((path / 'raw.ll').read_bytes() == ir.encode(), 'inconsistent exported IR')
    script = Path(__file__).with_name('records_remap.mjs')
    subprocess.run(['node', script], cwd=root, check=True, timeout=60)


def exercise(ts):
    source = Path(__file__).with_suffix('.aid')
    raw = source.read_bytes()
    text = raw.decode('ascii')
    mod = compile_source(text, 'wasm32')
    ir = checked_ir(text, mod, True)
    with TemporaryDirectory() as work:
        with Session():
            remap(Path(work))
        for level in range(4):
            path = Path(work) / f'host-{level}'
            build(mod, raw, path, level, False, wasm_export=('visit', 'sample'))
            require((path / 'raw.ll').read_bytes() == ir.encode(), 'IR changed')
            artifact = path / 'module.wasm'
            before = artifact.read_bytes()
            for suffix in ('mjs', 'd.mts'):
                shutil.copy(ROOT / 'library' / ('wasm_records.' + suffix), path)
            shutil.copy(source.with_suffix('.mjs'), path)
            subprocess.run(['node', 'records_host.mjs'], cwd=path, timeout=60, check=True)
            require(before == artifact.read_bytes(), 'guest changed')
            subprocess.run(['sha256sum', '-c', '--quiet', 'SHA256SUMS'], cwd=path, timeout=30, check=True)
            print('PASS', f'O{level}', len(before), 'Wasm bytes', sha256(before).hexdigest(), flush=True)
        if ts:
            shutil.copy(source.with_suffix('.mts'), path)
            subprocess.run(['tsc', '--version'], cwd=path, timeout=60, check=True)
            subprocess.run(
                [
                    'tsc',
                    '--noEmit',
                    '--strict',
                    '--target',
                    'ES2022',
                    '--module',
                    'nodenext',
                    'records_host.mts',
                ],
                cwd=path,
                timeout=90,
                check=True,
            )
            print('PASS generated types and 18 expected static errors', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--typescript', action='store_true')
    exercise(parser.parse_args().typescript)
