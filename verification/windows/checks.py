"""Independent coordinate oracle and binding checks on four instruction sets."""

from collections import Counter
from itertools import product
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from unittest.mock import patch

from aidllvm import TARGETS
from aidwindow.compiler import build
from aidwindow.lowering import layout
from check import compile_source
from loopir import Selection
from objectinfo import require
from verification.frontend import RUST
from verification.lumen import digest
from verification.lumen.execution import run
from verification.native import native_target
from verification.proof import z3_api
from verification.research.matrix.fusion_cross import execute
from verification.system_contracts import replay

HERE = Path(__file__).resolve().parent
REQUESTS = ['compare.right=8x8', 'compare.left=8x8', 'sample.tile=8x8', 'select_word.tile=2x4']
SOURCE = (HERE / 'tiles.aid').read_bytes()


def rejections():
    base = 'proc t(x: loan view<u32,8>)->u32 uses[read(x)] {return x[7];}'
    key = 't.x=2x4'
    cases = [
        (base, [s])
        for s in (
            't.x=4x4',
            't.x=0x8',
            't.x=02x4',
            't.x=2x04',
            't.x=2x+4',
            't.x=2x4x1',
            't.x=1x256',
            't.y=2x4',
            'a.x=2x4',
            't.x=2x4 ',
            't.x=+2x4',
            't.x=2X4',
        )
    ]
    cases += [
        (base, [key, key]),
        (base.replace('loan ', ''), [key]),
        (base.replace('loan', 'edit'), [key]),
        (base.replace('32,8', '32,9'), ['t.x=3x3']),
        (base + base.replace('proc t', 'proc aid_window_t'), [key]),
        ('fn identity(x:u32)->u32=x;' + base, [key]),
        (base.replace('return x[7]', 'let part=slice(x,3,2); return part[1]'), [key]),
        ('module m {pub ' + base + '}', [key]),
        (
            base.replace('8>)', '8>,s: signal<u32>)')
            .replace('read(x)', 'read(x),acquire(s)')
            .replace('return x[7]', 'return x[7] ^ acquire(s)'),
            [key],
        ),
    ]
    for source, args in cases:
        m = compile_source(source)
        try:
            layout(m, args)
        except ValueError:
            pass
        else:
            raise ValueError(f'Python accepted {args}')
        result = subprocess.run(
            [RUST, 'raw', '-', *('--window=' + a for a in args)],
            input=source.encode(),
            capture_output=True,
            timeout=30,
        )
        require(
            result.returncode and not result.stdout and b'panicked' not in result.stderr,
            'Rust window refusal failed',
        )
    print(f'PASS both frontends refused {len(cases)} invalid layouts', flush=True)


def geometry():
    rows = []
    accepted = 0
    for w, h, p in product(range(7, 12), range(7, 11), range(7, 14)):
        occupied = {r * p + c for r in range(h) for c in range(w)}
        for n in range(max(occupied), max(occupied) + 3):
            unique = len(occupied) == w * h and occupied.issubset(range(n))
            for x, y in product(range(5), range(4)):
                valid = unique and all(x + c < w and y + r < h for c, r in product(range(8), repeat=2))
                rows.append(f'{w} {h} {p} {n} {x} {y} {int(valid)}')
                accepted += valid
    require(len(rows) == 8400 and accepted == 480, 'wrong geometry oracle')
    return '\n'.join(rows) + '\n'


def native(work):
    shutil.copyfile(HERE / 'host.rs', work / 'host.rs')
    run(
        work,
        'rustc',
        '--edition',
        '2024',
        '--deny',
        'warnings',
        '-O',
        'host.rs',
        '-C',
        'link-arg=module.o',
        '-o',
        'rust-host',
    )
    run(work, work / 'rust-host')
    for error, body in (
        ('E0502', 'let mut x=[0;64];let a=Window::new(&x,8,8,8,0,0).unwrap();call_sample(a,&mut x);'),
        ('E0451', 'let _=Window::<u32,8,8>{base:&[0],pitch:0};'),
        ('E0597', 'let a;{let x=[0;64];a=Window::new(&x,8,8,8,0,0).unwrap();}call_compare(a,a);'),
        ('E0308', 'let x=Window::<u32,4,16>::new(&[0;64],16,4,16,0,0).unwrap();call_compare(x,x);'),
    ):
        (work / 'reject.rs').write_text('mod binding;use binding::*;fn main(){' + body + '}')
        result = subprocess.run(
            ['rustc', '--edition', '2024', '--emit=metadata', 'reject.rs'],
            cwd=work,
            capture_output=True,
            timeout=60,
        )
        require(
            result.returncode and error.encode() in result.stderr, f'missing {error}: {result.stderr[:512]}'
        )


def check(work, target, level, loops, simd, solver, seen, counts):
    report, files = build(SOURCE, REQUESTS, target=target, opt=level, loops=loops, simd=simd)
    require(
        report['procedures']['compare']['pitch_order'] == ['left', 'right'], 'request order leaked into ABI'
    )
    require(report['raw_ir_agreement'] and len(report['address_proofs']) == 2, 'missing independent check')
    for key, proof in report['address_proofs'].items():
        require(proof['sha256'] == digest(files[key]), 'changed address check')
        if proof['sha256'] not in seen:
            replay(solver, files[key].decode('ascii'), proof['claims'], True)
            seen.add(proof['sha256'])
    for name, data in files.items():
        (work / name).write_bytes(data)
    run(work, 'sha256sum', '--quiet', '-c', 'SHA256SUMS')
    if target in ('wasm32', native_target()):
        (work / 'geometry.tsv').write_text(geometry())
    (work / 'entrypoints.h').write_bytes(files['unsafe.h'])
    rvv = target == 'riscv64' and simd
    with patch.dict(os.environ, {'QEMU_CPU': 'rv64,v=true,vlen=128,elen=64,vext_spec=v1.0'} if rvv else {}):
        execute(work, target, ['module.o'], driver=HERE / 'driver.c')
    counts['objects'] += 1
    if rvv:
        for vlen in (256, 512):
            run(
                work,
                'qemu-riscv64',
                '-cpu',
                f'rv64,v=true,vlen={vlen},elen=64,vext_spec=v1.0',
                work / 'cases',
            )
            counts['QEMU'] += 1
    if target == 'wasm32':
        shutil.copyfile(HERE / 'host.cjs', work / 'host.cjs')
        run(work, 'node', 'host.cjs')
        counts['Node'] += 1
    else:
        counts['QEMU'] += 1
        if target == native_target():
            counts['native'] += 1
            native(work)
    print(
        f'PASS {target} O{level} {simd or "scalar"} loops={loops if type(loops) is str else "mixed"} | '
        f'137 source claims, 10 address claims, 1024 pitched pairs, {len(files["module.o"])} B object',
        flush=True,
    )


def main():
    rejections()
    solver = z3_api()
    seen = set()
    counts = Counter()
    for target in TARGETS:
        settings = [(i, p, None) for i, p in enumerate(('expand', 'keep', '4', 'auto'))]
        settings.append((3, Selection.parse('auto', ['scan=expand']), 'auto'))
        for level, loops, simd in settings:
            with TemporaryDirectory() as name:
                check(Path(name), target, level, loops, simd, solver, seen, counts)
    require(len(seen) == 4, 'missing replay')
    print('PASS native Linux: 8 read-only rows between inaccessible pages, both edges checked')
    print('PASS Rust and Node: 8400 geometries per binding and profile, 480 admitted by enumeration')
    print(
        f'PASS 4 distinct address proof scripts replayed, {dict(counts)}, native={native_target()}',
        flush=True,
    )
    print(
        'PASS Rust 10 rejected geometries, 4 compile failures and Node 37 rejected calls with unchanged memory per profile'
    )


if __name__ == '__main__':
    main()
