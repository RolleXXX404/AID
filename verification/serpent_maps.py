"""Verify every map coordinate in the original table and mask forms of Serpent."""

import argparse
from hashlib import sha256
from math import ceil
from pathlib import Path
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter_ns
from unittest.mock import patch

from aidllvm import emit_bundle
from bundle import generate
from check import compile_source
from model import run
from objectinfo import require, inspect_wasm
from proof_profile import Session
from verification.frontend import ROOT, checked_ir
from verification.serpent import contents

JS = """
const fs=require('node:fs');
const expected=fs.readFileSync('reference.bin');
if(expected.length!==2304) throw Error('reference');
for(const form of ['tables','masks']){
  for(let opt=0;opt<=3;opt++){
    const memory=new WebAssembly.Memory({initial:1});
    const bytes=new Uint8Array(memory.buffer);
    for(let i=0;i<bytes.length;i++) bytes[i]=(i*37+opt+63)&255;
    const before=Buffer.from(bytes);
    const check=()=>{
        if(memory.buffer!==bytes.buffer || !before.equals(bytes)) throw Error('host memory changed');
    };
    const blob=fs.readFileSync(form+opt+'.wasm');
    const mod=new WebAssembly.Module(blob);
    const {stone}=new WebAssembly.Instance(mod,{env:{__linear_memory:memory}}).exports;
    check();
    for(let r=0;r<6;r++)for(let p=0;p<384;p++){
        if(stone(r,p)!==expected[384*r+p])throw Error(form+' '+opt+' '+r+' '+p);
        check();
    }
    console.log('PASS Node',form,opt,'2304 results, entire 64 KiB preserved at instantiation and after each call');
  }
}
"""


def cost(name, module, src, expected, samples):
    """Time only the calls to the native backend inside a successful build."""
    first, selected, total = [], [], []
    for i in range(samples + 2):
        steps = []

        def timed(*args, **kwargs):
            start = perf_counter_ns()
            result = emit_bundle(*args, **kwargs)
            steps.append((perf_counter_ns() - start) / 1e6)
            return result

        with patch('bundle.emit_bundle', timed):
            files, _ = generate(module, src, 3, False, no_builtins=True, wasm_export=['stone'])
        require(
            files['module.wasm'] == expected and len(steps) == (2 if name == 'tables' else 1),
            'different backend schedule or output',
        )
        if i >= 2:
            first.append(steps[0])
            selected.append(steps[-1])
            total.append(sum(steps))
    for label, series in [('first', first), ('selected', selected), ('total', total)]:
        print(
            'O3',
            name,
            label,
            samples,
            'median',
            round(median(series), 3),
            'p95',
            round(sorted(series)[ceil(0.95 * samples) - 1], 3),
            'ms',
            ','.join(f'{v:.3f}' for v in series),
            flush=True,
        )


def test(root, folder, samples):
    sources = {
        p.stem: data
        for p, data in contents(root)
        if p in (Path('tests/tables.aid'), Path('tests/masks.aid'))
    }
    require(len(sources) == 2, 'missing map inputs')
    oracle = None
    for name in ('tables', 'masks'):
        src = sources[name]
        text = src.decode()
        module = compile_source(text, 'wasm32')
        source = folder / f'{name}.aid'
        source.write_bytes(src)
        ir = checked_ir(text, module, True)
        values = bytes(run(module, 'stone', [r, p])['result'] for r in range(6) for p in range(384))
        if oracle is None:
            oracle = values
            (folder / 'reference.bin').write_bytes(values)
        require(oracle == values and set(values) == {0, 1}, 'different AID grids')
        print('PASS interpreter', name, sha256(values).hexdigest(), flush=True)
        for level in range(4):
            candidate = emit_bundle(
                ir, 'wasm32', level, no_builtins=True, wasm_exports=(('stone', 'stone'),)
            )
            sections = [s['id'] for s in inspect_wasm(candidate['obj'])['sections'] if s['id']]
            needs_table = name == 'tables' and level > 0
            require((12 in sections and 11 in sections) == needs_table, 'unexpected comparison fixture')
            files, report = generate(module, src, level, False, no_builtins=True, wasm_export=['stone'])
            final = files['module.wasm']
            require(not any(s['id'] in (11, 12) for s in report['object']['sections']), 'live data section')
            count = report['wasm'].get('avoided_lookup_tables', 0)
            require(
                count == ([0, 1, 2, 2][level] if name == 'tables' else 0), 'incorrect lowering strategy'
            )
            require(report['wasm']['memory']['reserved_bytes'] == 0, 'host address allocated')
            require(
                files['raw.ll'] == ir.encode() and final == files['module.o'],
                'unexpected physical interface',
            )
            if not needs_table:
                for asset, part in [('target.ll', 'ir'), ('module.s', 'asm'), ('module.o', 'obj')]:
                    require(files[asset] == candidate[part], 'unaffected export changed')
            (folder / f'{name}{level}.wasm').write_bytes(final)
            kit = folder / f'wasm-{name}-{level}'
            cli = subprocess.run(
                [
                    ROOT / 'aid',
                    'build',
                    source,
                    '--target',
                    'wasm32',
                    f'-O{level}',
                    '--wasm-export',
                    'stone',
                    '--no-builtins',
                    '-o',
                    kit,
                ],
                capture_output=True,
                timeout=60,
            )
            require(
                cli.returncode == 0 and (kit / 'module.wasm').read_bytes() == final,
                'export through CLI failed',
            )
            require((b'zero bytes reserved' in cli.stderr) == needs_table, 'incorrect CLI strategy note')
            require((kit / 'abi.json').read_bytes() == files['abi.json'], 'CLI ABI disagreement')
            print(
                name,
                level,
                len(candidate['obj']),
                len(final),
                'bytes',
                count,
                'tables avoided',
                sha256(final).hexdigest(),
                flush=True,
            )
            if level == 3 and samples:
                cost(name, module, src, final, samples)
    subprocess.run(['node', '-e', JS], cwd=folder, check=True, timeout=90)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--samples', type=int, default=0, help='time the backend passes at O3')
    args = parser.parse_args()
    require(0 <= args.samples <= 100, 'expected 0..100 samples')
    with Session(), TemporaryDirectory() as work:
        test(args.source, Path(work), args.samples)


if __name__ == '__main__':
    main()
