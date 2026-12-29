"""Run independent short reductions on Wasm against the AID interpreter."""

import argparse
import json
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory

from bundle import generate
from check import compile_source
from model import run
from objectinfo import require
from verification.frontend import checked_ir

JS = """
const fs = require('node:fs'), assert = require('node:assert/strict');
const mod = new WebAssembly.Module(fs.readFileSync('masks.wasm'));
const api = new WebAssembly.Instance(mod).exports;
const {rows, expected} = JSON.parse(fs.readFileSync(0,'utf8'));
const m = new Uint32Array(api.memory.buffer);
for(let i=0;i<rows.length;i++){
    const [a,b,c] = rows[i];
    const left = m.length - 16 - i % 4;
    const right = left - 32;
    m.set(a,left);
    m.set(b,right);
    for(const [name, values] of Object.entries(expected)){
        assert.equal(api[name](4*left,4*right,c) >>> 0, values[i], name+' case '+i);
    }
    assert.deepEqual([...m.subarray(left,left+16)],a);
    assert.deepEqual([...m.subarray(right,right+16)],b);
}
"""


def shapes():
    for n in (4, 8, 11, 12, 13, 15, 16):
        for op in '|&^':
            for value in ('a[i]', 'a[i]^s', 'a[i]^b[i]'):
                yield 0, n, f'x {op}= {value};', n in (12, 16) and 'b[' not in value
    for op in '|&^':
        yield 4, 16, f'x {op}=a[i]^s;', True
        yield 0, 16, f'x {op}=a[i]; y&=a[i];', True
        yield 0, 8, f'x {op}=a[i]^s; y^=a[i+8]^s;', True
        yield 0, 8, f'x {op}=a[i]^s; y^=a[i+7]^s;', False
        yield 0, 8, f'x {op}=a[i]; y&=b[i+8];', False
    yield 0, 16, 'x |= a[0];', False
    yield 0, 16, 'x ^= a[i]; x |= a[i];', False
    yield 0, 16, 'if a[i]==s {return x;} x|=a[i];', False
    yield 0, 16, 'x ^= a[i] ^ y; y |= a[i];', False


def suite():
    procs = []
    selected = set()
    for i, (start, stop, body, match) in enumerate(shapes()):
        name = f'fold{i}'
        if match:
            selected.add(name)
        procs.append(f"""proc {name}(a:loan view<u32,16>,b:loan view<u32,16>,s:u32)
            ->u32 uses[read(a),read(b)]{{
                let mut x:u32=0x5a5a1234; let mut y:u32=0xfedcba98;
                for i in {start}..{stop} {{ {body} }}
                return x ^ y;
            }}""")
    return '\n'.join(procs), selected


def oracle(mod):
    rng = Random(53)
    rows = []
    for i in range(128):
        k = rng.getrandbits(32)
        a, b = ([rng.getrandbits(32) for _ in range(16)] for _ in range(2))
        if i < 64:
            a = [k] * 16
            a[i % 16] ^= 1 << (i % 32)
            if i >= 32:
                b = list(a)
        rows.append([a, b, k])
    values = {name: [run(mod, name, args)['result'] for args in rows] for name in mod.exports}
    return json.dumps(dict(rows=rows, expected=values)).encode('ascii'), len(values) * len(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    args = parser.parse_args()
    text, selected = suite()
    mod = compile_source(text, 'wasm32', loops='auto')
    data, count = oracle(mod)
    print(
        f'{len(mod.exports)} masks, {len(selected)} vector follow-ups, {count} interpreter results',
        flush=True,
    )
    total = 0
    with TemporaryDirectory(prefix='aid-wasm-mask-') as tmp:
        folder = Path(tmp)
        for mode, levels in [('auto', range(4)), ('keep', (3,)), ('expand', (2, 3))]:
            raw = checked_ir(text, mod, args.rust, simd='simd128', loops=mode)
            for level in levels:
                files, info = generate(mod, text.encode(), level, False, loops=mode, simd='simd128')
                require(raw.encode() == files['raw.ll'], 'different IR')
                decisions = info.get('loops', {}).get('decisions', [])
                chosen = {r['symbol'] for r in decisions if r['reason'] == 'vector-reduction'}
                require(chosen == (selected if mode == 'auto' else set()), 'wrong follow-up selection')
                (folder / 'masks.o').write_bytes(files['module.o'])
                subprocess.run(
                    [
                        'wasm-ld',
                        '--no-entry',
                        '--export-all',
                        '--export-memory',
                        'masks.o',
                        '-o',
                        'masks.wasm',
                    ],
                    cwd=tmp,
                    check=True,
                    timeout=60,
                )
                subprocess.run(['node', '-e', JS], cwd=tmp, input=data, check=True, timeout=60)
                packed = sum(r['status'] == 'packed' for r in info['simd']['functions'].values())
                print(f'PASS Wasm SIMD128 {mode} O{level} packed={packed}, comparisons={count}', flush=True)
                total += count
    print('PASS interpreter comparisons', total)
    print('exit 0')


if __name__ == '__main__':
    main()
