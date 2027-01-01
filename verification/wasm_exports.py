"""Verify the explicit Wasm host ABI, linked calls and generated JS/TS bindings."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from bundle import build
from check import compile_source
from objectinfo import inspect_wasm, require
from verification.frontend import ROOT, checked_ir

SAMPLE = """record Sample { tag:u64; level:f32; }
fn inc(n:u64)->u64 = n+%1;
proc mark(n:u64, v:float, dst:edit Sample)->double uses[fp,write(dst)] {
    dst.tag=n;
    dst.level=v;
    return double(v);
}
proc tick(n:u64)->u64 uses[]{return inc(n);}
proc accepts(enabled:bool, n:u32)->bool uses[]{return enabled && n!=0;}
proc local_only(x:u32)->u32 uses[]{return x;}
"""
CLIENT = r"""
import {abi, instantiate} from './module.mjs';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
const bytes=readFileSync('module.wasm');
assert(WebAssembly.validate(bytes));
assert.equal(createHash('sha256').update(bytes).digest('hex'),abi.sha256);
const code=new WebAssembly.Module(bytes);
assert.deepEqual(WebAssembly.Module.imports(code),[{module:'env',name:'__linear_memory',kind:'memory'}]);
assert.deepEqual(WebAssembly.Module.exports(code).map(x=>x.name).sort(),['accepts','mark','tick']);
const memory=new WebAssembly.Memory({initial:1});
assert.throws(()=>instantiate(code,undefined),WebAssembly.LinkError);
assert.throws(()=>instantiate(code,new WebAssembly.Memory({initial:1,maximum:1,shared:true})),WebAssembly.LinkError);
const api=instantiate(code,memory);
assert.equal(api.local_only,undefined);
const accepts=abi.exports.find(e=>e.name==='accepts');
assert.equal(accepts.arguments[0].type,'bool');
assert.equal(accepts.returns.type,'bool');
assert.equal(api.accepts(1,0xffffffff),1);
assert.equal(api.accepts(1,0),0);
assert.equal(api.accepts(0,7),0);
assert.equal(api.tick(0xffffffffffffffffn),0n);
assert.equal(api.tick(0x7fffffffffffffffn),-0x8000000000000000n);
assert.throws(()=>api.tick(1),TypeError);
const rec=abi.records.find(r=>r.name==='Sample');
const bound=abi.exports.find(e=>e.name==='mark').arguments[2];
assert.equal(rec.bytes,bound.bytes);
assert.equal(rec.alignment,bound.alignment);
const field=name=>rec.fields.find(f=>f.name===name).offset;
const data=new DataView(memory.buffer);
const ptr=8*rec.alignment;
new Uint8Array(memory.buffer).fill(0xa5);
assert(Object.is(api.mark(0xefffffffffffffffn,-0,ptr),-0));
assert.equal(data.getBigUint64(ptr+field('tag'),true),0xefffffffffffffffn);
assert.equal(data.getUint32(ptr+field('level'),true),0x80000000);
assert.equal(api.mark(11n,1.25,ptr),1.25);
assert.equal(data.getFloat32(ptr+field('level'),true),1.25);
assert(new Uint8Array(memory.buffer,0,ptr).every(x=>x===0xa5));
assert(new Uint8Array(memory.buffer,ptr+rec.bytes).every(x=>x===0xa5));
"""
TYPES = """import {abi, instantiate} from './module.mjs'
declare const code: WebAssembly.Module
declare const memory: WebAssembly.Memory
const api=instantiate(code,memory)
const value:number=api.mark(22n,0.5,abi.records[0].alignment)
const t:bigint=api.tick(0n)
const active:0 | 1=api.accepts(1,42)
const forwarded:0 | 1=api.accepts(active,0)
// @ts-expect-error a raw flag has two representations
api.accepts(2,42)
// @ts-expect-error the raw Wasm export accepts a number
api.accepts(true,42)
// @ts-expect-error i64 is BigInt
api.tick(1)
// @ts-expect-error wrong pointer representation
api.mark(5n,1.25,0n)
// @ts-expect-error omitted from the export list
api.local_only(1)
"""


def command(folder, *argv, fail=False):
    p = subprocess.run(argv, cwd=folder, timeout=100, capture_output=True)
    require(
        (p.returncode != 0) == fail,
        f'{argv[0]} returned {p.returncode}: {p.stderr[:380]!r} {p.stdout[:250]!r}',
    )


def verify(root, rust, tsc):
    module = compile_source(SAMPLE, 'wasm32')
    ir = checked_ir(SAMPLE, module, rust)
    for level in range(4):
        folder = root / str(level)
        report = build(module, SAMPLE.encode(), folder, level, False, wasm_export=('tick', 'mark', 'accepts'))
        raw = (folder / 'raw.ll').read_bytes()
        require(ir.encode() == raw and b'wasm-export-name' not in raw, 'front end IR changed')
        obj = (folder / 'module.o').read_bytes()
        wasm = (folder / 'module.wasm').read_bytes()
        require(
            not any(s.get('name', '').startswith('reloc.') for s in inspect_wasm(wasm)['sections']),
            'executable still has pending relocations',
        )
        if level == 0:
            require(report['wasm']['resolved_calls'] and wasm != obj, 'missing unoptimized call control')
        elif level == 3:
            require(not report['wasm']['resolved_calls'] and wasm == obj, 'direct export was changed')
        command(folder, 'sha256sum', '--quiet', '-c', 'SHA256SUMS')
        command(folder, 'node', '--input-type=module', '-e', CLIENT)
        print(
            f'PASS Wasm O{level} {len(wasm)} bytes {report["wasm"]["resolved_calls"]} calls linked, '
            f'ABI, memory guards, bool, FP and i64 {sha256(wasm).hexdigest()}',
            flush=True,
        )
    if tsc:
        (folder / 'client.mts').write_text(TYPES)
        command(
            folder, tsc, '--strict', '--target', 'ES2022', '--module', 'nodenext', '--noEmit', 'client.mts'
        )
        print('PASS TypeScript client, correct calls and five negative type checks', flush=True)

    src = root / 'host.aid'
    src.write_text(SAMPLE)
    tool = (sys.executable, '-B', ROOT / 'aidc.py')
    for args in (
        ['build', src, '--wasm-export', 'mark'],
        ['obj', src, '--target', 'wasm32', '--wasm-export', 'mark'],
        ['build', src, '--target', 'wasm32', '--wasm-export', 'inc'],
        ['build', src, '--target', 'wasm32', '--wasm-export', 'tick', '--wasm-export', 'tick'],
        ['build', src, '--also-target', 'wasm32', '--wasm-export', 'unknown'],
    ):
        command(root, *tool, *args, '-o', 'bad', fail=True)
        require(not (root / 'bad').exists(), 'failure left partial output')
    command(
        root,
        *tool,
        'build',
        src,
        '--target',
        'aarch64',
        '--also-target',
        'wasm32',
        '--wasm-export',
        'tick',
        '-o',
        'multi',
    )
    require(not (root / 'multi/aarch64/module.wasm').exists(), 'an ELF target received a Wasm artifact')
    meta = json.loads((root / 'multi/wasm32/report.json').read_text())
    require(
        [d['name'] for d in meta['wasm']['exports']] == ['tick'], 'Wasm selection changed across targets'
    )
    command(root / 'multi', 'sha256sum', '--quiet', '-c', 'SHA256SUMS')
    print('PASS multi-target selection, five CLI refusals without partial publication', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    parser.add_argument('--typescript', action='store_true', help='check declarations with tsc on PATH')
    args = parser.parse_args()
    tsc = shutil.which('tsc') if args.typescript else None
    require(not args.typescript or tsc, 'missing TypeScript compiler')
    with TemporaryDirectory() as work:
        verify(Path(work), args.rust, tsc)


if __name__ == '__main__':
    main()
