"""Build the Lumen modules with the current compiler, without patching its pinned build."""

import json

from bundle import generate
from check import compile_with_proofs
from loopir import POLICIES
from objectinfo import require
from verification.frontend import checked_ir
from verification.lumen import PIN, digest
from verification.lumen.masks import pack

NATIVE = ('aarch64', 'x86_64', 'riscv64')
SETTINGS = (*NATIVE, 'x86_64-avx2', 'x86_64-scalar', 'wasm32', 'wasm32-base')
UNITS = ('raster', 'packet', 'stream', 'lease')


def build(read, folder, target, profile, label, key, reference):
    text = read(f'aid/{key}.aid')
    source = text.encode()
    closed = target != 'wasm32'
    require(digest(source) == reference['source_sha256'], 'source mismatch')
    module, proofs = compile_with_proofs(text, target, loops='auto')
    require([p.summary() for p in proofs] == reference['proofs'], 'changed proof summary')
    kept = tuple(module.exports) if label == 'x86_64-scalar' else ()
    results = {}
    for mode in POLICIES:
        raw = checked_ir(text, module, True, simd=profile, loops=mode)
        need = ('over16', 'fork16', 'diff16') if profile and not kept and mode in ('expand', 'auto') else ()
        files, rep = generate(
            module, source, 3, closed, simd=profile, keep_scalar=kept, require_simd=need, loops=mode
        )
        require(files['raw.ll'] == raw.encode(), 'emitted IR differs from the checked IR')
        require(
            not rep['undefined_symbols'] and rep['proofs'] == reference['proofs'],
            'unexpected code or proof',
        )
        dest = folder / mode / 'artifacts' / label
        dest.mkdir(exist_ok=True, parents=True)
        for suffix in ('o', 'h', 'rs') if closed else ('o',):
            data = files['module.' + suffix]
            (dest / f'{key}.{suffix}').write_bytes(data)
            if closed and suffix != 'o':
                require(data == read(f'artifacts/{label}/{key}.{suffix}', binary=True), 'ABI mismatch')
        if mode == 'expand':
            require(digest(raw.encode()) == reference['ir_sha256'], 'default IR changed')
        decision = rep.get('loops', {})
        simd = rep.get('simd', {}).get('functions', {})
        results[mode] = dict(
            text=sum(s['bytes'] for s in rep['object']['sections'] if s.get('name') == '.text')
            if closed
            else None,
            packed=sorted(k for k, v in simd.items() if v['status'] == 'packed'),
            backedges=[sum(row.values()) for row in decision['backedges'].values()] if decision else None,
            strategies=[row['reason'] for row in decision.get('decisions', [])],
        )
    return results


def matrix(read, folder):
    rows = {}
    wasm = []
    references = {}
    for label in SETTINGS:
        base = json.loads(read(f'artifacts/{label}/checks.json'))
        target = base['target']
        expect = UNITS if label in NATIVE else UNITS[:3] if label == 'wasm32' else UNITS[:1]
        require(base['compiler_revision'] == PIN and tuple(base['modules']) == expect, 'unexpected modules')
        for key, ref in base['modules'].items():
            require(ref['opt'] == 3, 'unexpected optimization level')
            name = label + '/' + key
            references[name] = ref['sha256']
            variants = build(read, folder, target, ref['profile'], label, key, ref)
            rows[name] = variants
            if target == 'wasm32':
                wasm.extend(folder / mode / 'artifacts' / (name + '.o') for mode in variants)
            sizes = [f'{k}={v["text"]}' for k, v in variants.items() if v['text']]
            print('PASS IR and proofs', name, *sizes, flush=True)
    pack(read, folder, wasm)
    for name, variants in rows.items():
        ext = '.wasm' if name.startswith('wasm') else '.o'
        for mode, stats in variants.items():
            data = (folder / mode / 'artifacts' / (name + ext)).read_bytes()
            stats.update(bytes=len(data), sha256=digest(data))
            if mode == 'expand':
                old = read('artifacts/' + name + ext, binary=True)
                require(data == old and digest(old) == references[name], f'default object changed: {name}')
    require(len(rows) == 18 and len(wasm) == 28, 'incomplete matrix')
    print(
        'PASS 18 original binaries byte-for-byte, 126 current objects, binding and proof parity', flush=True
    )
    return rows
