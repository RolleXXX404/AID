"""Checked, opt-in row-strided loan ABI. No import of saved IR or proof results."""

import json
from pathlib import Path
import platform
import subprocess
from tempfile import TemporaryDirectory

from abi import target_info
from aidllvm import emit_bundle, resolve_simd, version
from audit import closed
from bundle import digest
from check import compile_with_proofs
from objectinfo import inspect_elf, inspect_wasm
from proof_profile import Session
import solver_bridge
from syntax import normalize_source
from verification.frontend import RUST

from . import bindings
from .lowering import crosscheck
from .proof import prove


def link_wasm(obj, procedures):
    with TemporaryDirectory() as name:
        work = Path(name)
        (work / 'module.o').write_bytes(obj)
        result = subprocess.run(
            [
                'wasm-ld',
                '--fatal-warnings',
                '--no-entry',
                '--stack-first',
                '--export-memory',
                '--export=__heap_base',
                *('--export=' + p['symbol'] for p in procedures.values()),
                'module.o',
                '-o',
                'module.wasm',
            ],
            cwd=work,
            capture_output=True,
            timeout=60,
        )
        if result.returncode or result.stderr:
            raise ValueError(f'window link failed: {result.stderr[:512].decode(errors="replace")}')
        return (work / 'module.wasm').read_bytes()


def build(source, requests, *, target='aarch64', opt=2, loops='expand', simd=None):
    """Both frontends must check the complete original input and agree on the new IR."""
    profile = resolve_simd(target, simd)
    text = normalize_source(source.decode('utf-8'))
    with Session() as session:
        module, proofs = compile_with_proofs(text, target, loops=loops)
        module = module.for_build(source)
        plan, raw, ir = crosscheck(text, module, requests, profile)
    files = {'source.aid': source, 'flat.ll': raw.encode(), 'raw.ll': ir.encode()}
    for proof in proofs:
        files[f'proof-{proof.procedure}.smt2'] = proof.query.encode('ascii')
    procedures = bindings.describe(module, plan)
    bits = 32 if target == 'wasm32' else 64
    geometry = {}
    for windows in plan.values():
        for shape in windows.values():
            key = f'address-u{shape.width}-{shape.rows}x{shape.columns}.smt2'
            if key not in geometry:
                script, geometry[key] = prove(shape, bits)
                files[key] = script.encode('ascii')
    products = emit_bundle(ir, target, opt, simd=profile)
    obj = products['obj']
    files.update({'target.ll': products['ir'], 'module.s': products['asm'], 'module.o': obj})
    files['unsafe.h'] = bindings.unsafe_header(procedures).encode('ascii')
    if target == 'wasm32':
        info = inspect_wasm(obj, simd=profile)
        files['module.wasm'] = link_wasm(obj, procedures)
        files['binding.cjs'] = bindings.js(procedures).encode('ascii')
    else:
        closed(obj, target=target, opt=opt)
        info, listing = inspect_elf(obj, target, {}, simd=profile)
        expected = sorted(procedures[n]['symbol'] if n in procedures else n for n in module.exports)
        if sorted(s['name'] for s in info['functions'] if s['global_symbol']) != expected:
            raise ValueError('window ABI disagrees with ELF exports')
        files['disassembly.txt'] = listing.encode()
        files['binding.rs'] = bindings.rust(procedures, target, profile).encode('ascii')
    report = dict(
        format='aid.window.experimental',
        version=1,
        target=target_info(target, simd=profile),
        optimization=opt,
        object=info,
        procedures=procedures,
        pitch_bits=bits,
        pitch_unit='words',
        loops=[f'--loops={loops}'] if type(loops) is str else loops.arguments(),
        tools=dict(
            python=platform.python_version(),
            llvm=version(),
            libz3=solver_bridge.version(),
            rust_frontend_sha256=digest(RUST.read_bytes()),
        ),
        raw_ir_agreement=True,
        address_proofs=geometry,
        contracts=session.report(module, proofs),
        files={k: dict(bytes=len(v), sha256=digest(v)) for k, v in files.items()},
    )
    files['report.json'] = (json.dumps(report, indent=2, sort_keys=True) + '\n').encode()
    files['SHA256SUMS'] = ''.join(
        f'{digest(data)}  {name}\n' for name, data in sorted(files.items())
    ).encode()
    return report, files


def publish(dest, source, requests, **options):
    if dest.exists() or dest.is_symlink():
        raise ValueError('choose a new output directory')
    report, files = build(source, requests, **options)
    dest.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix='.aid-window-', dir=dest.parent) as temp:
        path = Path(temp)
        for key, data in files.items():
            (path / key).write_bytes(data)
        if dest.exists() or dest.is_symlink():
            raise ValueError('output appeared during build')
        path.rename(dest)
    return report
