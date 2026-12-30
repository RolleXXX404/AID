"""Verify the runtime pitch of a typed 8x8 transpose before object emission."""

from __future__ import annotations

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from unittest.mock import patch

from aidllvm import TARGETS, emit, emit_bundle, resolve_simd, version
from aidwindow import bindings
from aidwindow.compiler import link_wasm
from aidwindow.lowering import crosscheck
from audit import closed
from objectinfo import inspect_wasm, require
from syntax import AidError
from verification.lumen import digest, output
from verification.lumen.execution import run
from verification.native import native_target
from verification.proof import z3_api
from verification.system_contracts import replay
from .agreement import agree, Rejected
from .compiler import compile_matrix
from .fusion_cross import execute
from .physical import source
from .pitched import Pitched
from .positions import coordinates, geometry


HERE = Path(__file__).parent


def swapped(raw, bits):
    pattern = r'(trunc i64 )(1|8)( to i32)' if bits == 32 else r'((?:lshr|and) i64 )(1|8)(, )'

    def exchange(m):
        return m[1] + str(9 - int(m[2])) + m[3]

    text, amount = re.subn(pattern, exchange, raw)
    require(amount == (2 if bits == 32 else 4), 'unrecognised coordinate pair')
    return text


def controls(item, raw, optimized):
    bits = 32 if item.target == 'wasm32' else 64
    form = item.selected
    width = item.spec.law.views['src'].width
    try:
        agree(source(width).replace('src[i,j]', 'src[j,i]'))
    except AidError as ex:
        require(ex.code == 'M04', 'wrong axis refusal')
    else:
        raise ValueError('transposed input axes accepted')
    swap = swapped(raw, bits)
    bad_opt = emit(swap, item.target, 'ir', form.opt, simd=form.profile).decode()
    extra = (
        f'  %gap = getelementptr i{width}, ptr %p0, i{bits} 8\n'
        f'  %dead = load i{width}, ptr %gap, align {width // 8}\n'
    )
    changes = [
        ('frozen pitch', raw.replace(', %pitch0\n', ', 8\n'), 'M11'),
        ('pitch width', raw.replace(f'i{bits} %pitch0)', f'i{96 - bits} %pitch0)'), 'M11'),
        ('gap before', raw.replace('entry:\n', 'entry:\n' + extra, 1), 'M11'),
        ('gap after', optimized.replace('entry:\n', 'entry:\n' + extra, 1), 'M11'),
        ('coordinate before', swap, 'M12'),
        ('coordinate after', bad_opt, 'M12'),
    ]
    if 'vp.strided.load' in optimized:
        changes.extend(
            [
                ('masked lane', optimized.replace('i1 true', 'i1 false', 1), 'M11'),
                (
                    'byte stride',
                    re.sub(r'(ptr align [48] %[\w.]+, i64 )%[\w.]+,', r'\g<1>%pitch0,', optimized, count=1),
                    'M11',
                ),
            ]
        )
    records = {'axis': dict(code='M04')}
    for key, text, code in changes:
        require(text not in (raw, optimized), f'{key} unchanged')
        try:
            Pitched(item.spec, item.target, form.profile).verify(text)
        except Rejected as ex:
            require(ex.code == code and (code != 'M12' or ex.detail.get('witness')), f'{key}: {ex}')
            records[key] = dict(code=code)
            if code == 'M12':
                # The control exchanges source coordinates (1,0) and (0,1).
                # Materialize its model on an independently laid-out frame.
                witness = ex.detail['witness']
                frame = [0] * 128
                for i in range(64):
                    frame[(2 + i // 8) * 13 + 3 + i % 8] = int(witness[f'src[{i}]'])
                require(
                    'dst[1]' in ex.message and frame[42] != frame[30],
                    'counterexample did not distinguish the two physical coordinates',
                )
                records[key].update(destination=1, pitch=13, expected=str(frame[42]), actual=str(frame[30]))
        else:
            raise ValueError(f'bad physical code accepted: {key}')
    return records


def record(lib, proof, entry):
    replay(lib, proof.script, len(proof.clauses), entry)
    return dict(**proof.summary(), solver_ns=proof.ns)


def build(folder, lib, target, profile, level, width, *, negative=False):
    item = compile_matrix(source(width), target=target, opt=level, profile=profile, strict=True)
    impl = item.selected
    require(not item.rejected and impl.opt == level and impl.profile == profile, 'unexpected fallback')
    symbol = item.spec.law.name
    plan, flat, raw = crosscheck(impl.source, impl.module, [f'{symbol}.src=8x8'], profile)
    require(
        flat == impl.raw and list(plan) == [symbol] and list(plan[symbol]) == [0],
        'the window is not the verified matrix input',
    )
    bits = 32 if target == 'wasm32' else 64
    window = plan[symbol][0]
    info = bindings.describe(impl.module, plan)
    proof = geometry(window, bits)
    verified = {
        'geometry': record(lib, proof, True),
        'coordinates': record(lib, coordinates(window, bits, lib), False),
    }
    require(info[symbol]['params'][0]['max_pitch'] == window.maximum_pitch(bits), 'mismatched ABI pitch')
    ir = raw
    for stage in ('initial', 'optimized'):
        if stage == 'optimized':
            ir = emit(raw, target, 'ir', level, simd=profile).decode()
        interpreter = Pitched(item.spec, target, profile)
        require(window == interpreter.addresses.window, 'axis and window shape mismatch')
        values, addresses = interpreter.verify(ir)
        require(len(values.clauses) == 65 and len(addresses.clauses) == 9, 'incomplete translation proof')
        verified[stage] = dict(
            ir_sha256=digest(ir.encode()),
            laws=record(lib, values, False),
            addresses=record(lib, addresses, True),
            strided_loads=interpreter.gathers,
            strided_lanes=interpreter.lanes,
            projected_words=len(interpreter.addresses.used),
        )
    failures = controls(item, raw, ir) if negative else {}
    # No candidate object is requested until both IR views, the geometry
    # and every duplicate SMT replay are conclusive.
    products = emit_bundle(raw, target, level, simd=profile)
    require(products['ir'] == ir.encode(), 'IR changed during emission')
    reference = emit_bundle(flat, target, level, simd=profile)
    require(reference['ir'] == impl.target_ir.encode(), 'unexpected contiguous reference')
    for prefix, data in [('view', products), ('flat', reference)]:
        obj = data['obj']
        if target != 'wasm32':
            closed(obj, target=target, opt=level)
        else:
            require(
                [v['name'] for v in inspect_wasm(obj, simd=profile)['imports']] == ['__linear_memory'],
                'unexpected Wasm import',
            )
        (folder / f'{prefix}{width}.o').write_bytes(obj)
    if target == 'wasm32':
        (folder / f'view{width}.wasm').write_bytes(link_wasm(products['obj'], info))
        (folder / f'view{width}.cjs').write_text(bindings.js(info), encoding='ascii')
    return info, dict(
        bits=width,
        proofs=verified,
        controls=len(failures),
        rejected=failures,
        object_bytes=len(products['obj']),
        object_sha256=digest(products['obj']),
        reference_bytes=len(reference['obj']),
    )


def safe_host(folder, parameters, target, profile):
    views = ['view32.o', 'view64.o']
    run(
        folder,
        'cc',
        '-std=c11',
        '-O2',
        '-Wall',
        '-Wextra',
        '-Werror',
        '-I.',
        '-no-pie',
        HERE / 'row_pages.c',
        *views,
        '-o',
        'pages',
    )
    run(folder, folder / 'pages')
    (folder / 'bindings.rs').write_text(bindings.rust(parameters, target, profile), encoding='ascii')
    (folder / 'client.rs').write_bytes((HERE / 'row_host.rs').read_bytes())
    args = ['rustc', '--edition=2024', '-O', '-D', 'warnings']
    link = [s for name in views for s in ('-C', f'link-arg={name}')]
    run(folder, *args, 'client.rs', *link, '-o', 'client')
    run(folder, folder / 'client')
    (folder / 'overlap.rs').write_text(
        """mod bindings;
fn main(){
 let mut words=[0u32;64];
 let src=bindings::Window::new(&words,8,8,8,0,0).unwrap();
 bindings::call_from_surface32(src,&mut words);
}""",
        encoding='ascii',
    )
    bad = subprocess.run(
        [*args, '--emit=metadata', '--error-format=json', 'overlap.rs'],
        cwd=folder,
        capture_output=True,
        timeout=60,
    )
    require(bad.returncode and b'E0502' in bad.stderr, 'Rust accepted an overlapping edit')


def trial(lib, target, level, profile, counters):
    with TemporaryDirectory() as name:
        work = Path(name)
        parameters = {}
        cases = []
        for width in (32, 64):
            proc, row = build(
                work, lib, target, profile, level, width, negative=bool(profile and level == 3)
            )
            parameters.update(proc)
            cases.append(row)
        (work / 'surfaces.h').write_text(bindings.unsafe_header(parameters), encoding='ascii')
        for f in ('variable.c', 'surface_cases.inc'):
            (work / f).write_bytes((HERE / f).read_bytes())
        objects = ['view32.o', 'view64.o', 'flat32.o', 'flat64.o']
        env = {'QEMU_CPU': 'rv64,v=true,vlen=128,elen=64,vext_spec=v1.0'} if profile == 'rvv' else {}
        with patch.dict(os.environ, env):
            execute(work, target, objects, driver=work / 'variable.c')
        if target == 'wasm32':
            run(work, 'node', '-e', (HERE / 'row_guest.cjs').read_text('ascii'))
            counters['node'] += 1
        else:
            counters['qemu'] += 1
        if target == native_target():
            safe_host(work, parameters, target, profile)
            counters['native'] += 1
        if profile == 'rvv':
            for length in (256, 512):
                run(
                    work,
                    'qemu-riscv64',
                    '-cpu',
                    f'rv64,v=true,vlen={length},elen=64,vext_spec=v1.0',
                    work / 'cases',
                )
                counters['qemu'] += 1
        print(
            f'PASS {target} O{level} {profile or "scalar"}, two widths, strided lanes '
            f'{[c["proofs"]["optimized"]["strided_lanes"] for c in cases]}',
            flush=True,
        )
        return dict(target=target, opt=level, profile=profile, tests=cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', type=Path, required=True)
    parser.add_argument('--target', choices=TARGETS)
    parser.add_argument('--simd-only', action='store_true')
    args = parser.parse_args()
    output(args.json)
    lib = z3_api()
    totals = Counter()
    rows = []
    for target in [args.target] if args.target else TARGETS:
        jobs = [] if args.simd_only else [(i, None) for i in range(4)]
        jobs.append((3, resolve_simd(target, 'auto')))
        for level, profile in jobs:
            rows.append(trial(lib, target, level, profile, totals))
    size = 2 * len(rows)
    controls_count = sum(t['controls'] for r in rows for t in r['tests'])
    print(
        f'PASS {size} pitched builds, {154 * size} claims and exact replays, {controls_count} negative controls'
    )
    print(
        f'PASS {dict(totals)}, {4096 * sum(totals.values())} legal window calls plus '
        f'{16384 * sum(totals.values())} rejected descriptors'
    )
    with args.json.open('x') as out:
        json.dump(
            dict(llvm=version(), host=native_target(), runs=totals, builds=rows),
            out,
            indent=2,
            sort_keys=True,
        )
        out.write('\n')


if __name__ == '__main__':
    main()
