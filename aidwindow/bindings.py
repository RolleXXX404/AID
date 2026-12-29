"""Checked Rust and JavaScript callers for a separate, explicit unsafe ABI."""

import json
from pathlib import Path

HERE = Path(__file__).parent


def describe(module, plan):
    rows = {}
    for key, shapes in plan.items():
        proc = module.exports[key]
        params = []
        for i, (name, ty) in enumerate(proc.params):
            item = dict(name=name.s, kind=ty.kind, bits=ty.width, count=ty.size, edit=ty.writable)
            if i in shapes:
                shape = shapes[i]
                item.update(
                    rows=shape.rows,
                    columns=shape.columns,
                    max_pitch=shape.maximum_pitch(32 if module.target == 'wasm32' else 64),
                )
            params.append(item)
        rows[key] = dict(
            symbol='aid_window_' + key,
            params=params,
            status=proc.result,
            pitch_order=[proc.params[i][0].s for i in shapes],
        )
    return rows


def js(procedures):
    lib = (HERE / 'memory.cjs').read_text('ascii')
    # JSON.parse does not reinterpret a key as an object-literal prototype.
    data = json.dumps(procedures, sort_keys=True, separators=(',', ':'))
    return lib + '\nmodule.exports = instance => bind(instance, JSON.parse(' + json.dumps(data) + '));\n'


def rust(procedures, target, profile):
    cfg = [
        f'target_arch="{target}"',
        'target_os="linux"',
        'target_pointer_width="64"',
        'target_endian="little"',
    ]
    if profile:
        feature = {'neon': 'neon', 'rvv': 'v', 'sse2': 'sse2', 'avx2': 'avx2'}[profile]
        cfg.append(f'target_feature="{feature}"')
    lines = [
        '// Generated from checked signatures. Keep the module boundary intact.',
        f'#[cfg(not(all({", ".join(cfg)})))]',
        'compile_error!("target ABI or window CPU profile mismatch");',
        '#[allow(non_snake_case)]',
        'mod checked {',
        (HERE / 'surface.rs').read_text('ascii'),
    ]
    for key, proc in procedures.items():
        raw, public, call, pitches = [], [], [], []
        for i, ty in enumerate(proc['params']):
            p = f'p{i}'
            t = f'u{ty["bits"]}'
            if ty['kind'] == 'int':
                raw.append(f'{p}: {t}')
                public.append(f'{p}: {t}')
                call.append(p)
                continue
            edit = ty['edit']
            raw.append(f'{p}: *{"mut" if edit else "const"} {t}')
            if 'rows' in ty:
                public.append(f"{p}: Window<'_,{t},{ty['rows']},{ty['columns']}>")
                call.append(f'{p}.base.as_ptr()')
                pitches.append(p)
            else:
                public.append(f'{p}: &{"mut " if edit else ""}[{t};{ty["count"]}]')
                call.append(f'{p}.as_{"mut_" if edit else ""}ptr()')
        raw.extend(f'stride{p}: usize' for p in pitches)
        call.extend(f'{p}.pitch' for p in pitches)
        lines.extend(
            [
                'unsafe extern "C" {',
                f'    #[link_name="{proc["symbol"]}"]',
                f'    fn raw_{key}({", ".join(raw)}) -> u{proc["status"]};',
                '}',
                f'pub fn call_{key}({", ".join(public)}) -> u{proc["status"]} {{',
                '    // SAFETY: every Window was checked at construction. Rust references',
                '    // establish accessible lengths, lifetimes and exclusive destinations.',
                f'    unsafe {{ raw_{key}({", ".join(call)}) }}',
                '}',
            ]
        )
    return '\n'.join([*lines, '}', 'pub use self::checked::*;', ''])


def unsafe_header(procedures):
    lines = [
        '#pragma once',
        '#include <stddef.h>',
        '#include <stdint.h>',
        '/* UNSAFE: pass validated top-left pointers, then matching pitches in words.',
        '   All input spans must be initialized and stable for the entire call.',
        '   Every writable span must be exclusive. See report.json for dimensions. */',
    ]
    for proc in procedures.values():
        params = []
        for i, ty in enumerate(proc['params']):
            c = f'uint{ty["bits"]}_t'
            if ty['kind'] == 'view':
                c = ('' if ty['edit'] else 'const ') + c + ' *'
            params.append(f'{c} p{i}')
            if 'rows' in ty:
                lines.append(
                    f'/* p{i}: {ty["rows"]} x {ty["columns"]}, pitch {ty["columns"]}..{ty["max_pitch"]} */'
                )
        for i, ty in enumerate(proc['params']):
            if 'rows' in ty:
                params.append(f'size_t pitch{i}')
        lines.append(f'extern uint{proc["status"]}_t {proc["symbol"]}({", ".join(params)});')
    return '\n'.join(lines) + '\n'
