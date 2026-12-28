#!/usr/bin/env python3
"""Exhaustive small record layouts plus the 32/64-field mask boundaries.

This standalone check compares an independent ctypes calculation, generated
C11 and Rust layout assertions and checked IR for a typed record transfer.
"""

from __future__ import annotations

import argparse
from collections import Counter
import ctypes
from itertools import product
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from abi import interface
from check import compile_source
from model import run
from syntax import AidError
from verification.proof import require
from verification.rust_frontend import Corpus, OUT

HEADER = """enum Small:u32{Low=0;High=0xffff_ffff;}
enum Large:u64{Low=0;High=0xffff_ffff_ffff_ffff;}
error Result:u64{Ok=0xffff_ffff_ffff_ffff;Refused=0;}
"""
MAX = (1 << 64) - 1


def layouts():
    for k in range(1, 9):
        yield from product((32, 64), repeat=k)
    for k in (31, 32, 33, 63, 64):
        for first, second in product((32, 64), repeat=2):
            yield tuple(first if i % 2 == 0 else second for i in range(k))


def field_type(index, width):
    if index % 3:
        return f'u{width}'
    return 'Small' if width == 32 else 'Large'


def declaration(name, widths):
    body = ''.join(f'f{i}:{field_type(i, w)};' for i, w in enumerate(widths))
    return f'record {name}{{{body}}}\n'


def program(name, widths):
    count = len(widths)
    assignments = [f'stage dst.f{i}=src.f{i};' for i in range(count)]
    prefix = (
        HEADER
        + declaration(name, widths)
        + f'proc copy_record(src:receipt<{name}>,dst:slot<{name}>)->Result '
        'uses[consume(src) on Result.Ok,read(src),publish(dst) on Result.Ok] '
        'ordered [dst,src]{'
    )
    end = 'finish [publish dst,consume src]->Result.Ok;}'
    # Reverse the staging order; the read order is observable and emission
    # must still initialize each physical member and gap before release.
    text = prefix + ''.join(reversed(assignments)) + end
    yield text, 'OK'
    last = count - 1
    ty = field_type(last, widths[last])
    alt = '0' if ty.startswith('u') else ty + '.Low'
    yield text.replace(assignments[last], ''), 'E32'
    yield text.replace(f'src.f{last};', alt + ';'), 'E38'
    yield text.replace(assignments[last], assignments[last] * 2), 'E35'
    yield text.replace('src.f0;', '0;'), 'E55'


def check_layout(module, name, widths):
    record = module.records[name]
    members = [(f'f{i}', ctypes.c_uint64 if w == 64 else ctypes.c_uint32) for i, w in enumerate(widths)]
    host = type(name, (ctypes.Structure,), {'_fields_': members})
    require(
        (record.size, record.alignment) == (ctypes.sizeof(host), ctypes.alignment(host)),
        f'{name}: sizeof/align',
    )
    gaps = set(range(record.size))
    for member, (key, base) in zip(record.fields, members, strict=True):
        field = getattr(host, key)
        require(
            (member.name.s, member.offset, member.width) == (key, field.offset, 8 * ctypes.sizeof(base)),
            f'{name}.{key}: offset/width',
        )
        gaps.difference_update(range(field.offset, field.offset + ctypes.sizeof(base)))
    require(gaps == {i for start in record.padding for i in range(start, start + 4)}, f'{name}: padding')
    row = {f'f{i}': (1 << w) - 1 if i % 3 == 0 else i for i, w in enumerate(widths)}
    args = [dict(row=row, head=0xFFFF_FFFF, next=0), dict(row=dict.fromkeys(row, 0), tail=9, next=10)]
    after = run(module, 'copy_record', args)
    expected = [['read', 'src', k] for k in reversed(row)] + [['write', 'dst', k] for k in row]
    expected += [['release', 'dst', 10], ['release', 'src', 0]]
    require(
        after['events'] == expected
        and after['slots']['dst']['row'] == row
        and after['result'] == MAX
        and after['variant'] == 'Result.Ok',
        f'{name}: transfer',
    )
    return len(gaps)


def check_callers(source, *, rust, cross):
    module = compile_source(source)
    with tempfile.TemporaryDirectory(prefix='aid-layout-') as tmp:
        folder = Path(tmp)
        header = folder / 'layout.h'
        header.write_text(interface(module, 'c'), encoding='ascii')
        c = folder / 'client.c'
        c.write_text(
            '#include "layout.h"\n'
            'int accepts_extremes(void) {\n'
            '  return Aid_valid_Small(UINT32_MAX) && Aid_valid_Large(UINT64_MAX)\n'
            '         && Aid_valid_Result(UINT64_MAX);\n'
            '}\n',
            encoding='ascii',
        )
        cmd = ['-std=c11', '-Wall', '-Wextra', '-Werror', '-fsyntax-only', c]
        subprocess.run(['cc', *cmd], check=True, timeout=60)
        print('PASS host C11 structure assertions', flush=True)
        if cross:
            clang = shutil.which('clang-19') or shutil.which('clang')
            require(clang, 'install Clang before --cross')
            for target in ('aarch64', 'riscv64', 'x86_64'):
                header.write_text(interface(compile_source(source, target), 'c'), encoding='ascii')
                subprocess.run(
                    [clang, f'--target={target}-linux-gnu', '-ffreestanding', *cmd], check=True, timeout=60
                )
                print(f'PASS {target} C11 structure assertions', flush=True)
        if rust:
            rs = folder / 'layout.rs'
            rs.write_text(interface(module, 'rust'), encoding='ascii')
            subprocess.run(
                [
                    'rustc',
                    '--crate-type=lib',
                    '--edition=2024',
                    '--emit=metadata',
                    '-Dwarnings',
                    rs,
                    '-o',
                    folder / 'layout.rmeta',
                ],
                check=True,
                timeout=120,
            )
            print('PASS host Rust repr(C) offset_of, size_of and align_of', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        '--rust', action='store_true', help='also run both prebuilt corpus readers and rustc'
    )
    parser.add_argument('--cross', action='store_true', help='use Clang on all three ELF profiles')
    args = parser.parse_args()
    corpus = Corpus()
    totals = Counter()
    declarations = [HEADER]
    for i, widths in enumerate(layouts()):
        name = f'Layout{i}'
        declarations.append(declaration(name, widths))
        for src, expected in program(name, widths):
            try:
                module = corpus.record(src)
            except AidError as err:
                require(expected == err.code, f'{name}: expected {expected}, got {err.code}')
            else:
                require(expected == 'OK', f'{name}: missed {expected}')
                totals['layouts'] += 1
                totals['fields'] += len(widths)
                totals['padding_bytes'] += check_layout(module, name, widths)
    require(totals['layouts'] == 530 and len(corpus.cases) == 2650, 'incomplete layout corpus')
    print(f'PASS layouts {dict(totals)} checks {dict(corpus.codes)}', flush=True)
    if args.rust:
        for profile in ('debug', 'release'):
            corpus.compare(OUT / profile / 'examples/check_corpus')
    declarations.append('proc marker()->u32 uses[]{return 0;}')
    check_callers(''.join(declarations), rust=args.rust, cross=args.cross)


if __name__ == '__main__':
    main()
