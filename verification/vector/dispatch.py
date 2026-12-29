"""Local paired comparison using a digest-pinned AID-vs-Rust C runner.

Run as python3 -B -m verification.vector.dispatch. Only the three checked
source files are consumed. Builds and executables stay in a private directory.
"""

import argparse
import csv
from hashlib import sha256
from io import StringIO
import json
from math import ceil
import os
from pathlib import Path
import platform
import re
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

from aidllvm import emit_bundle, resolve_simd, version
from audit import closed
from bundle import generate
from check import compile_source
from objectinfo import elf_sections, functions, inspect_elf, require
from simd import machine_evidence
from verification.frontend import checked_ir
from verification.native import native_target
from verification.proof_cases import reader
from verification.vector.linked import check_link

MANIFEST = 'd382ca76fda95f0a3a3968e680c5c345a01eb9dac6d8c1521c4842ff010193eb'
FILES = ('dispatch.aid', 'dispatch.rs', 'runner.c')
OPERATIONS = ('pick', 'deliver', 'pipeline')


def read_case(root):
    read = reader(root, MANIFEST)
    return {f: read('src/' + f, binary=True) for f in FILES}


def sha(data):
    return sha256(data).hexdigest()


def code(data, target):
    sections = elf_sections(data, target)
    return {
        name: dict(bytes=len(blob), offset=offset, sha256=sha(blob))
        for name, binding, _, offset, blob in functions(data, sections)
        if binding
    }


def object_info(data, target, profile):
    closed(data)
    sections = elf_sections(data, target)
    decoded = {}

    def observe(name, assembly):
        decoded[name] = machine_evidence(target, assembly)

    inspect_elf(data, target, {}, simd=profile, inspect_code=observe)
    return dict(
        sha256=sha(data),
        bytes=len(data),
        functions=code(data, target),
        machine=decoded,
        rodata=sum(s.size for s in sections if s.name.startswith('.rodata')),
    )


def compile_aid(src, target, opt, profile):
    text = src.decode()
    m = compile_source(text, target)
    raw = checked_ir(text, m, True, simd=profile)
    files, info = generate(m, src, opt, True, simd=profile, require_simd=['aid_pick'] if profile else [])
    require(files['raw.ll'] == raw.encode(), 'inconsistent raw IR')
    [proof] = info['proofs']
    require(
        (proof['procedure'], proof['status'], proof['conditions']) == ('aid_deliver', 'proved', 12),
        'delivery contract changed',
    )
    stripped, n = re.subn(r'ensures\s*\[.*?\](?=\s*\{)', '', text, flags=re.S)
    require(n == 1, 'unexpected contract layout')
    plain = checked_ir(stripped, compile_source(stripped, target), True, simd=profile)
    require(raw == plain, 'contract changed raw IR')
    other = emit_bundle(plain, target, opt, simd=profile)
    for kind, name in [('ir', 'target.ll'), ('obj', 'module.o'), ('asm', 'module.s')]:
        require(other[kind] == files[name], f'contract changed {name}')
    ir = files['target.ll'].decode()
    require(
        ir.count('load volatile i64') == 4
        and ir.count('store atomic i32') == 2
        and ir.index('ptr %p1tail release') < ir.index('ptr %p0head release'),
        'expected four volatile reads and two ordered releases',
    )
    data = files['module.o']
    meta = object_info(data, target, profile)
    meta.update(proof=proof, identical_without_ensures=True, frontends_equal=True)
    if profile:
        rows = info['simd']['functions']
        require(rows['aid_deliver']['status'] == 'protected', 'unprotected delivery code')
        meta['simd'] = rows
    return files, meta


def scalar_control(work, src, target, opt, reference):
    # The measured runner expects a second pair of names. Split functions
    # only to align both entries. Compare each symbol with the unsplit build.
    cut = src.index(b'proc aid_deliver')
    objects = []
    for part, name in zip((src[:cut], src[cut:]), ('pick', 'deliver')):
        text = part.decode()
        raw = checked_ir(text, compile_source(text, target), True)
        data = emit_bundle(raw, target, opt)['obj']
        symbol = 'aid_' + name
        expected = reference['functions'][symbol]
        require(code(data, target)[symbol]['sha256'] == expected['sha256'], 'split changed ' + symbol)
        sections = elf_sections(data, target)
        require(
            not any(s.size and s.kind in (4, 9) and sections[s.info].flags & 4 for s in sections),
            'unexpected scalar code relocation',
        )
        old = work / 'unsplit.o'
        old.write_bytes(data)
        dest = work / (name + '.o')
        subprocess.run(
            [
                'objcopy',
                '--redefine-sym',
                symbol + '=rust_' + name,
                '--rename-section',
                '.text=.text.rust_' + name,
                old,
                dest,
            ],
            check=True,
            timeout=30,
        )
        require(
            code(dest.read_bytes(), target)['rust_' + name]['sha256'] == expected['sha256'],
            'relabeling changed ' + symbol,
        )
        objects.append(dest)
    return objects


def rust_flags(target, opt, profile):
    options = [
        '--edition=2021',
        '--crate-type=lib',
        '--target',
        target + '-unknown-linux-gnu',
        '-C',
        f'opt-level={opt}',
        '-C',
        'codegen-units=1',
        '-C',
        'panic=abort',
        '-C',
        'overflow-checks=no',
        '-C',
        'lto=off',
        '-C',
        'relocation-model=' + ('pic' if target == 'x86_64' else 'static'),
    ]
    if profile == 'avx2':
        options += ['-C', 'target-feature=+avx2']
    return options


def link(work, objects, layout, target, offset):
    bias = 32 * layout
    placement = [
        f'. = ALIGN(128) + {bias}; aid.o(.text .text.*)',
        f'. = ALIGN(128) + {bias}; *(.text.rust_pick) . = ALIGN(64) + {(bias + offset) % 64}; *(.text.rust_deliver)',
    ]
    if layout:
        placement.reverse()
    script = 'SECTIONS { .dispatch ALIGN(128) : {\n' + '\n'.join(placement) + '\n} } INSERT BEFORE .text;\n'
    (work / 'test.ld').write_text(script)
    binary = work / 'compare'
    subprocess.run(
        [
            'gcc',
            '-fno-lto',
            '-no-pie',
            'runner.o',
            *[p.name for p in objects],
            '-Wl,--no-relax,-T,test.ld,-z,noexecstack',
            '-o',
            binary,
        ],
        cwd=work,
        check=True,
        timeout=30,
    )
    symbols = check_link(binary, objects, target)
    for suffix in ('pick', 'deliver'):
        a, b = [symbols[prefix + '_' + suffix]['address'] for prefix in ('aid', 'rust')]
        require(a % 64 == b % 64 and (a < b) == (layout == 0), 'unbalanced function placement')
        if suffix == 'pick':
            require(a % 128 == b % 128 == bias, 'wrong pick alignment')
    return binary, symbols


def stats(values):
    return dict(median=median(values), p95=sorted(values)[ceil(0.95 * len(values)) - 1])


def summarize(rows, pairs, scale):
    result = {}
    require(len(rows) == 12 * pairs, 'unexpected measurement count')
    for workload in ('dense', 'mixed'):
        for op in OPERATIONS:
            group = [r for r in rows if (r['workload'], r['operation']) == (workload, op)]
            key = workload + '_' + op
            checks = {(r['sum'], r['fingerprint']) for r in group}
            require(len(checks) == 1, 'checksum or fingerprint changed')
            calls = scale * 4096 * (128 if op == 'deliver' else 16)
            require(len(group) == 2 * pairs and all(int(r['calls']) == calls for r in group), 'bad calls')

            def sample(batch):
                aid, ref = ([int(r[name + '_ns']) / calls for r in batch] for name in ('aid', 'rust'))
                require(min(aid + ref) > 0, 'nonpositive elapsed time')
                ratios = [b / a for a, b in zip(aid, ref, strict=True)]
                return dict(
                    aid_ns=stats(aid),
                    reference_ns=stats(ref),
                    reference_over_aid=stats(ratios),
                    aid_wins=sum(r > 1 for r in ratios),
                    reference_wins=sum(r < 1 for r in ratios),
                    pairs=len(aid),
                    calls_per_pair=calls,
                )

            layouts = []
            for layout in ('0', '1'):
                selected = [r for r in group if r['layout'] == layout]
                require(
                    sorted(int(r['pair']) for r in selected) == list(range(pairs))
                    and all(
                        sum(r['first'] == name for r in selected) == pairs // 2 for name in ('aid', 'rust')
                    ),
                    'missing or unbalanced blocks',
                )
                layouts.append(sample(selected))

            def wins(side):
                return all(
                    r[side + '_wins'] * 4 >= pairs * 3
                    and (
                        r['reference_over_aid']['median'] >= 1.05
                        if side == 'aid'
                        else r['reference_over_aid']['median'] <= 1 / 1.05
                    )
                    for r in layouts
                )

            winner = 'aid' if wins('aid') else 'reference' if wins('reference') else 'unclear'
            result[key] = dict(**sample(group), winner=winner, layouts=layouts, checksum=next(iter(checks)))
    return result


def measure(work, src, target, profile, opt, args):
    fast, selected = compile_aid(src, target, opt, profile)
    base, original = compile_aid(src, target, opt, None)
    require(fast['module.h'] == base['module.h'], 'ABI changed in SIMD profile')
    (work / 'aid.o').write_bytes(fast['module.o'])
    (work / 'aid.h').write_bytes(fast['module.h'])
    subprocess.run(
        [
            'gcc',
            '-O3',
            '-Wall',
            '-Wextra',
            '-Werror',
            '-std=c11',
            '-fno-lto',
            '-c',
            'runner.c',
            '-o',
            'runner.o',
        ],
        check=True,
        cwd=work,
        timeout=60,
    )
    flags = rust_flags(target, opt, profile)
    subprocess.run(['rustc', 'dispatch.rs', *flags, '--emit=obj=rust.o'], cwd=work, check=True, timeout=60)
    rust = object_info((work / 'rust.o').read_bytes(), target, profile)
    scalar = scalar_control(work, src, target, opt, original)
    info = dict(aid=selected, aid_default=original, rust=rust, rust_flags=flags, comparisons={})
    offset = selected['functions']['aid_deliver']['offset']
    for label, ref in (('rust', [work / 'rust.o']), ('aid_default', scalar)):
        rows, layouts = [], []
        for layout in (0, 1):
            binary, symbols = link(work, [work / 'aid.o', *ref], layout, target, offset)
            proc = subprocess.run(
                [binary, str(args.pairs), str(layout), str(args.scale)],
                text=True,
                capture_output=True,
                timeout=600,
                check=True,
                cwd=work,
            )
            diagnostics = proc.stderr.splitlines()
            require(
                diagnostics[0].startswith(f'CPU={args.cpu} ')
                and 'boundaries=1920 random=200000 total=201920 checks=PASS' in diagnostics,
                'missing checks or unexpected CPU',
            )
            layouts.append(dict(symbols=symbols, diagnostics=diagnostics))
            rows.extend(csv.DictReader(StringIO(proc.stdout)))
            file = args.out / f'O{opt}-{label}-{layout}.csv'
            file.write_text(proc.stdout, encoding='ascii')
        report = summarize(rows, args.pairs, args.scale)
        for group, record in report.items():
            a, b = record['aid_ns']['median'], record['reference_ns']['median']
            print(
                f'O{opt} {label:11} {group:16} {a:7.3f} {b:7.3f} ns, '
                f'{record["reference_over_aid"]["median"]:.3f}x {record["winner"]}',
                flush=True,
            )
        info['comparisons'][label] = dict(layouts=layouts, runtime=report)
    for name, row in info['comparisons']['rust']['runtime'].items():
        require(
            row['checksum'] == info['comparisons']['aid_default']['runtime'][name]['checksum'],
            'reference checksums disagree',
        )
    return info


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case', type=Path)
    parser.add_argument('--cpu', type=int, required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--profile', default='auto', choices=['auto', 'neon', 'sse2', 'avx2'])
    parser.add_argument('--pairs', type=int, default=32)
    parser.add_argument('--scale', type=int, default=8)
    args = parser.parse_args()
    require(
        2 <= args.pairs <= 1000 and not args.pairs % 2 and 1 <= args.scale <= 64, 'invalid pairs or scale'
    )
    target = native_target()
    profile = resolve_simd(target, args.profile)
    if profile == 'avx2':
        require('avx2' in Path('/proc/cpuinfo').read_text().split(), 'AVX2 unavailable')
    inputs = read_case(args.case)
    os.sched_setaffinity(0, {args.cpu})
    require(os.sched_getaffinity(0) == {args.cpu}, 'affinity mismatch')
    args.out.mkdir(parents=True)
    info = dict(
        host=target,
        os=platform.system() + ' ' + platform.release(),
        profile=profile,
        cpu=args.cpu,
        python=platform.python_version(),
        llvm=version(),
        manifest=MANIFEST,
        pairs=args.pairs,
        warmup_pairs=4,
        scale=args.scale,
        source_hashes={k: sha(v) for k, v in inputs.items()},
        rustc=subprocess.check_output(['rustc', '-Vv'], text=True, timeout=30).strip(),
        gcc=subprocess.check_output(['gcc', '--version'], text=True, timeout=30).splitlines()[0],
        note='In aid_default CSV files rust_* and first=rust name the AID default control.',
    )
    with TemporaryDirectory(prefix='aid-vector-dispatch-') as tmp:
        work = Path(tmp)
        for name, src in inputs.items():
            (work / name).write_bytes(src)
        for opt in (2, 3):
            info[f'O{opt}'] = measure(work, inputs['dispatch.aid'], target, profile, opt, args)
    info['raw_sha256'] = {p.name: sha(p.read_bytes()) for p in sorted(args.out.glob('*.csv'))}
    (args.out / 'summary.json').write_text(json.dumps(info, indent=2) + '\n', encoding='utf-8')
    print('exit 0')


if __name__ == '__main__':
    main()
