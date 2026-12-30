"""Verify independent static precision selection across the AID front ends."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from abi import describe
from aidllvm import TARGETS, emit_bundle
from check import compile_source
from objectinfo import require
from postcheck import group_claims
from syntax import lex
from verification.arithmetic.horizon import source
from verification.frontend import ROOT, RUST, checked_ir

SELECTORS = ROOT / 'library/precision'
EXAMPLE = ROOT / 'examples/arithmetic/precision.aid'
F32_HASH = '0a3d98b9967abdb60d721fcdaf7eadf16232e30441e152e06fb010e398fa2dca'


def template(horizon):
    # One-time migration of this pinned fixture only. Keep the comment, names
    # and all non-type tokens intact. Both builds then use the same file.
    original = source(horizon, 'rays')
    tokens = list(lex(original))
    lines = original.splitlines(keepends=True)
    slots = []
    for i, token in enumerate(tokens):
        if token.s != 'double':
            continue
        require(tokens[i - 1].s in (':', '->', '<'), 'non-type token in fixture')
        slots.append((token.line - 1, token.col - 1))
    require(len(slots) == 37, 'wrong number of explicit types')
    for line, column in reversed(slots):
        text = lines[line]
        require(text[column : column + 6] == 'double', 'lost token span')
        lines[line] = text[:column] + 'Real' + text[column + 6 :]
    f32 = (horizon / 'build/f32.aid').read_bytes()
    require(sha256(f32).hexdigest() == F32_HASH, 'unexpected f32 reference')
    return ''.join(lines), {'f32': f32.decode('utf-8'), 'f64': original}


def cli(path, precision, out, public):
    selection = SELECTORS / (precision + '.aid')
    flags = ['--module', selection, '--target', 'wasm32', '--loops', 'keep', '--group-claims', '8']
    exports = [arg for name in public for arg in ('--wasm-export', name)]
    subprocess.run(
        [sys.executable, '-B', ROOT / 'aidc.py', 'build', path, *flags, '-O3', *exports, '-o', out],
        timeout=90,
        stdout=subprocess.PIPE,
        check=True,
    )
    rust = subprocess.check_output([RUST, 'raw', path, *flags], timeout=90)
    require((out / 'raw.ll').read_bytes() == rust, 'multi-file front ends disagree')
    expected = selection.read_text() + '\n' + path.read_text()
    require((out / 'source.aid').read_text() == expected, 'specialization lost a source input')
    subprocess.run(['sha256sum', '-c', '--quiet', 'SHA256SUMS'], cwd=out, timeout=30, check=True)
    return json.loads((out / 'abi.json').read_text())


def check_case(root, procs, folder):
    text, refs = template(root)
    path = folder / 'template.aid'
    path.write_text(text)
    print('Horizon common source SHA-256', sha256(text.encode()).hexdigest(), flush=True)
    for precision, ref in refs.items():
        src = (SELECTORS / (precision + '.aid')).read_text() + '\n' + text
        for target in TARGETS:
            with group_claims(8):
                selected = compile_source(src, target, loops='keep')
                exact = compile_source(ref, target, loops='keep')
                ir = checked_ir(src, selected, True)
                baseline = checked_ir(ref, exact, True)
            require(ir == baseline, 'different instructions')
            first = describe(selected)
            second = describe(exact)
            require(
                first['records'] == second['records'] and first['constants'] == second['constants'],
                'precision or layout changed',
            )
            for opt in range(4):
                require(
                    emit_bundle(ir, target, opt) == emit_bundle(baseline, target, opt),
                    'different target artifacts',
                )
            print(
                f'PASS {precision} {target} same layouts, constants and IR, O0-O3 equal objects and assembly',
                flush=True,
            )
        dst = folder / ('rays-' + precision)
        cli(path, precision, dst, procs)
        wasm = (dst / 'module.wasm').read_bytes()
        expected = (root / 'build/wasm32' / (precision + '.wasm')).read_bytes()
        require(wasm == expected, 'Wasm differs from the external reference')
        print('PASS', precision, 'Wasm bytes', len(wasm), sha256(wasm).hexdigest(), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('horizon', type=Path, nargs='?')
    args = parser.parse_args()
    with TemporaryDirectory() as work:
        folder = Path(work)
        for t in ('f32', 'f64'):
            dst = folder / t
            abi = cli(EXAMPLE, t, dst, ['save_sample'])
            (proc,) = abi['procedures']
            require([v['type'] for v in proc['arguments']] == [t, 'f64', 'pointer'], 'bad mixed signature')
            require(
                [field['type'] for field in abi['records'][0]['fields']] == [t, 'f64'], 'wrong field type'
            )
            require(
                proc['result']['type'] == t and abi['constants'][0]['type'] == t, 'wrong constant or result'
            )
            print('PASS', t, 'fixed f64 timestamp, parameters, result, constant and record', flush=True)
        if args.horizon:
            check_case(args.horizon, ['launch', 'march', 'residual', 'sample'], folder)


if __name__ == '__main__':
    main()
