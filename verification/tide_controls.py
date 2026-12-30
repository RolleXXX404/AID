"""Separate modular counterexamples for Tide from independent, executable ABI tests."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import emit_bundle, TARGETS
from check import compile_with_proofs
from objectinfo import require
from postcheck import group_claims
from proof_profile import Session
from sumsq import require_sumsq
from syntax import AidError
from verification.c11 import exercise
from verification.frontend import RUST
from verification.native import native_target
from verification.tide import contents

PROBES = {
    'wrong-beta-sign': ('reversed_scale', 10),
    'swap-residual': ('wrong_plane', 8),
    'overwrite-before-commit': ('premature', 4),
}


def changed(source, change):
    old, new = change
    require(source.count(old) == 1, 'ambiguous edit')
    return source.replace(old, new)


def verify(text, controls, precision, size):
    # First request exactly the public contract set on the whole application.
    # No procedure is removed, renamed or exempted in this phase.
    command = [
        RUST,
        'prove',
        '-',
        '--diagnostic-format=json',
        f'--group-claims={size}',
        '--require-sumsq=energy',
    ]
    with group_claims(size):
        module, proofs = compile_with_proofs(text)
        summary = json.loads(subprocess.check_output(command, input=text.encode(), timeout=210))
        require(
            len(summary) == len(proofs) == 13
            and sum(p.conditions for p in proofs) == sum(p['conditions'] for p in summary) == 108,
            'different proof plan',
        )
        require(require_sumsq(module, ['energy'])['energy'] == summary[0]['sumsq'], 'missing ordered fold')
        print(
            'PASS',
            precision,
            'Python and Rust',
            size,
            'original',
            sha256(text.encode()).hexdigest(),
            '108 claims and ordered energy',
            flush=True,
        )
        for tag, (_, number) in PROBES.items():
            body = changed(text, controls[tag]['change'])
            try:
                compile_with_proofs(body)
            except AidError as ex:
                require(ex.code == 'E72' and 'modular call model' in ex.message, f'{tag}: {ex}')
                py = ex.counterexample
                pos = ex.token.line, ex.token.col
            else:
                raise ValueError(f'Python accepted {tag}')
            result = subprocess.run(command, input=body.encode(), timeout=210, capture_output=True)
            require(result.returncode == 1 and not result.stdout, f'Rust accepted {tag}')
            issue = json.loads(result.stderr)
            require(
                (issue['code'], issue['line'], issue['column']) == ('E72', *pos)
                and 'modular call model' in issue['message'],
                f'{tag}: {issue}',
            )
            for who, example in [('Python', py), ('Rust', issue['counterexample'])]:
                require(
                    example['condition'] == number
                    and example['cause'] == 'false'
                    and example.get('modular')
                    and example['inputs'],
                    f'{tag}: incorrect witness',
                )
                if number in (8, 10):
                    require(
                        example['result'] == '0'
                        and example['family']['binder'] == 'j'
                        and 0 <= example['family']['index'] < 16384,
                        'wrong successful branch',
                    )
                else:
                    require(example['result'] != '0', 'wrong failure branch')
                print(
                    'PASS',
                    precision,
                    who,
                    'group',
                    size,
                    tag,
                    'E72',
                    pos,
                    json.dumps(example, sort_keys=True, separators=(',', ':')),
                    flush=True,
                )


def fixture(text, controls):
    # Local numerical control only. Keep the correct transition and its
    # claims. Give the three edited bodies their own test entries with no
    # claim that they implement the original law. Never run a rejected image.
    start = text.index('internal proc attempt(')
    stop = text.index('\n}', start) + 2
    step = text[start:stop].removeprefix('internal ')
    prefix = text[:start]
    head = step[: step.index('    ensures [')]
    actions = step[step.index('\n    ] {') + len('\n    ] ') :]
    parts = [prefix, step]
    for tag, (name, _) in PROBES.items():
        parts.append(
            head.replace('proc attempt(', f'proc {name}(') + changed(actions, controls[tag]['change'])
        )
    return '\n'.join(parts)


def execute(folder, text, controls, precision, targets):
    sample = fixture(text, controls)
    driver = Path(__file__).with_suffix('.c')
    for target in targets:
        module, _ = compile_with_proofs(sample, target)
        require_sumsq(module, ['energy'])
        raw = module.ir.encode()
        other = subprocess.check_output(
            [RUST, 'raw', '-', '--target', target, '--require-sumsq', 'energy'],
            input=sample.encode(),
            timeout=180,
        )
        require(raw == other, 'different control IR')
        (folder / 'numbers.h').write_text(interface(module, 'target-c'), encoding='ascii')
        obj = folder / 'checked.o'
        obj.write_bytes(emit_bundle(module.ir, target, 3, no_builtins=True)['obj'])
        exercise(folder, target, [obj], True, native_target(), driver=driver, fp=True)
        if target == native_target():
            subprocess.run(
                [
                    'cc',
                    '-DTIDE_HOST',
                    '-std=c11',
                    '-Wall',
                    '-Wextra',
                    '-Werror',
                    '-O2',
                    '-ffp-contract=off',
                    '-fno-fast-math',
                    '-I.',
                    '-no-pie',
                    driver,
                    obj,
                    '-o',
                    'show',
                ],
                cwd=folder,
                check=True,
                timeout=60,
            )
            subprocess.run([folder / 'show'], cwd=folder, check=True, timeout=60)
        print(
            'PASS',
            precision,
            target,
            'three concrete transitions',
            sha256(obj.read_bytes()).hexdigest(),
            flush=True,
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--groups', nargs='+', type=int, choices=range(1, 9), default=[1])
    parser.add_argument('--precision', nargs='+', choices=('f32', 'f64'), default=['f32', 'f64'])
    parser.add_argument('--target', choices=TARGETS)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--proof-only', action='store_true')
    modes.add_argument('--execution-only', action='store_true')
    args = parser.parse_args()
    pinned = {
        k: v
        for k, v in contents(args.source.resolve())
        if k.parts[0] == 'src' or k == Path('reports/controls.json')
    }
    controls = json.loads(pinned[Path('reports/controls.json')])
    with Session(), TemporaryDirectory() as work:
        for precision in args.precision:
            text = (
                pinned[Path('src') / (precision + '.aid')] + b'\n' + pinned[Path('src/tide.aid')]
            ).decode()
            if not args.execution_only:
                for size in args.groups:
                    verify(text, controls, precision, size)
            if not args.proof_only:
                execute(Path(work), text, controls, precision, [args.target] if args.target else TARGETS)


if __name__ == '__main__':
    main()
