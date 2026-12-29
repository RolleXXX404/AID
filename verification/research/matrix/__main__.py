"""AID matrix/Math research driver. Builds require both frontends, LLVM 19 and Z3."""

import argparse
import json
from pathlib import Path
import subprocess
import sys

from aidllvm import TARGETS, SIMD_FEATURES
from syntax import AidError

from .agreement import Rejected, agree
from .comparison import compare
from .compiler import compile_matrix, publish
from .execute import execute
from .fusion import fuse
from .source import MAX_SOURCE


def unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f'duplicate input field {key}')
        result[key] = value
    return result


def read(path):
    with path.open('rb') as f:
        raw = f.read(MAX_SOURCE + 1)
    if len(raw) > MAX_SOURCE:
        raise Rejected('M09', 'matrix source exceeds 65536 bytes')
    return raw.decode('utf-8')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['law', 'compare', 'fuse', 'check', 'run', 'prove', 'build'])
    parser.add_argument('source', type=Path)
    parser.add_argument('--then', type=Path, help='compose with a consumer of the single private output')
    parser.add_argument(
        '--against', type=Path, help='require equivalent behavior to this second matrix law'
    )
    parser.add_argument(
        '--encoder', choices=['python', 'rust'], help='select the comparison script with --format smt2'
    )
    parser.add_argument('--target', choices=TARGETS, default='aarch64')
    parser.add_argument(
        '--schedule',
        choices=['auto', 'serial', 'tile'],
        default='auto',
        help='select checked scheduling by axis width or request an explicit lowering',
    )
    parser.add_argument('-O', type=int, choices=range(4), default=2, dest='opt')
    parser.add_argument('--simd', choices=['auto', *SIMD_FEATURES])
    parser.add_argument(
        '--require-simd',
        action='store_true',
        help='require vector arithmetic in Math and packed machine code',
    )
    parser.add_argument(
        '--strict', action='store_true', help='reject instead of selecting the verified baseline'
    )
    parser.add_argument('--input', type=Path, help='shaped JSON buffers for run')
    parser.add_argument('-o', '--out', type=Path, help='new directory for build')
    parser.add_argument('--format', choices=('json', 'smt2'), help='proof or summary output')
    parser.add_argument('--diagnostic-format', choices=('text', 'json'), default='text')
    args = parser.parse_args()
    if (args.action == 'run') != bool(args.input):
        parser.error('run requires --input FILE, other actions do not take --input')
    if (args.action == 'build') != bool(args.out):
        parser.error('build requires -o NEW_DIRECTORY, other actions write to stdout')
    if args.require_simd and (args.action != 'build' or not args.simd):
        parser.error('--require-simd requires build --simd PROFILE')
    if args.format and args.action not in ('compare', 'prove'):
        parser.error('--format applies to compare or prove')
    if args.action == 'compare' and not args.against:
        parser.error('compare requires --against FILE')
    if args.action == 'fuse' and (not args.then or args.against):
        parser.error('fuse requires --then FILE, use check --then FILE --against FILE for a third law')
    if args.then and args.action in ('compare', 'law'):
        parser.error('--then applies to fuse, check, run, prove and build')
    if args.against and args.action == 'law':
        parser.error('use compare to check a reference')
    if args.encoder and (args.action != 'compare' or args.format != 'smt2'):
        parser.error('--encoder requires compare --format smt2')

    def failure(code, message, **detail):
        if args.diagnostic_format == 'json':
            print(json.dumps(dict(code=code, message=message, **detail)), file=sys.stderr)
        else:
            path = {'reference': args.against, 'consumer': args.then, 'generated': '<fused>'}.get(
                detail.get('side'), args.source
            )
            print(f'{path}: {message}', file=sys.stderr)
            if code == 'M15':
                diff = detail['witnesses']['python']['differences'][0]
                loc = ','.join(
                    f'{a}={n}' for a, n in zip(diff.get('axes', []), diff.get('indices', []), strict=True)
                )
                name = diff['field'] + (f'[{loc}]' if loc else '')
                print(
                    f'{name} candidate={diff["candidate"]} reference={diff["reference"]}', file=sys.stderr
                )
                print('Use --diagnostic-format json for both replayed inputs.', file=sys.stderr)
        return 2 if code in ('M13', 'E74') else 1

    try:
        source = read(args.source)
        reference = read(args.against) if args.against else None
        consumer = read(args.then) if args.then else None
        if args.action == 'fuse':
            print(fuse(source, consumer).source, end='')
            return 0
        if args.action == 'compare':
            result = compare(source, reference)
            if args.format == 'smt2':
                print((result.rust if args.encoder == 'rust' else result.python).script, end='')
            else:
                print(json.dumps(result.summary(source), indent=2))
            return 0
        if args.action == 'law':
            print(agree(source).canonical(), end='')
            return 0
        options = dict(
            target=args.target,
            opt=args.opt,
            profile=args.simd,
            schedule=args.schedule,
            strict=args.strict,
            against=reference,
            then=consumer,
        )
        if args.action == 'build':
            check = publish(source, args.out, require_simd=args.require_simd, **options)
        else:
            check = compile_matrix(source, **options)
        if check.rejected:
            print(
                'candidate rejected, using verified serial O0: ' + json.dumps(check.rejected),
                file=sys.stderr,
            )
        choice = check.selected
        if args.action == 'run':
            data = json.loads(args.input.read_bytes(), object_pairs_hook=unique)
            print(json.dumps(execute(check, data)))
        elif args.action == 'prove':
            if args.format == 'smt2':
                print(choice.after.script, end='')
            else:
                print(json.dumps(check.summary(), indent=2))
        elif args.action == 'build':
            if choice.profile:
                details = json.loads((args.out / 'matrix.json').read_text('utf-8'))['vectorization']
                print(
                    f'Math vector operations={details["math_ir_operations"]}, object={details["object_status"]}',
                    file=sys.stderr,
                )
            print(args.out / 'matrix.json')
        else:
            print(
                f'PASS {check.spec.law.name}, {len(check.spec.cells)} words, {choice.schedule} O{choice.opt}, '
                f'{len(choice.after.clauses)} target checks UNSAT'
            )
        return 0
    except AidError as ex:
        return failure(
            ex.code,
            str(ex),
            line=ex.token.line,
            column=ex.token.col,
            end_column=ex.token.col + len(ex.token.s),
        )
    except Rejected as ex:
        return failure(ex.code, str(ex), **ex.detail)
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as ex:
        return failure('M10', str(ex))


if __name__ == '__main__':
    sys.exit(main())
