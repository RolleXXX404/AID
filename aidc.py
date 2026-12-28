#!/usr/bin/env python3
"""AID Language. Check, inspect, interpret and compile .aid modules."""
import argparse
from pathlib import Path
import json
import sys
from abi import interface
from check import compile_source
from aidllvm import TARGETS, emit
from model import run
from flow import render
from diagnostics import diagnostic
from syntax import AidError


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('check', 'run', 'flow', 'abi', 'raw', 'ir', 'asm', 'obj', 'build', 'batch'))
    parser.add_argument('source', type=Path, help='AID source, or a JSONL file / - for batch')
    parser.add_argument('--target', choices=TARGETS, default='aarch64')
    parser.add_argument('-O', type=int, choices=range(4), default=2)
    parser.add_argument('--no-guard-fusion', action='store_false', dest='fuse_guards',
                        help='retain the original three capacity guards in the checked graph')
    parser.add_argument('-o', '--out', type=Path, help='output file or a new directory for build')
    parser.add_argument('--format', choices=('json', 'c', 'rust'), help='interface format for abi (default json)')
    parser.add_argument('--proc', help='procedure name for run, optional filter for flow')
    parser.add_argument('--args', default='[]', help='JSON array of inputs for run')
    parser.add_argument('--closed', action='store_true', help='reject undefined ELF symbols in obj or build (requires nm)')
    parser.add_argument('--diagnostic-format', choices=('text', 'json'), default='text',
                        help='format for source diagnostics on stderr')
    args = parser.parse_args()
    if args.format and args.action != 'abi':
        parser.error('--format requires abi')
    if args.closed and (args.action not in ('obj', 'build', 'batch') or args.target == 'wasm32'):
        parser.error('--closed requires obj, build or batch and a native target')
    if args.action == 'batch':
        if args.out or args.proc or args.args != '[]':
            parser.error('batch uses standard output and takes no procedure arguments')
        from incremental import batch
        try:
            if args.source == Path('-'):
                sys.exit(batch(sys.stdin.buffer, sys.stdout, args.target, args.O, args.closed,
                               fuse_guards=args.fuse_guards))
            with args.source.open('rb') as lines:
                sys.exit(batch(lines, sys.stdout, args.target, args.O, args.closed,
                               fuse_guards=args.fuse_guards))
        except (OSError, RuntimeError, ValueError) as exc:
            sys.exit(f'{args.source}: {exc}')
    if args.action == 'build' and not args.out:
        parser.error('build requires -o NEW_DIRECTORY')
    if args.action == 'obj' and not args.out:
        parser.error('obj requires -o FILE')
    if args.action == 'run' and not args.proc:
        parser.error('run requires --proc NAME')
    try:
        if args.out and (args.source.resolve() == args.out.resolve()
                         or (args.out.exists() and args.source.samefile(args.out))):
            parser.error('refusing to overwrite the input source')
        original = args.source.read_bytes()
        source = original.decode('utf-8').replace('\r\n', '\n').replace('\r', '\n')
        m = compile_source(source, args.target, fuse_guards=args.fuse_guards)
        if args.action == 'build':
            from bundle import build
            report = build(m, original, args.out, args.O, args.closed)
            if 'c_header_error' in report:
                print(f"warning: {report['c_header_error']}", file=sys.stderr)
            print(f'OK: {args.out / "report.json"}')
            return
        if args.action == 'check':
            data = ('OK: ' + ', '.join(m.procs) + '\n').encode()
        elif args.action == 'run':
            data = (json.dumps(run(m, args.proc, json.loads(args.args)), indent=2) + '\n').encode()
        elif args.action == 'abi':
            data = interface(m, args.format or 'json').encode()
        elif args.action == 'flow':
            if args.proc and args.proc not in m.procs:
                raise ValueError(f'no procedure {args.proc!r}')
            names = [args.proc] if args.proc else list(m.procs)
            graphs = [render(m.procs[name], m.graphs[name]) for name in names]
            data = ('\n\n'.join(graphs) + '\n').encode()
        elif args.action == 'raw':
            data = m.ir.encode()
        else:
            data = emit(m.ir, args.target, args.action, args.O)
        if args.closed:
            from audit import closed
            closed(data)
        if args.out:
            args.out.write_bytes(data)
        else:
            sys.stdout.buffer.write(data)
    except AidError as exc:
        sys.exit(diagnostic(args.source, source, exc, args.diagnostic_format))
    except RecursionError:
        sys.exit(f'{args.source}: source nesting too deep for this prototype')
    except (ValueError, RuntimeError, OSError) as exc:
        sys.exit(f'{args.source}: {exc}')


if __name__ == '__main__':
    main()
