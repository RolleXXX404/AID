#!/usr/bin/env python3
"""AID Language. Check, inspect, interpret and compile .aid modules."""
import argparse
from pathlib import Path
import json
import sys
from check import compile_source
from aidllvm import TARGETS, emit
from model import run
from flow import render


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('check', 'run', 'flow', 'raw', 'ir', 'asm', 'obj'))
    parser.add_argument('source', type=Path)
    parser.add_argument('--target', choices=TARGETS, default='aarch64')
    parser.add_argument('-O', type=int, choices=range(4), default=2)
    parser.add_argument('-o', '--out', type=Path)
    parser.add_argument('--proc', help='procedure name for run, optional filter for flow')
    parser.add_argument('--args', default='[]', help='JSON array of inputs for run')
    parser.add_argument('--closed', action='store_true', help='reject undefined ELF symbols in obj (requires nm)')
    args = parser.parse_args()
    if args.closed and (args.action != 'obj' or args.target == 'wasm32'):
        parser.error('--closed requires obj and a native target')
    if args.action == 'obj' and not args.out:
        parser.error('obj requires -o FILE')
    if args.action == 'run' and not args.proc:
        parser.error('run requires --proc NAME')
    if args.out and args.source.resolve() == args.out.resolve():
        parser.error('refusing to overwrite the input source')
    try:
        m = compile_source(args.source.read_text(encoding='utf-8'), args.target)
        if args.action == 'check':
            data = ('OK: ' + ', '.join(m.procs) + '\n').encode()
        elif args.action == 'run':
            data = (json.dumps(run(m, args.proc, json.loads(args.args)), indent=2) + '\n').encode()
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
    except RecursionError:
        sys.exit(f'{args.source}: source nesting too deep for this prototype')
    except (ValueError, RuntimeError, OSError) as exc:
        sys.exit(f'{args.source}:{exc}')


if __name__ == '__main__':
    main()
