#!/usr/bin/env python3
"""AID Language. Check, inspect, interpret and compile .aid modules."""
import argparse
from pathlib import Path
import json
import os
import sys
from abi import interface
from check import ModuleErrors, compile_with_proofs
from aidllvm import SIMD_FEATURES, TARGETS, emit, resolve_simd
from model import run
from flow import render
from diagnostics import diagnostic, HELP
from syntax import AidError, Note, normalize_source


def dump_unknown(errors, path):
    """Write one failed query prefix, never a proof or a compilation output."""
    if path is None:
        return
    for error in errors:
        if error.code != 'E74' or not hasattr(error, 'unproved_program'):
            continue
        from postcheck import Obligations

        info = error.proof
        header = (
            '; AID UNKNOWN diagnostic only. This file authorizes no build.\n'
            f"; procedure {info['procedure']} phase {info['phase']} query {info['query']} "
            f"timeout_ms {info['timeout_ms']}\n"
        )
        try:
            script = getattr(error, 'unproved_queries', None)
            if script is None:
                script = Obligations.queries(error.unproved_program, info.get('claim', 0))
            data = header + script
            with open(path, 'x', encoding='ascii', opener=lambda p, flags: os.open(p, flags, 0o600)) as stream:
                stream.write(data)
        except OSError as exc:
            error.notes += (Note(error.token, f'cannot write UNKNOWN diagnostic to {path}: {exc}'),)
        return


def main():
    if sys.argv[1:] in (['-V'], ['--version']):
        # The Rust CLI uses CARGO_PKG_VERSION from this same manifest.
        # Keep normal builds independent of parsing project metadata.
        import tomllib

        try:
            with Path(__file__).with_name('Cargo.toml').open('rb') as stream:
                version = tomllib.load(stream)['package']['version']
            if not isinstance(version, str) or not version.strip():
                raise ValueError('missing package version')
        except (OSError, KeyError, TypeError, ValueError) as error:
            sys.exit(f'cannot read the AID version from Cargo.toml: {error}')
        print(f'{Path(sys.argv[0]).name} {version}')
        return
    if sys.argv[1:2] == ['cases']:
        from casecheck import main as generate_cases
        sys.exit(generate_cases(sys.argv[2:]))
    if sys.argv[1:2] == ['model']:
        from finite_check import main as check_model
        sys.exit(check_model(sys.argv[2:]))
    if sys.argv[1:2] == ['prove'] and '--incremental' in sys.argv[2:]:
        from revisions import main as revisions
        sys.exit(revisions(sys.argv[2:]))
    if sys.argv[1:2] == ['guide']:
        from aidguide import main as guide
        sys.exit(guide(sys.argv[2:]))
    if len(sys.argv)>1 and sys.argv[1]=='diagnose-unknown':
        from unknown_profile import main as profile_unknown
        sys.exit(profile_unknown(sys.argv[2:]))
    if len(sys.argv)>1 and sys.argv[1]=='handoff':
        from verification.handoff.cli import main as handoff
        sys.exit(handoff(sys.argv[2:]))
    if len(sys.argv) > 1 and sys.argv[1] == 'window':
        from aidwindow.cli import main as windows
        sys.exit(windows(sys.argv[2:]))
    if len(sys.argv) > 1 and sys.argv[1] in ('outcomes', 'independent'):
        from proof_reports import main as report
        sys.exit(report(sys.argv[1:]))
    if len(sys.argv) > 1 and sys.argv[1] in ('verify','replay'):
        from semantic_verify import main as verify
        sys.exit(verify(sys.argv[1:]))
    parser = argparse.ArgumentParser(
        description=__doc__, epilog='Use -V or --version alone to print the AID package version.'
    )
    parser.add_argument('action', choices=('check', 'cost', 'run', 'flow', 'abi', 'raw', 'ir', 'asm', 'obj',
                                          'build', 'batch', 'specialize', 'prove', 'explain', 'verify', 'replay',
                                          'outcomes', 'independent', 'window', 'handoff', 'diagnose-unknown', 'guide', 'model', 'cases'))
    parser.add_argument('source', type=Path, help='AID source (- for stdin), JSONL for batch, or help topic')
    parser.add_argument('--module',type=Path,action='append',default=[],metavar='FILE',
                        help='prepend this explicit module source in command-line order, repeatable')
    parser.add_argument('--target', choices=TARGETS, default='aarch64')
    parser.add_argument('--also-target', choices=TARGETS, action='append',default=[],
                        help='build additional targets in one checked proof session')
    parser.add_argument('--wasm-export', action='append', default=[], metavar='PROC',
                        help='export this public procedure in module.wasm with imported memory (repeatable)')
    parser.add_argument('--profile', action='store_true',help='include per-query solver timings in prove JSON')
    parser.add_argument('--incremental', action='store_true', help='prove a sequence of revisions in one process')
    parser.add_argument('--group-claims', type=int, choices=range(1,9), default=1,
                        help='check adjacent postconditions together, with ordered diagnosis on SAT')
    simd_choices = ('auto', *SIMD_FEATURES)
    parser.add_argument('--simd', nargs='?', const='auto', choices=simd_choices,
                        help='opt into userspace SIMD for the target (automatic vectorization at O2/O3)')
    parser.add_argument('--require-simd', action='append', metavar='PROC', default=[],
                        help='require packed arithmetic in the IR and object of PROC (build --simd)')
    parser.add_argument('--require-sumsq', action='append', metavar='NAME', default=[],
                        help='check a sequential sum of separately rounded squares (repeatable)')
    parser.add_argument('--explain-simd', action='store_true',
                        help='collect LLVM vectorization remarks in an isolated replay (build --simd)')
    parser.add_argument('--keep-scalar', action='append', metavar='PROC', default=[],
                        help='exclude PROC and its helpers from vectorization (build --simd)')
    parser.add_argument('--loops',metavar='POLICY',
                        help='loop lowering: expand (default), auto, keep or a fixed unroll factor 2/4/8/16')
    parser.add_argument('--loop-at',action='append',default=[],metavar='SITE=POLICY',
                        help='override a loop by label or LINE:COLUMN (repeatable)')
    parser.add_argument('--require-loop',action='append',metavar='PROC',default=[],
                        help='require a reachable backedge in both raw and target IR (build --loops)')
    parser.add_argument('-O', type=int, choices=range(4), default=2)
    parser.add_argument('--no-guard-fusion', action='store_false', dest='fuse_guards',
                        help='retain the original three capacity guards in the checked graph')
    parser.add_argument('-o', '--out', type=Path, help='output file or a new directory for build')
    parser.add_argument('--format', choices=('json', 'c', 'target-c', 'rust', 'smt2'), help='interface or proof output')
    parser.add_argument('--compare-abi', type=Path, metavar='ABI.json',
                        help='compare logical declarations against another target before writing an interface')
    parser.add_argument('--proc', help='procedure name for run, optional filter for cost, flow, prove or specialize')
    parser.add_argument('--bind', help='specialize a scalar parameter, e.g. --bind n=8 or --bind enabled=true')
    arguments = parser.add_mutually_exclusive_group()
    arguments.add_argument('--args', default='[]', help='JSON array of inputs for run')
    arguments.add_argument('--args-file', type=Path, metavar='PATH',
                           help='read run arguments as UTF-8 JSON from a file or - for stdin')
    parser.add_argument('--dump-buffer', metavar='NAME',
                        help='run and save a writable numeric array as little-endian bytes in -o NEW_FILE')
    parser.add_argument('--closed', action='store_true', help='reject undefined ELF symbols in obj, build or batch')
    parser.add_argument('--no-builtins', action='store_true',
                        help='disable LLVM library optimizations on all definitions before target emission')
    parser.add_argument('--reviewed', action='store_true', help='require an exact reviewed O2 ELF build, implies --closed')
    parser.add_argument('--diagnostic-format', choices=('text', 'json'), default='text',
                        help='format for source diagnostics on stderr')
    parser.add_argument('--dump-unknown', type=Path, metavar='NEW_FILE',
                        help='save the first inconclusive solver query with its context, only on UNKNOWN')
    parser.add_argument('--keep-going', action='store_true',
                        help='check independent procedures after an error, one diagnostic per procedure')
    # Keep a bare --simd from consuming the source filename.
    argv = sys.argv[1:]
    for i, value in enumerate(argv):
        if value == '--':
            break
        if value == '--simd' and (i+1 == len(argv) or argv[i+1] not in simd_choices):
            argv[i] = '--simd=auto'
    args = parser.parse_args(argv)
    if args.group_claims>1 and (args.reviewed or args.action in ('explain','specialize')):
        parser.error('--group-claims is unavailable for --reviewed, explain or specialize')
    if args.group_claims==1:
        return execute(parser,args)
    from postcheck import group_claims
    with group_claims(args.group_claims):
        return execute(parser,args)


def execute(parser,args):
    if args.incremental:
        parser.error('--incremental requires prove')
    if args.action != 'run' and (args.args_file is not None or args.dump_buffer is not None):
        parser.error('--args-file and --dump-buffer require run')
    if args.args_file == Path('-') and args.source == Path('-'):
        parser.error('source and run arguments cannot both use stdin')
    if args.dump_buffer is not None and (not args.out or args.out == Path('-')):
        parser.error('--dump-buffer requires -o NEW_FILE')
    if args.also_target and args.action!='build':
        parser.error('--also-target requires build')
    if args.wasm_export and (args.action != 'build' or 'wasm32' not in (args.target, *args.also_target)):
        parser.error('--wasm-export requires build with a wasm32 target')
    if args.no_builtins and (args.reviewed or args.action not in ('ir','asm','obj','build','batch')):
        parser.error('--no-builtins requires ir, asm, obj, build or batch without --reviewed')
    if args.compare_abi and args.action != 'abi':
        parser.error('--compare-abi requires abi')
    if args.profile and (args.action!='prove' or args.format=='smt2'):
        parser.error('--profile requires prove with JSON output')
    requested_simd=args.simd
    if args.dump_unknown and args.action in ('batch', 'explain'):
        parser.error('--dump-unknown requires an individual source action')
    if args.loops is not None or args.loop_at:
        from loopir import policy,Selection
        try:
            if args.loops is None:
                args.loops='expand'
            policy(args.loops)
            if args.loop_at:
                args.loops=Selection.parse(args.loops,args.loop_at)
        except ValueError as exc:
            parser.error(str(exc))
        if args.action not in ('raw','ir','asm','obj','build','batch'):
            parser.error('--loops requires raw, ir, asm, obj, build or batch')
        if args.reviewed and args.loops!='expand':
            parser.error('--reviewed requires expanded loops')
    else:
        args.loops='expand'
    if args.require_loop and (args.action!='build' or args.loops=='expand'):
        parser.error('--require-loop requires build --loops with a compact policy')
    if args.require_simd and (args.action != 'build' or not args.simd):
        parser.error('--require-simd requires build --simd')
    if args.require_sumsq and args.action not in ('check','run','flow','abi','raw','ir','asm','obj','build','prove'):
        parser.error('--require-sumsq needs a checked source compilation')
    if args.explain_simd and (args.action != 'build' or not args.simd):
        parser.error('--explain-simd requires build --simd')
    if args.keep_scalar and (args.action != 'build' or not args.simd):
        parser.error('--keep-scalar requires build --simd')
    if args.simd:
        if args.action not in ('raw', 'ir', 'asm', 'obj', 'build', 'batch', 'abi'):
            parser.error('--simd requires raw, ir, asm, obj, build, batch or abi')
        if args.reviewed:
            parser.error('--reviewed cannot be combined with --simd')
        try:
            args.simd = resolve_simd(args.target, args.simd)
        except ValueError as exc:
            parser.error(str(exc))
    if args.module and args.action in ('batch','explain'):
        parser.error('--module requires a source action')
    if args.keep_going and args.action != 'check':
        parser.error('--keep-going requires check')
    if args.action == 'explain':
        code = str(args.source)
        if code not in HELP or args.out or args.format or args.proc or args.bind or args.closed or args.reviewed:
            parser.error('expected explain ERROR_CODE (for example E72)')
        print(code, HELP[code])
        return
    if (args.action == 'specialize') != (args.bind is not None):
        parser.error('specialize requires --bind NAME=VALUE and only specialize takes --bind')
    if args.format and not ((args.action == 'abi' and args.format != 'smt2')
                            or (args.action == 'cost' and args.format == 'json')
                            or (args.action == 'prove' and args.format in ('json','smt2'))):
        parser.error('--format requires a compatible abi, cost or prove action')
    if args.closed and (args.action not in ('obj', 'build', 'batch') or args.target == 'wasm32'):
        parser.error('--closed requires obj, build or batch and a native target')
    if args.reviewed and (args.action not in ('obj', 'build') or args.target == 'wasm32' or args.O != 2):
        parser.error('--reviewed requires obj or build and a native ELF target at O2')
    if args.action == 'batch':
        if args.out or args.proc or args.args != '[]':
            parser.error('batch uses standard output and takes no procedure arguments')
        from incremental import batch
        try:
            if args.source == Path('-'):
                sys.exit(batch(sys.stdin.buffer, sys.stdout, args.target, args.O, args.closed,
                               fuse_guards=args.fuse_guards, simd=args.simd, loops=args.loops,
                               no_builtins=args.no_builtins))
            with args.source.open('rb') as lines:
                sys.exit(batch(lines, sys.stdout, args.target, args.O, args.closed,
                               fuse_guards=args.fuse_guards, simd=args.simd, loops=args.loops,
                               no_builtins=args.no_builtins))
        except (OSError, RuntimeError, ValueError) as exc:
            sys.exit(f'{args.source}: {exc}')
    if args.action == 'build' and not args.out:
        parser.error('build requires -o NEW_DIRECTORY')
    if args.action == 'obj' and not args.out:
        parser.error('obj requires -o FILE')
    if args.action == 'run' and not args.proc:
        parser.error('run requires --proc NAME')
    try:
        stdin = args.source == Path('-')
        paths = [*args.module] if stdin else [*args.module,args.source]
        if (stdin and args.out and args.out.is_file()
                and os.path.samestat(os.fstat(sys.stdin.fileno()), args.out.stat())):
            parser.error('refusing to overwrite the input source')
        if args.dump_unknown and args.out and args.dump_unknown.resolve() == args.out.resolve():
            parser.error('the UNKNOWN diagnostic and compilation output must have different paths')
        if args.out and any(path.resolve() == args.out.resolve()
                         or (args.out.exists() and path.samefile(args.out)) for path in paths):
            parser.error('refusing to overwrite the input source')
        if args.out and args.args_file is not None:
            if args.args_file == Path('-'):
                conflict = args.out.is_file() and os.path.samestat(os.fstat(sys.stdin.fileno()), args.out.stat())
            else:
                conflict = (args.args_file.resolve() == args.out.resolve()
                            or args.out.exists() and args.args_file.samefile(args.out))
            if conflict:
                parser.error('refusing to overwrite the input arguments')
        if args.dump_buffer is not None and args.out.exists():
            parser.error('--dump-buffer requires a new output file')
        if args.out and args.compare_abi and (
            args.out.resolve() == args.compare_abi.resolve()
            or (args.out.exists() and args.compare_abi.samefile(args.out))
        ):
            parser.error('refusing to overwrite the reference ABI')
        inputs=[path.read_bytes() for path in paths]
        if stdin:
            paths.append(args.source)
            inputs.append(sys.stdin.buffer.read())
        parts = [normalize_source(data.decode('utf-8')) for data in inputs]
        source='\n'.join(parts)
        original=source.encode('utf-8') if args.module else inputs[0]
        sources=None
        if args.module:
            sources=[(str(path),i+1) for path,part in zip(paths,parts,strict=True)
                     for i in range(part.count('\n')+1)]
        if args.action == 'specialize':
            from specialize import binding, specialize
            data = specialize(source, *binding(args.bind), proc=args.proc, target=args.target)
            if args.out:
                # Never replace an unrelated source, including via a symlink.
                with args.out.open('xb') as file:
                    file.write(data.encode())
            else:
                sys.stdout.buffer.write(data.encode())
            return
        if args.also_target:
            from proof_profile import build_many
            build_many(source, original, args, requested_simd)
            print(f'OK: {args.out / "report.json"}')
            return
        if args.profile:
            from proof_profile import Session
            with Session(reuse=False) as session:
                m,verified=compile_with_proofs(source,args.target,fuse_guards=args.fuse_guards)
        else:
            m, verified = compile_with_proofs(source, args.target, fuse_guards=args.fuse_guards,
                                              keep_going=args.keep_going,loops=args.loops)
        if args.proc:
            args.proc=m.resolve(args.proc)
        laws = {}
        if args.require_sumsq and args.action != 'build':
            from sumsq import require_sumsq
            try:
                laws = require_sumsq(m, args.require_sumsq)
            except AidError as exc:
                if args.keep_going:
                    raise ModuleErrors([exc]) from exc
                raise
        if args.action == 'build':
            from bundle import build, link_notes
            report = build(m, original, args.out, args.O, args.closed, reviewed=args.reviewed,
                           simd=args.simd, require_simd=args.require_simd, keep_scalar=args.keep_scalar,
                           loops=args.loops,require_loop=args.require_loop,explain_simd=args.explain_simd,
                           no_builtins=args.no_builtins, wasm_export=args.wasm_export,
                           require_sumsq=args.require_sumsq)
            if 'c_header_error' in report:
                print(f"warning: {report['c_header_error']}", file=sys.stderr)
            for note in link_notes(report):
                print(f'note: {note}', file=sys.stderr)
            print(f'OK: {args.out / "report.json"}')
            return
        if args.action == 'check':
            data = ('OK: ' + ', '.join(m.source_name(name) for name in m.exports) + '\n').encode()
        elif args.action == 'cost':
            from costs import report
            data = (json.dumps(report(m, args.proc),indent=2) + '\n').encode()
        elif args.action == 'prove':
            proofs = [p for p in verified if not args.proc or p.procedure == args.proc]
            if not proofs:
                raise ValueError('no matching procedure with postconditions')
            if args.profile:
                details = session.report(m, proofs, sources)
                for item in details['proofs']:
                    if item['procedure'] in laws:
                        item['sumsq'] = laws[item['procedure']]
                data=(json.dumps(details,indent=2)+'\n').encode()
            elif args.format == 'smt2':
                if len(proofs) != 1:
                    raise ValueError('select one procedure with --proc for SMT-LIB export')
                data = proofs[0].query.encode('ascii')
            else:
                summaries = []
                for proof in proofs:
                    name = m.source_name(proof.procedure)
                    row = dict(proof.summary(), procedure=name)
                    if name in laws:
                        row['sumsq'] = laws[name]
                    summaries.append(row)
                data = (json.dumps(summaries, indent=2) + '\n').encode()
        elif args.action == 'run':
            from floatmath import DecimalInput
            text = args.args
            if args.args_file is not None:
                raw = sys.stdin.buffer.read() if args.args_file == Path('-') else args.args_file.read_bytes()
                text = raw.decode('utf-8')
            inputs = json.loads(text, parse_float=DecimalInput)
            if args.dump_buffer is not None:
                from run_buffer import save
                report = save(m, args.proc, inputs, args.dump_buffer, args.out)
                print(json.dumps(report, allow_nan=False))
                return
            data = (json.dumps(run(m, args.proc, inputs), indent=2, allow_nan=False) + '\n').encode()
        elif args.action == 'abi':
            if args.compare_abi:
                from abi_peer import compare
                compare(m, args.compare_abi.read_text(encoding='utf-8'), simd=args.simd)
            data = interface(m, args.format or 'json', simd=args.simd).encode()
            if args.format in ('c','target-c'):
                from abi import c_header_warnings
                for warning in c_header_warnings(m):
                    print(f'warning: {warning}',file=sys.stderr)
        elif args.action == 'flow':
            if args.proc and args.proc not in m.procs:
                raise ValueError(f'no procedure {args.proc!r}')
            names = [args.proc] if args.proc else list(m.procs)
            graphs = [render(m.procs[name], m.graphs[name]) for name in names]
            if m.package:
                graphs=[m.package.display(text) for text in graphs]
            data = ('\n\n'.join(graphs) + '\n').encode()
        elif args.action == 'raw':
            data = m.llvm_ir(simd=args.simd is not None, loops=args.loops).encode()
        elif args.reviewed:
            from bundle import generate
            files, _ = generate(m, original, args.O, True, reviewed=True)
            data = files['module.o']
        else:
            data = emit(m.llvm_ir(simd=args.simd is not None,loops=args.loops), args.target, args.action, args.O,
                        simd=args.simd, no_builtins=args.no_builtins)
        if args.closed and not args.reviewed:
            from audit import closed
            closed(data, target=args.target, opt=args.O)
        if args.out:
            args.out.write_bytes(data)
        else:
            sys.stdout.buffer.write(data)
    except ModuleErrors as exc:
        dump_unknown(exc.errors, args.dump_unknown)
        items = [diagnostic(args.source,source,e,args.diagnostic_format,sources) for e in exc.errors]
        sys.exit('['+', '.join(items)+']' if args.diagnostic_format=='json' else '\n\n'.join(items))
    except AidError as exc:
        dump_unknown([exc], args.dump_unknown)
        sys.exit(diagnostic(args.source, source, exc, args.diagnostic_format,sources))
    except RecursionError:
        sys.exit(f'{args.source}: source nesting too deep for this prototype')
    except (ValueError, RuntimeError, OSError) as exc:
        sys.exit(f'{args.source}: {exc}')


if __name__ == '__main__':
    main()
