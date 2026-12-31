"""Reproducible, self-describing build directories for aidc."""
from __future__ import annotations

from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import subprocess
from tempfile import TemporaryDirectory

from abi import CNameError, c_header_warnings, interface, target_info
from aidllvm import emit_bundle, resolve_simd, version
from audit import check_imports, imports
from flow import Compute, Repeat, Step, render
from lower import emit_with_proofs
from objectinfo import inspect_elf, inspect_wasm

ROOT = Path(__file__).resolve().parent
COMPILER_FILES = (
    'abi.py', 'aidc.py', 'aidllvm.py', 'aidopt.py', 'audit.py', 'bundle.py', 'check.py',
    'diagnostics.py', 'diagnostic-help.txt', 'flow.py', 'flowcheck.py', 'flowshape.py', 'lower.py', 'model.py',
    'objectinfo.py', 'postcheck.py', 'solver_bridge.py', 'reviewed.json', 'syntax.py','choices.py','namespaces.py','ownership.py',
    'signedmath.py','floatmath.py','floatproof.py','floatlower.py','casts.py',
)


def digest(data):
    return sha256(data).hexdigest()


def nm_version():
    result = subprocess.run(['nm', '--version'], env=dict(os.environ, LC_ALL='C'),
                            capture_output=True, text=True, timeout=15)
    if result.returncode or not result.stdout.strip():
        raise RuntimeError('unable to identify nm')
    return result.stdout.splitlines()[0]


def review_fingerprint(report):
    """Content identity for an exact release bundle, excluding env and the report itself."""
    spec = {name: report[name] for name in ('target', 'optimization', 'files', 'object', 'guard_fusions')}
    if 'proofs' in report:
        spec['proofs'] = report['proofs']
    if 'sumsq' in report:
        spec['sumsq'] = report['sumsq']
    return digest(json.dumps(spec, sort_keys=True, separators=(',', ':')).encode('utf-8'))


def listing_path(stem, profile):
    # Separate source and proof identities can have the same assembled listing.
    code = {'sq': 'notify', 'cq': 'completion', 'submission': 'notify', 'ack': 'completion',
            'retry_all': 'retry'}.get(stem, stem)
    return f'verification/asm/{code}.{profile}.s'


def match_review(report, files):
    funcs = report['object']['functions']
    if (not funcs or report['undefined_symbols'] or not report['require_closed']
            or any(not f['reference'] or f['stack_frame_bytes'] is None for f in funcs)):
        raise ValueError('review requires definitions, known code and stack frames for every symbol')
    table_path = ROOT / 'reviewed-builds.json'
    raw = table_path.read_bytes()
    registry = json.loads(raw)
    if (not isinstance(registry, dict) or registry.get('format') != 'aid.review'
            or registry.get('version') != 1 or not isinstance(registry.get('targets'), dict)):
        raise ValueError('invalid review registry')
    profile = report['target']['name']
    expected = registry['targets'].get(profile)
    if not isinstance(expected, dict):
        raise ValueError(f'no reviews for {profile}')
    fingerprint = review_fingerprint(report)
    matches = [stem for stem, value in expected.items() if value == fingerprint]
    if len(matches) != 1:
        raise ValueError('no unique reviewed build for these inputs and artifacts')
    stem, = matches
    expected_listing = listing_path(stem, profile)
    if (any(f['reference'] != expected_listing for f in funcs)
            or (ROOT / expected_listing).read_bytes() != files['module.s']):
        raise ValueError('reviewed assembly listing differs from this build')
    for name, metadata in report['files'].items():
        if (name not in files or len(files[name]) != metadata['bytes']
                or digest(files[name]) != metadata['sha256']):
            raise ValueError(f'reviewed artifact differs from its manifest: {name}')
    return dict(module=stem, sha256=fingerprint, registry_sha256=digest(raw))


def generate(module, source: bytes, opt: int, require_closed: bool, *,
             reviewed=False, simd=None, require_simd=(), keep_scalar=(),loops=None,require_loop=(),
             explain_simd=False, no_builtins=False, wasm_export=(), require_sumsq=()):
    try:
        module = module.for_build(source)
    except ValueError as exc:
        if reviewed:
            raise ValueError(f'no unique reviewed build: {exc}') from exc
        raise
    target = module.target
    if type(no_builtins) is not bool:
        raise ValueError('no_builtins must be a boolean')
    if reviewed and no_builtins:
        raise ValueError('--reviewed cannot be combined with --no-builtins')
    selected = resolve_simd(target, simd)
    loops=module.loop_policy if loops is None else loops
    counted = any(isinstance(b.end, (Repeat,Step)) for g in module.graphs.values() for b in g.blocks)
    if require_simd and selected is None:
        raise ValueError('--require-simd requires --simd')
    if type(explain_simd) is not bool or (explain_simd and selected is None):
        raise ValueError('--explain-simd requires --simd')
    if keep_scalar and selected is None:
        raise ValueError('--keep-scalar requires --simd')
    if require_loop and loops=='expand':
        raise ValueError('--require-loop needs a compact loop policy')
    if reviewed:
        if loops!='expand' or counted:
            raise ValueError('--reviewed requires expanded loops')
        if selected is not None:
            raise ValueError('--reviewed cannot be combined with --simd')
        if target == 'wasm32' or opt != 2:
            raise ValueError('--reviewed requires a native ELF target and O2')
        require_closed = True
    if require_closed and target == 'wasm32':
        raise ValueError('--closed requires an ELF target')
    inspect_code = None
    compiler_files = COMPILER_FILES
    laws = {}
    if require_sumsq or type(require_sumsq) not in (tuple, list):
        import sumsq
        laws = sumsq.require_sumsq(module, require_sumsq)
        if laws:
            compiler_files += ('sumsq.py',)
    if any(ty.buffer for proc in module.procs.values() for _,ty in proc.params):
        compiler_files += ('bufferproof.py',)
    if module.workspaces:
        compiler_files += ('workspaces.py',)
    backend={}
    if type(wasm_export) not in (list, tuple):
        raise ValueError('wasm_export expects a sequence of public names')
    if wasm_export:
        import wasm_host
        compiler_files += ('wasm_host.py',)
        backend['wasm_exports'] = wasm_host.select(module, wasm_export)
    if no_builtins:
        backend['no_builtins']=True
    loop_report=None
    if type(loops) is not str or loops!='expand' or counted:
        import loopir
        loopir.policy(loops)
        compiler_files+=('loopir.py',)
        loop_report=[]
        backend['loop_counts']={}
        required_loops=loopir.requirements(module,require_loop)
    if selected is not None:
        import simd as vector
        compiler_files += ('simd.py', 'reductions.py')
        if explain_simd:
            compiler_files += ('simd_notes.py',)
        decoded = {}

        def inspect_code(name, assembly):
            if name in decoded:
                raise ValueError(f'duplicate object code for {name}')
            decoded[name] = vector.machine_evidence(target, assembly)
    ir, proofs = emit_with_proofs(module.procs, module.graphs, target, simd=selected is not None,
                                 loops=loops,loop_report=loop_report,layouts=module.loop_layouts(loops))
    if selected is not None:
        requested, kept = vector.policy(module, require_simd, keep_scalar)
        backend.update(simd=selected,keep_scalar=kept)
    products = emit_bundle(ir, target, opt, **backend)
    avoided = wasm_host.lookup_tables(products) if wasm_export and opt else 0
    if avoided:
        # The host owns all addresses. Discard the entire candidate
        # and lower the same checked IR exactly once more
        # with lookup-table formation disabled on all definitions.
        backend['wasm_no_tables'] = True
        if 'loop_counts' in backend:
            backend['loop_counts'] = {}
        products = emit_bundle(ir, target, opt, **backend)
    obj = products['obj']
    flows = [render(p, module.graphs[name]) for name, p in module.procs.items()]
    files = {
        'source.aid': source,
        'abi.json': interface(module, simd=selected).encode(),
        'flow.txt': ('\n\n'.join(flows) + '\n').encode(),
        'raw.ll': ir.encode(),
        'target.ll': products['ir'],
        'module.s': products['asm'],
        'module.o': obj,
    }
    tools = dict(python=platform.python_version(), llvm=version())
    report = dict(format='aid.build', version=1, target=target_info(target, simd=selected), optimization=opt,
                  tools=tools, require_closed=require_closed,
                  compiler_sha256={f: digest((ROOT / f).read_bytes()) for f in compiler_files})
    if laws:
        report['sumsq'] = laws
    if any(p.fp for p in module.procs.values()):
        report['target']['fp_features'] = json.loads(files['abi.json'])['target']['fp_features']
    if no_builtins:
        report['no_builtins']=True
    report['guard_fusions'] = [
        dict(procedure=name, parameter=proc.params[int(test.args[0].key[1:])][0].s,
             width=test.args[0].width, maximum=test.args[1].key)
        for name, proc in module.procs.items()
        for test in module.graphs[name].blocks[0].instructions
        if isinstance(test, Compute) and test.op == 'bounded_pow2'
    ]
    if proofs:
        import solver_bridge
        tools['libz3'] = solver_bridge.version()
        report['proofs'] = [proof.summary() for proof in proofs]
        for proof in proofs:
            files[f'proof-{proof.procedure}.smt2'] = proof.query.encode('ascii')
    if target == 'wasm32':
        report['undefined_symbols'] = None
        report['object'] = inspect_wasm(obj, simd=selected, inspect_code=inspect_code)
        if wasm_export:
            wasm_host.publish(files, report, backend['wasm_exports'])
            if avoided:
                report['wasm']['avoided_lookup_tables'] = avoided
    else:
        references = json.loads((ROOT / 'reviewed.json').read_text(encoding='utf-8'))
        undefined = imports(obj)
        if require_closed:
            check_imports(undefined, target=target, opt=opt)
        report['undefined_symbols'] = [line.split()[-1] for line in undefined.splitlines()]
        tools['nm'] = nm_version()
        fp_symbols = frozenset(p.symbol for p in module.procs.values() if p.fp)
        meta, listing = inspect_elf(obj, target, references, simd=selected, inspect_code=inspect_code,
                                    fp_symbols=fp_symbols)
        exported = [s['name'] for s in meta['functions'] if s['global_symbol']]
        if sorted(exported) != sorted(module.exports):
            raise ValueError('ELF function exports disagree with checked module')
        report['object'] = meta
        files['disassembly.txt'] = listing.encode()
        files['module.rs'] = interface(module, 'rust').encode()
        try:
            files['module.h'] = interface(module, 'c').encode()
            if warnings := list(c_header_warnings(module)):
                report['c_header_warnings'] = warnings
        except CNameError as error:
            report['c_header_error'] = str(error)

    if loop_report is not None:
        report['loops']=loopir.report(module,loops,loop_report,backend['loop_counts'],required_loops)
    if selected is not None:
        remarks=None
        if explain_simd:
            from simd_notes import collect
            remarks=collect(ir, target, opt, selected, kept, products,
                            {p.symbol for p in module.procs.values()}, no_builtins=no_builtins,
                            wasm_exports=backend.get('wasm_exports', ()),
                            wasm_no_tables=backend.get('wasm_no_tables', False))
        report['simd'] = vector.report(module, selected, opt, ir, products['ir'].decode('utf-8'),
                                       decoded, requested, kept, remarks=remarks)
    report['files'] = {name: dict(bytes=len(data), sha256=digest(data))
                       for name, data in files.items()}
    if reviewed:
        report['review'] = match_review(report, files)
    files['report.json'] = (json.dumps(report, indent=2, sort_keys=True) + '\n').encode()
    files['SHA256SUMS'] = ''.join(f'{digest(data)}  {name}\n' for name, data in sorted(files.items())).encode()
    return files, report


def link_notes(report):
    """Report dependencies in the emitted object. The source alone cannot predict them."""
    target = report['target']['name']
    profile = f"{target} O{report['optimization']}"
    for warning in report.get('c_header_warnings', ()):
        yield f"{profile} {warning}"
    if 'loops' in report:
        info=report['loops']
        edges=info['backedges']
        yield (f"{profile} {info['policy']} loops: reachable backedges "
               f"raw={sum(edges['raw'].values())}, target={sum(edges['target'].values())}")
    if 'simd' in report:
        info = report['simd']
        packed = [row['name'] for row in info['functions'].values() if row['status'] == 'packed']
        yield f"{profile} {info['profile']} confirmed SIMD in {', '.join(packed) if packed else 'no functions'}"
        if 'remarks' in info:
            from simd_notes import describe
            for row in info['functions'].values():
                yield f"{row['name']} {describe(row, report['optimization'])}"
    if target != 'wasm32':
        if report['undefined_symbols']:
            yield f"{profile} requires external symbols {', '.join(report['undefined_symbols'])}"
        return
    if 'wasm' in report:
        exports = ', '.join(item['name'] for item in report['wasm']['exports'])
        yield f"{profile} module.wasm exports {exports}, memory supplied by env.__linear_memory"
        if count := report['wasm'].get('avoided_lookup_tables'):
            yield f"{profile} avoided {count} private lookup table(s), zero bytes reserved in caller memory"
    for item in report['object']['imports']:
        if (item['kind'], item['module'], item['name']) != ('memory', 'env', '__linear_memory'):
            name = json.dumps(f"{item['module']}.{item['name']}")
            yield f"{profile} requires imported {item['kind']} {name}"
    labels = {11: 'Data', 12: 'DataCount'}
    data = [
        f"{labels[s['id']]} (id={s['id']}, bytes={s['bytes']})"
        for s in report['object']['sections'] if s['id'] in labels
    ]
    if data:
        yield f"{profile} needs a linker that handles {', '.join(data)}"


def build(module, source: bytes, target_dir: Path, opt: int, require_closed: bool, *,
          reviewed=False, simd=None, require_simd=(), keep_scalar=(),loops=None,require_loop=(),
          explain_simd=False, no_builtins=False, wasm_export=(), require_sumsq=()):
    """Publish only after all emission and checks have succeeded."""
    if target_dir.exists() or target_dir.is_symlink():
        raise ValueError(f'output already exists: {target_dir}. Choose a new build directory')
    files, report = generate(module, source, opt, require_closed, reviewed=reviewed,
                             simd=simd, require_simd=require_simd, keep_scalar=keep_scalar,
                             loops=loops,require_loop=require_loop,explain_simd=explain_simd,
                             no_builtins=no_builtins, wasm_export=wasm_export,
                             require_sumsq=require_sumsq)
    target_dir.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix='.aid-build-', dir=target_dir.parent) as tmp:
        path = Path(tmp)
        for name, data in files.items():
            (path / name).write_bytes(data)
        path.rename(target_dir)
    return report
