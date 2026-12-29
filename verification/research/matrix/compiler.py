"""Admission and publication of experimental matrix implementations."""

from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from aidllvm import emit, resolve_simd
from bundle import generate
from check import compile_with_proofs
from syntax import AidError
from verification.frontend import InconclusiveRustProof, checked_ir

from .agreement import Rejected, agree
from .comparison import Reference, _compare
from .fusion import Pipeline, fuse
from .ir import Interpreter
from .law import Specification
from .proof import Proof
from .schedule import clamp_input, lower


def digest(data):
    return sha256(data).hexdigest()


@dataclass(frozen=True)
class Implementation:
    schedule: str
    opt: int
    profile: str | None
    source: str
    module: object
    raw: str
    target_ir: str
    before: Proof
    after: Proof
    vector_ops: int
    first_group: int

    def summary(self):
        return dict(
            schedule=self.schedule,
            level=self.opt,
            simd=self.profile,
            vector_operations=self.vector_ops,
            first_guard_group=self.first_group or None,
            raw=self.before.summary(),
            target=self.after.summary(),
        )


@dataclass(frozen=True)
class Checked:
    source: str
    spec: Specification
    target: str
    baseline: Implementation
    selected: Implementation
    rejected: dict | None
    requested: str
    decision: str
    reference: Reference | None = None
    pipeline: Pipeline | None = None

    def summary(self):
        law = self.spec.law
        report = dict(
            format='aid.matrix.research',
            version=1,
            name=law.name,
            target=self.target,
            source_sha256=digest(self.source.encode()),
            law_sha256=digest(self.spec.canonical().encode()),
            axes=law.axes,
            layout='row-major',
            status_width=law.status,
            views={
                name: dict(mode=v.mode, width=v.width, axes=v.axes, shape=v.shape, words=v.size)
                for name, v in law.views.items()
            },
            input_bounds=law.bounds,
            expanded_nodes=self.spec.work,
            output_bounds={
                v.name: [[c.value.low, c.value.high] for c in self.spec.cells if c.name == v.name]
                for v in law.views.values()
                if v.mode == 'edit'
            },
            postconditions=self.spec.conditions(),
            baseline=self.baseline.summary(),
            selected=self.selected.summary(),
            rejected=self.rejected,
            requested_schedule=self.requested,
            decision=self.decision,
        )
        if self.reference:
            report['reference'] = self.reference.summary(self.source)
        if self.pipeline:
            report['pipeline'] = self.pipeline.summary()
        return report


def attempt(spec, target, schedule, opt, profile, *, first_group=0, group_clamps=False):
    text = lower(spec.law, schedule, first_group=first_group, group_clamps=group_clamps)
    try:
        module, _ = compile_with_proofs(text, target)
        raw = checked_ir(text, module, True, simd=profile)
    except InconclusiveRustProof as ex:
        raise Rejected('M13', str(ex), frontend='rust', diagnostic='E74') from ex
    except AidError as ex:
        if ex.code != 'E74':
            raise
        raise Rejected('M13', str(ex), frontend='python', diagnostic='E74') from ex
    before = Interpreter(spec, target).check(raw)
    # Optimize into textual IR first. No object is emitted by the experiment
    # until both this IR and the baseline have passed translation validation.
    target_ir = emit(raw, target, 'ir', opt, simd=profile).decode('utf-8')
    interpreter = Interpreter(spec, target)
    after = interpreter.check(target_ir)
    return Implementation(
        schedule,
        opt,
        profile,
        text,
        module,
        raw,
        target_ir,
        before,
        after,
        interpreter.vector_ops,
        first_group,
    )


def compile_matrix(
    source, *, target='aarch64', opt=2, profile=None, schedule='auto', strict=False, against=None, then=None
):
    if schedule not in ('auto', 'serial', 'tile') or type(opt) is not int or opt not in range(4):
        raise ValueError('invalid matrix schedule or optimization level')
    profile = resolve_simd(target, profile)
    pipeline = fuse(source, then) if then is not None else None
    if pipeline:
        source, spec = pipeline.source, pipeline.spec
    else:
        spec = agree(source)
    # A fallback is never an alternative to proving the user's reference.
    reference = _compare(source, spec, against) if against is not None else None
    base = attempt(spec, target, 'serial', 0, None)
    mode = schedule
    decision = 'explicit'
    first_group = 0
    group_clamps = False
    if mode == 'auto':
        # A 3 x 3 u32 row contains nine words, but neither axis spans
        # a full 128-bit vector. Grouping the guards alone cost more
        # than it saved on successful calls. Keep true reductions eligible.
        wide = any(max(v.shape) >= 128 // v.width for v in spec.law.views.values())
        mode = 'tile' if opt >= 2 and wide else 'serial'
        decision = 'low-optimization' if opt < 2 else 'full-axis' if wide else 'short-axes'
        if (
            mode == 'tile'
            and target == 'aarch64'
            and profile is None
            and opt == 3
            and any(clamp_input(eq, spec.law.views[eq.dest]) for eq in spec.law.equations)
        ):
            group_clamps = True
            decision = 'group-clamps'
        if mode == 'tile' and profile == 'neon' and spec.law.guards:
            first = spec.law.views[spec.law.guards[0].checks[0][0]]
            if first.width == 32 and first.size >= 48:
                first_group = 16
                decision = 'split-first-guard'
    selected = base
    rejected = None
    if (mode, opt, profile) != ('serial', 0, None):
        try:
            selected = attempt(
                spec, target, mode, opt, profile, first_group=first_group, group_clamps=group_clamps
            )
        except Rejected as ex:
            if strict or ex.code not in ('M11', 'M12', 'M13'):
                raise
            decision = 'verified-baseline'
            rejected = dict(
                schedule=mode,
                level=opt,
                simd=profile,
                code=ex.code,
                reason=ex.message,
                detail=ex.detail,
                status={'M11': 'unsupported', 'M12': 'different', 'M13': 'unknown'}[ex.code],
            )
    return Checked(source, spec, target, base, selected, rejected, schedule, decision, reference, pipeline)


def rust_binding(law, target, profile):
    """The host wrapper needs the tested ABI as well as a matching ISA.

    The standalone AArch64 object may allocate x18, which some platforms
    reserve. The ordinary unsafe declarations remain in module.rs.
    """
    cfg = [
        f'target_arch = "{target}"',
        'target_os = "linux"',
        'target_pointer_width = "64"',
        'target_endian = "little"',
    ]
    if profile:
        feature = {'neon': 'neon', 'rvv': 'v', 'sse2': 'sse2', 'avx2': 'avx2'}[profile]
        cfg.append(f'target_feature = "{feature}"')
    raw, borrowed, args = [], [], []
    for i, view in enumerate(law.views.values()):
        edit = view.mode == 'edit'
        word = f'u{view.width}'
        row = word
        for n in reversed(view.shape):
            row = f'[{row}; {n}]'
        raw.append(f'p{i}: *{"mut" if edit else "const"} {word}')
        borrowed.append(f'p{i}: &{"mut " if edit else ""}{row}')
        args.append(f'p{i}.{"as_mut_ptr" if edit else "as_ptr"}().cast::<{word}>()')
    return f'''// Generated for the linked AID matrix object. Rows are contiguous.
#[cfg(not(all({', '.join(cfg)})))]
compile_error!("this matrix binding requires the matching 64-bit little-endian Linux ABI and ISA profile");
unsafe extern "C" {{
    #[link_name = "{law.name}"]
    fn raw_matrix({', '.join(raw)}) -> u{law.status};
}}

pub fn invoke({', '.join(borrowed)}) -> u{law.status} {{
    // SAFETY: Array extents and references satisfy the checked object layout.
    unsafe {{ raw_matrix({', '.join(args)}) }}
}}
'''


def _artifacts(checked, *, require_simd=False):
    impl = checked.selected
    if require_simd and (not impl.profile or not impl.vector_ops):
        raise Rejected('M11', 'no confirmed vector arithmetic for Math in the target IR')
    files, ordinary = generate(
        impl.module,
        impl.source.encode(),
        impl.opt,
        checked.target != 'wasm32',
        simd=impl.profile,
        require_simd=[checked.spec.law.name] if require_simd else [],
    )
    if files['raw.ll'] != impl.raw.encode() or files['target.ll'] != impl.target_ir.encode():
        raise Rejected('M10', 'backend emitted different IR after validation')
    files['source.matrix'] = checked.source.encode()
    files['law.txt'] = checked.spec.canonical().encode()
    files['contract.txt'] = ('\n'.join(checked.spec.conditions()) + '\n').encode()
    if reference := checked.reference:
        files['reference.matrix'] = reference.source.encode()
        files['reference-law.txt'] = reference.spec.canonical().encode()
        files['comparison-python.smt2'] = reference.python.script.encode('ascii')
        files['comparison-rust.smt2'] = reference.rust.script.encode('ascii')
    if pipeline := checked.pipeline:
        files['producer.matrix'] = pipeline.producer.encode()
        files['consumer.matrix'] = pipeline.consumer.encode()
        files['fusion-python.smt2'] = pipeline.python.script.encode('ascii')
        files['fusion-rust.smt2'] = pipeline.rust.script.encode('ascii')
    files['baseline.aid'] = checked.baseline.source.encode()
    files['baseline-raw.ll'] = checked.baseline.raw.encode()
    files['baseline-target.ll'] = checked.baseline.target_ir.encode()
    for prefix, unit in [('baseline', checked.baseline), ('selected', impl)]:
        files[f'{prefix}-raw.smt2'] = unit.before.script.encode('ascii')
        files[f'{prefix}-target.smt2'] = unit.after.script.encode('ascii')
    if checked.target != 'wasm32':
        files['binding.rs'] = rust_binding(checked.spec.law, checked.target, impl.profile).encode()
    # Keep the original AID report intact. A separate manifest covers every
    # matrix artifact, including the formulas that justified this selection.
    files.pop('SHA256SUMS')
    meta = checked.summary()
    # Packed checks for an input guard are not evidence of vector arithmetic
    # contributing to a stored Math word. Keep both observations side by side.
    machine = ordinary.get('simd', {}).get('functions', {}).get(checked.spec.law.name, {})
    meta['vectorization'] = dict(
        profile=impl.profile,
        math_ir_operations=impl.vector_ops,
        object_status=machine.get('status'),
        packed_opcodes=machine.get('packed_opcodes'),
        math_and_object=bool(impl.vector_ops and machine.get('status') == 'packed'),
    )
    root = Path(__file__).resolve().parent
    components = (
        '__init__.py',
        '__main__.py',
        'source.py',
        'law.py',
        'spec.rs',
        'cli.rs',
        'agreement.py',
        'comparison.py',
        'comparison.rs',
        'fusion.py',
        'schedule.py',
        'proof.py',
        'ranges.py',
        'ir.py',
        'compiler.py',
        'execute.py',
    )
    meta['experiment_sha256'] = {name: digest((root / name).read_bytes()) for name in components}
    meta.update(
        tools=ordinary['tools'],
        machine_simd=ordinary.get('simd'),
        files={k: dict(bytes=len(v), sha256=digest(v)) for k, v in files.items()},
    )
    files['matrix.json'] = (json.dumps(meta, sort_keys=True, indent=2) + '\n').encode()
    files['SHA256SUMS'] = ''.join(f'{digest(data)}  {k}\n' for k, data in sorted(files.items())).encode()
    return files


def build(source, *, require_simd=False, **options):
    """Only original text crosses this boundary. Never accept a supplied proof or IR."""
    if require_simd:
        # A scalar fallback cannot satisfy the request. Preserve the actual
        # rejection (especially UNKNOWN) instead of replacing it by a SIMD error.
        options['strict'] = True
    checked = compile_matrix(source, **options)
    return checked, _artifacts(checked, require_simd=require_simd)


def publish(source, dest, **options):
    if dest.exists() or dest.is_symlink():
        raise ValueError('choose a new build directory')
    checked, files = build(source, **options)
    dest.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=dest.parent, prefix='.matrix-build-') as name:
        tmp = Path(name)
        for key, data in files.items():
            (tmp / key).write_bytes(data)
        tmp.rename(dest)
    return checked
