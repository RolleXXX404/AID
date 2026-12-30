"""Map checked logical loads to rows. Rust emits the same raw IR from its own AST."""

from dataclasses import dataclass
import re
import subprocess

from verification.frontend import RUST

SPEC = re.compile(r'([A-Za-z_][A-Za-z_0-9]*)\.([A-Za-z_][A-Za-z_0-9]*)=([1-9][0-9]*)x([1-9][0-9]*)')
HEAD = re.compile(r'define (?:signext )?i(?:32|64) @([A-Za-z_][A-Za-z_0-9]*)\(')
ACCESS = re.compile(
    r'  %v([0-9]+) = getelementptr i(32|64), ptr %p([0-9]+), i(32|64) ([0-9]+|%[A-Za-z0-9_.]+)'
)
PARAM = re.compile(r'%p([0-9]+)\b')


@dataclass(frozen=True)
class Window:
    rows: int
    columns: int
    width: int

    def __post_init__(self):
        if (
            any(type(n) is not int or n < 1 for n in (self.rows, self.columns, self.width))
            or self.width not in (32, 64)
            or self.words > 64
            or self.columns & (self.columns - 1)
        ):
            raise ValueError('require at most 64 unsigned words and power-of-two row width')

    @property
    def words(self):
        return self.rows * self.columns

    def maximum_pitch(self, bits):
        if bits not in (32, 64):
            raise ValueError('invalid address width')
        limit = ((1 << (bits - 1)) - 1) // (self.width // 8)
        return (limit - self.columns) // (self.rows - 1) if self.rows > 1 else limit


def layout(module, requests):
    if not requests or module.package or any(p.internal or p.slices for p in module.procs.values()):
        raise ValueError('windows require explicit loans in a flat module without helpers or contiguous slices')
    selected = {}
    for raw in requests:
        match = SPEC.fullmatch(raw)
        if not match:
            raise ValueError('expected --window PROC.ARG=ROWSxCOLUMNS')
        name, arg, rows, cols = match.groups()
        proc = module.exports.get(name)
        if not proc or f'aid_window_{name}' in module.procs:
            raise ValueError(f'unknown or conflicting window entry point: {name}')
        if proc.returns or any(
            ty.kind not in ('int', 'view') or ty.record or ty.buffer or ty.domain or ty.mode == 'own'
            for _, ty in proc.params
        ):
            raise ValueError('window ABI supports only plain unsigned words and views')
        params = {token.s: (i, ty) for i, (token, ty) in enumerate(proc.params)}
        if arg not in params:
            raise ValueError(f'unknown window parameter: {arg}')
        i, ty = params[arg]
        shape = Window(int(rows), int(cols), ty.width)
        if ty.kind != 'view' or ty.mode != 'loan' or shape.words != ty.size:
            raise ValueError('window shape must match an explicit loan view')
        group = selected.setdefault(name, {})
        if i in group:
            raise ValueError(f'duplicate window {name}.{arg}')
        group[i] = shape
    return {name: dict(sorted(group.items())) for name, group in selected.items()}


def transform(raw, plan, bits):
    """Only direct GEP uses of each loan pointer are admissible."""
    if bits not in (32, 64):
        raise ValueError('invalid address width')
    lines = []
    found = set()
    active = {}
    for line in raw.splitlines():
        if line.startswith('define '):
            m = HEAD.match(line)
            active = {} if not m else plan.get(m[1], {})
            if active:
                name = m[1]
                if name in found:
                    raise ValueError('repeated function')
                found.add(name)
                for k in active:
                    if not re.search(rf'[(,] ?ptr %p{k}[,)]', line):
                        raise ValueError('unexpected original pointer type')
                prefix, suffix = line.split(')', 1)
                args = ''.join(f', i{bits} %pitch{i}' for i in active)
                line = prefix.replace(f'@{name}(', f'@aid_window_{name}(') + args + ')' + suffix
        elif line == '}':
            active = {}
        elif active and any(int(i) in active for i in PARAM.findall(line)):
            access = ACCESS.fullmatch(line)
            if not access or int(access[3]) not in active:
                raise ValueError('a window argument escaped indexed access')
            key = int(access[3])
            shape = active[key]
            if shape.width != int(access[2]):
                raise ValueError('window element type mismatch')
            counter = int(access[4])
            value = access[5]
            base = f'%win{access[1]}'
            if counter != bits:
                op = 'zext' if counter < bits else 'trunc'
                lines.append(f'  {base}.index = {op} i{counter} {value} to i{bits}')
                value = base + '.index'
            lines.extend(
                [
                    f'  {base}.row = lshr i{bits} {value}, {shape.columns.bit_length() - 1}',
                    f'  {base}.col = and i{bits} {value}, {shape.columns - 1}',
                    f'  {base}.offset = mul i{bits} {base}.row, %pitch{key}',
                    f'  {base}.word = add i{bits} {base}.offset, {base}.col',
                ]
            )
            line = f'  %v{access[1]} = getelementptr i{shape.width}, ptr %p{key}, i{bits} {base}.word'
        lines.append(line)
    if found != plan.keys():
        raise ValueError('missing selected function')
    return '\n'.join(lines) + '\n'


def crosscheck(source, module, requests, profile):
    plan = layout(module, requests)
    bits = 32 if module.target == 'wasm32' else 64
    raw = module.llvm_ir(simd=bool(profile), loops=module.loop_policy)
    lowered = transform(raw, plan, bits)
    options = module.loop_policy
    args = ['--loops=' + options] if type(options) is str else options.arguments()
    if profile:
        args.append('--simd=' + profile)
    args.extend('--window=' + s for s in requests)
    other = subprocess.run(
        [RUST, 'raw', '-', '--target', module.target, *args],
        input=source.encode(),
        capture_output=True,
        timeout=420,
    )
    if other.returncode or other.stderr:
        raise ValueError(f'Rust window validation failed: {other.stderr[:320].decode(errors="replace")}')
    if other.stdout != lowered.encode():
        raise ValueError('independent window IR mismatch')
    return plan, raw, lowered
