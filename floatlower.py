"""Ordinary strict-profile LLVM operations for explicit userspace FP procedures."""

from floatmath import PREDICATES, infinity, layout, real
from signedmath import signed

# A per-function instruction set leaves adjacent protocol code untouched.
FEATURES = {
    'aarch64': '-neon,+fp-armv8,+strict-align',
    'riscv64': '+m,+a,+f,+d',
    'x86_64': '+sse2',
    'wasm32': '',
}


def rv_abi(ir):
    # Keep LP64 even in functions where hardware F and D are available.
    # Loop metadata already occupies consecutive slots starting at zero.
    n = sum(line.startswith('!') for line in ir.splitlines())
    return ir + f'\n!llvm.module.flags = !{{!{n}}}\n!{n} = !{{i32 1, !"target-abi", !"lp64"}}\n'


def name(width):
    return {32: 'float', 64: 'double'}[width]


def llvm_type(reference):
    return name(reference.width) if real(reference.domain) else f'i{reference.width}'


def features(target, *, simd=False):
    if target == 'aarch64' and simd:
        from aidllvm import SIMD_FEATURES

        return SIMD_FEATURES['neon'][1].decode('ascii')
    return FEATURES[target]


def attributes(target, *, simd=False):
    if target == 'x86_64' and simd:
        # Inherit SSE2 or AVX2 from the selected target machine. A function
        # override of +sse2 would narrow explicit AVX2 builds to 128 bits.
        return ''
    value = features(target, simd=simd)
    return f' "target-features"="{value}"' if value else ''


def literal(w, bits):
    return f'bitcast (i{w} {bits} to {name(w)})'


def emit(out, inst):
    op, source = inst.op, inst.args[0]
    x = out.ref(source)
    w = source.width
    if op == 'to_float':
        target = inst.result.width
        if real(source.domain):
            if w == target:
                return x
            mode = 'fpext' if w < target else 'fptrunc'
        else:
            mode = 'sitofp' if signed(source.domain) else 'uitofp'
        return out.fresh(f'{mode} {out.typed(source)} to {name(target)}')
    ty = name(w)
    if op == 'neg':
        return out.fresh(f'fneg {ty} {x}')
    if op in ('abs', 'sqrt'):
        method = 'fabs' if op == 'abs' else 'sqrt'
        intrinsic = f'@llvm.{method}.f{w}'
        out.decls.add(f'declare {ty} {intrinsic}({ty})')
        return out.fresh(f'call {ty} {intrinsic}({ty} {x})')
    if op in PREDICATES:
        raw = out.fresh(f'bitcast {ty} {x} to i{w}')
        magnitude = out.fresh(f'and i{w} {raw}, {(1 << (w - 1)) - 1}')
        tiny = 1 << layout(w)[0]
        inf = infinity(w)
        if op in ('is_normal', 'is_subnormal'):
            base, stop = (tiny, inf) if op == 'is_normal' else (1, tiny)
            delta = out.fresh(f'sub i{w} {magnitude}, {base}')
            return out.fresh(f'icmp ult i{w} {delta}, {stop - base}')
        condition = {'is_finite': 'ult', 'is_nan': 'ugt', 'is_inf': 'eq', 'is_zero': 'eq'}[op]
        limit = 0 if op == 'is_zero' else inf
        return out.fresh(f'icmp {condition} i{w} {magnitude}, {limit}')
    operation = {
        '+': 'fadd',
        '-': 'fsub',
        '*': 'fmul',
        '/': 'fdiv',
        '==': 'fcmp oeq',
        '!=': 'fcmp une',
        '<': 'fcmp olt',
        '<=': 'fcmp ole',
        '>': 'fcmp ogt',
        '>=': 'fcmp oge',
    }[op]
    return out.fresh(f'{operation} {ty} {x}, {out.ref(inst.args[1])}')
