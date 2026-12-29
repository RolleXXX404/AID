"""Conservative SIMD evidence for checked AID bundles, using decoded object bytes."""

from __future__ import annotations

from collections import Counter
import re

from objectinfo import require


# This audit recognizes a subset of integer operations on packed lanes.
# Register saves, address arithmetic, constants and copies are insufficient.
_REGISTERS = {
    'aarch64': re.compile(r'\b[bhdsqvz]\d+\b'),
    'x86_64': re.compile(r'\b(?:[xyz]mm|mm)\d+\b|\bvzero(?:upper|all)\b'),
    'riscv64': re.compile(r'\bv\d+\b|\bvset(?:i?vli|vl)\b'),
    'wasm32': re.compile(r'^(?:v128|i(?:8x16|16x8|32x4|64x2)|f(?:32x4|64x2))\.'),
}
_PACKED = {
    'aarch64': re.compile(
        r'(?:add[pv]?|sub|mul|mla|mls|and|orr|eor|orn|bic|bsl|bit|bif|mvn|shl|[us]shr|'
        r'[us](?:shl|addl|addlp|min[pv]?|max[pv]?|sra|mull2?|mlal2?)|cm(?:eq|ge|gt|hi|hs|le|lt)|'
        r'sli|sri|zip[12]|uzp[12]|trn[12]|tbl|rev(?:16|32|64))'
    ),
    'x86_64': re.compile(
        r'v?(?:p(?:add|sub|mul|and|or|xor|sll|srl|sra|shuf|blend|unpck|min|max|cmp|abs|avg|hadd)\w*|'
        r'(?:andn?|xor|or|shuf|unpck[lh])p[sd]|perm\w+)'
    ),
    'riscv64': re.compile(
        r'v(?:add|sub|rsub|mul|macc|and|or|xor|sll|srl|sra|merge|rgather|minu?|maxu?|'
        r'red(?:sum|xor|or|and|minu?|maxu?))\.\w+'
    ),
    'wasm32': re.compile(
        r'(?:v128\.(?:and|andnot|or|xor|not|bitselect)|'
        r'i(?:8x16|16x8|32x4|64x2)\.(?:add|sub|mul|shl|shuffle|swizzle|eq|ne|'
        r'(?:shr|lt|gt|le|ge|min|max)_[us]))'
    ),
}
_LANES = re.compile(r'\bv\d+\.(?:2|4|8|16)[bhsd]\b')
_DEFINITION = re.compile(r'^define [^@]*@([^(]+)\(')
_VECTOR = re.compile(r'<(?:vscale x )?\d+ x i\d+>')
_OPERATION = re.compile(
    r' = (?:add|sub|mul|shl|lshr|ashr|and|or|xor|shufflevector|icmp|select)\b|'
    r'@llvm\.(?:vector\.reduce|[su](?:min|max))\.'
)
_SELF_CONSTANT = re.compile(
    r'v?(?:pxor|xorps|xorpd|psub[bwdq]|pcmp(?:eq|gt)[bwdq])|eor|sub|cmeq|vxor\.vv|vsub\.vv'
)


def _constant_idiom(target, opcode, text):
    """Zeroing a register or constructing an all-ones mask is insufficient."""
    if not _SELF_CONSTANT.fullmatch(opcode):
        return False
    fields = [s.strip() for s in text.partition(' ')[2].split(',')]
    # LLVM prints AT&T sources first on x86, destination first on ARM and RV.
    operands = fields[:2] if target == 'x86_64' else fields[1:3]
    return len(operands) == 2 and operands[0] == operands[1]


def machine_evidence(target, assembly):
    registers = 0
    packed = Counter()
    for _, _, text in assembly:
        if not _REGISTERS[target].search(text):
            continue
        registers += 1
        opcode = text.split(None, 1)[0]
        if _PACKED[target].fullmatch(opcode) and not _constant_idiom(target, opcode, text):
            if target != 'aarch64' or _LANES.search(text):
                packed[opcode] += 1
    return dict(instructions=len(assembly), vector_instructions=registers, packed_opcodes=dict(packed))


def _ir_evidence(ir):
    functions = {}
    current = None
    for line in ir.splitlines():
        if match := _DEFINITION.match(line):
            current = functions[match[1]] = Counter()
        elif line == '}':
            current = None
        elif current is not None and _OPERATION.search(line) and (kind := _VECTOR.search(line)):
            current[kind[0]] += 1
    return functions


def requirements(module, names, option):
    if not isinstance(names, (tuple, list)) or not all(type(name) is str and name for name in names):
        raise ValueError(f'expected a sequence of procedure names for {option}')
    requested = []
    exports = module.exports
    for name in names:
        key = module.resolve(name)
        require(key in exports, f'expected an exported procedure for {option}: {name}')
        if key not in requested:
            requested.append(key)
    return requested


def policy(module, require_simd, keep_scalar):
    from lower import protected_closure

    requested = requirements(module, require_simd, '--require-simd')
    scalar = requirements(module, keep_scalar, '--keep-scalar')
    excluded = protected_closure(list(module.graphs.items()), scalar)
    require(not excluded.intersection(requested), 'conflicting --keep-scalar and --require-simd')
    return requested, tuple(p.symbol for k, p in module.procs.items() if k in excluded)


def report(module, profile, opt, raw, target_ir, decoded, requested, kept, *, remarks=None):
    headers = {m[1]: line for line in raw.splitlines() if (m := _DEFINITION.match(line))}
    types = _ir_evidence(target_ir)
    rows = {}
    for key, proc in module.procs.items():
        name = proc.symbol
        header = headers[name]
        protected = ' noimplicitfloat' in header
        row = dict(
            name=module.source_name(key),
            protected=protected,
            kept_scalar=name in kept,
            exclusive=re.findall(r'ptr noalias %(p\d+)\b', header),
            ir_packed_types=dict(types.get(name, {})),
        )
        if name not in decoded:
            require(proc.internal, f'no object code for {name}')
            row['status'] = 'eliminated'
        else:
            row.update(decoded[name])
            if protected or name in kept:
                require(
                    not row['vector_instructions'] and not row['ir_packed_types'],
                    f'SIMD instructions in protected procedure {name}',
                )
                row['status'] = 'protected' if protected else 'scalar'
            elif row['ir_packed_types'] and row['packed_opcodes']:
                row['status'] = 'packed'
            elif row['vector_instructions']:
                row['status'] = 'registers'
            else:
                row['status'] = 'scalar'
        if remarks is not None:
            row['remarks'] = remarks['functions'].get(name, [])
        rows[name] = row
    for key in requested:
        if rows[key]['status'] != 'packed':
            msg = f'{module.target} O{opt} {profile}: no confirmed packed SIMD computation in {module.source_name(key)}'
            if remarks is not None:
                from simd_notes import describe
                msg += '. ' + describe(rows[key], opt)
            raise ValueError(msg)
    info = dict(
        profile=profile,
        vectorizers_requested=opt >= 2,
        required=requested,
        keep_scalar=list(kept),
        functions=rows,
    )
    if remarks is not None:
        info['remarks'] = {key: value for key, value in remarks.items() if key != 'functions'}
    return info
