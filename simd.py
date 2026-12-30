"""Conservative SIMD evidence for checked AID bundles, using decoded object bytes."""

from __future__ import annotations

from collections import Counter
import re

from objectinfo import require


# This audit recognizes arithmetic on packed integer and floating lanes.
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
_REAL = {
    'aarch64': re.compile(r'f(?:add|sub|mul)'),
    'x86_64': re.compile(r'v?(?:add|sub|mul)p[sd]'),
    'wasm32': re.compile(r'f(?:32x4|64x2)\.(?:add|sub|mul)'),
}
_REAL_IR = re.compile(r' = (f(?:add|sub|mul)) (<(?:[2-9]|[1-9]\d+) x (?:float|double)>) ')
_SCALAR_FP = {
    'aarch64': re.compile(
        r'(?:ld[urp]*|st[urp]*|f(?:add|sub|mul|div|sqrt|mov|abs|neg|cmp[e]?|csel|cvt\w*)|[us]cvtf)'
    ),
    'x86_64': re.compile(
        r'v?(?:(?:add|sub|mul|div|sqrt|mov|min|max|u?comi|cvt\w+)s[sd]|cvtts[sd]2si\w*|mov[dq])'
    ),
}
_VECTOR = re.compile(r'<(?:vscale x )?\d+ x (?:i\d+|float|double)>')
_OPERATION = re.compile(
    r' = (?:f?add|f?sub|f?mul|shl|lshr|ashr|and|or|xor|shufflevector|icmp|select)\b|'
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


def _fp_lanes(target, opcode, text):
    """Return a signature only for decoded, multi-lane floating arithmetic."""
    if target not in _REAL or not _REAL[target].fullmatch(opcode):
        return None
    if target == 'aarch64':
        dest = re.match(r'\w+ v\d+\.(2s|4s|2d),', text)
        if not dest:
            return None
        op, lanes, double = opcode[1:], int(dest[1][0]), dest[1][1] == 'd'
    elif target == 'x86_64':
        dest = re.search(r'%([xy])mm\d+$', text)
        if not dest:
            return None
        op, double = opcode.lstrip('v')[:-2], opcode.endswith('d')
        lanes = (256 if dest[1] == 'y' else 128) // (64 if double else 32)
    else:
        op, double = opcode.split('.')[1], opcode.startswith('f64')
        lanes = 2 if double else 4
    return f'f{op} <{lanes} x {"double" if double else "float"}>'


def _scalar_fp(target, opcode, text):
    if target not in _SCALAR_FP or not _SCALAR_FP[target].fullmatch(opcode):
        return False
    if target == 'aarch64':
        return not re.search(r'\b[bhqvz]\d+\b', text)
    return not re.search(r'\b(?:[yz]mm|mm)\d+\b', text)


def machine_evidence(target, assembly):
    registers = scalar_fp = 0
    packed, floating = Counter(), Counter()
    for _, _, text in assembly:
        if not _REGISTERS[target].search(text):
            continue
        registers += 1
        opcode = text.split(None, 1)[0]
        if signature := _fp_lanes(target, opcode, text):
            floating[signature] += 1
            packed[opcode] += 1
        elif _scalar_fp(target, opcode, text):
            scalar_fp += 1
        elif _PACKED[target].fullmatch(opcode) and not _constant_idiom(target, opcode, text):
            if target != 'aarch64' or _LANES.search(text):
                packed[opcode] += 1
    result = dict(instructions=len(assembly), vector_instructions=registers, packed_opcodes=dict(packed))
    if floating:
        result['packed_fp'] = dict(floating)
    if scalar_fp:
        result['scalar_fp'] = scalar_fp
    return result


def _ir_evidence(ir, fp_ops=None):
    functions = {}
    current = None
    for line in ir.splitlines():
        if match := _DEFINITION.match(line):
            match_name = match[1]
            current = functions[match_name] = Counter()
        elif line == '}':
            current = None
        elif current is not None and _OPERATION.search(line) and (kind := _VECTOR.search(line)):
            current[kind[0]] += 1
            if fp_ops is not None and (fp := _REAL_IR.search(line)):
                fp_ops.setdefault(match_name, Counter())[f'{fp[1]} {fp[2]}'] += 1
    return functions


def matching_lanes(target, row):
    integer = any(re.search(r' x i\d+>', t) for t in row['ir_packed_types'])
    if integer and any(_PACKED[target].fullmatch(op) for op in row['packed_opcodes']):
        return True
    return bool(set(row.get('ir_fp', ())).intersection(row.get('packed_fp', ())))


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
    fp_ops = {}
    types = _ir_evidence(target_ir, fp_ops)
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
            if name in fp_ops:
                row['ir_fp'] = dict(fp_ops[name])
            if proc.fp and not protected:
                # Only an explicit FP procedure can use scalar s/d or XMM
                # instructions. Protocol closures still reject all registers.
                row['vector_instructions'] -= row.get('scalar_fp', 0)
            if protected or name in kept:
                require(
                    not row['vector_instructions'] and not row['ir_packed_types'],
                    f'SIMD instructions in protected procedure {name}',
                )
                row['status'] = 'protected' if protected else 'scalar'
            elif matching_lanes(module.target, row):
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
