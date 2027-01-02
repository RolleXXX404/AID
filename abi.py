"""One physical calling convention shared by LLVM, JSON, C11 and Rust declarations."""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import json

from aidllvm import TARGETS, target_profile
from syntax import Domain, Procedure, Record
from signedmath import signed
from floatmath import real, unpack
from floatlower import features as fp_features, name as fp_name
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from workspaces import Layout

FORMAT_VERSION = 1
CALLING_CONVENTION = {
    'aarch64': 'AAPCS64',
    'riscv64': 'LP64',
    'x86_64': 'System V AMD64',
    'wasm32': 'wasm32',
}


def extension(width, target):
    if width == 1:
        return None if target == 'aarch64' else 'zeroext'
    return 'signext' if width == 32 and target == 'riscv64' else None


def word_type(width, domain):
    if width == 1:
        return 'bool'
    return domain.name.s if signed(domain) or real(domain) else f'u{width}'


def c_type(width, domain):
    if width == 1:
        return '_Bool'
    if real(domain):
        return fp_name(width)
    if signed(domain):
        return f'int{width}_t'
    return 'Aid_' + domain.name.s if domain else f'uint{width}_t'


def rust_type(width, domain):
    if width == 1:
        return 'bool'
    if signed(domain) or real(domain):
        return domain.name.s
    return 'Aid_' + domain.name.s if domain else f'u{width}'


@dataclass(frozen=True)
class Argument:
    name: str
    source: str
    role: str
    width: int  # scalar or element width, never the address width
    count: int = 1
    record: Record | Layout | None = None
    domain: Domain | None = None
    block: bool = False

    @property
    def indirect(self):
        return self.role not in ('value', 'next')

    @property
    def writable(self):
        return self.role in ('row', 'tail', 'head','own','edit')

    @property
    def atomic(self):
        return self.role in ('signal', 'tail', 'head')

    def llvm(self, target, *, exclusive_views=False):
        if not self.indirect and real(self.domain):
            return f'{fp_name(self.width)} %{self.name}'
        ty = 'ptr' if self.indirect else f'i{self.width}'
        if exclusive_views and self.role in ('edit', 'own'):
            ty += ' noalias'
        if not self.indirect and (ext := extension(self.width, target)):
            ty += ' ' + ext
        return f'{ty} %{self.name}'

    def descriptor(self, target):
        result = dict(name=self.name, source=self.source, role=self.role)
        if self.record:
            count = self.count if self.block else 1
            result.update(
                type='pointer',
                element=self.record.name.s,
                count=count,
                alignment=self.record.alignment,
                bytes=self.record.size * count,
                writable=self.writable,
                atomic=False,
            )
        elif self.indirect:
            result.update(type='pointer', element=word_type(self.width, self.domain), count=self.count,
                          alignment=self.width // 8, bytes=self.count * self.width // 8,
                          writable=self.writable, atomic=self.atomic)
        else:
            result.update(type=word_type(self.width, self.domain),
                          extension=None if real(self.domain) else extension(self.width, target))
            if self.domain and not signed(self.domain) and not real(self.domain):
                result['domain'] = self.domain.name.s
        return result

    def c(self):
        ty = 'Aid_' + self.record.name.s if self.record else c_type(self.width, self.domain)
        if not self.indirect:
            return f'{ty} {self.name}'
        qualifiers = ('' if self.writable else 'const ') + ('_Atomic ' if self.atomic else '')
        return f'{qualifiers}{ty} *{self.name}'

    def rust(self):
        prefix = ''
        if self.indirect:
            prefix = '*mut ' if self.writable else '*const '
        ty = 'Aid_' + self.record.name.s if self.record else rust_type(self.width, self.domain)
        return f'{self.name}: {prefix}{ty}'


def arguments(proc: Procedure):
    remaining = 0
    groups = {g.first:g for g in proc.workspaces} if not proc.internal and proc.workspaces else None
    for i, (name, ty) in enumerate(proc.params):
        if remaining:
            remaining -= 1
            continue
        key = f'p{i}'
        if groups and (group := groups.get(i)):
            remaining = len(group.layout.fields)-1
            yield Argument(key,group.name.s,group.mode,ty.width,record=group.layout)
        elif ty.kind in ('slot', 'receipt'):
            cursor = 'tail' if ty.kind == 'slot' else 'head'
            role = 'row' if ty.kind == 'slot' else 'receipt'
            yield Argument(key, name.s, role, ty.width, ty.size, ty.record)
            yield Argument(key + cursor, name.s, cursor, 32)
            yield Argument(key + 'next', name.s, 'next', 32)
        else:
            role = 'value' if ty.kind == 'int' else ty.mode or ty.kind
            yield Argument(key, name.s, role, ty.width, ty.size, ty.record, ty.domain, ty.block)


def target_info(target, *, simd=None):
    profile = target_profile(target, simd)
    return dict(name=target, triple=profile.triple.decode(), cpu=profile.cpu.decode(),
                features=profile.features.decode().split(',') if profile.features else [],
                relocation='pic' if profile.reloc == 2 else 'static',
                calling_convention=CALLING_CONVENTION[target], endian='little',
                pointer_bits=32 if target == 'wasm32' else 64,
                object_format='wasm' if target == 'wasm32' else 'elf64')


def workspace_descriptor(layout):
    items = []
    for member in layout.fields:
        ty = member.ty
        element = ty.record.name.s if ty.record else word_type(ty.width,ty.domain)
        items.append(dict(name=member.name.s, kind='buffer', element=element, count=ty.size,
                          access=ty.mode, offset=member.offset, alignment=member.alignment, bytes=member.size))
    return dict(name=layout.name.s, bytes=layout.size, alignment=layout.alignment, fields=items)


def describe(module, *, simd=None):
    target = module.target
    supported = list(TARGETS)
    procedures = []
    for proc in module.procs.values():
        params = []
        for token, ty in proc.params:
            item = dict(name=token.s, kind=ty.kind, width=ty.width)
            if ty.buffer:
                item['kind'] = 'buffer'
            if ty.mode:
                item['access']=ty.mode
            if ty.record:
                del item['width']
                item['record'] = ty.record.name.s
                if ty.block:
                    item['count'] = ty.size
            elif ty.width == 1:
                item['type'] = 'bool'
            elif signed(ty.domain) or real(ty.domain):
                item['type'] = ty.domain.name.s
                if ty.kind == 'view':
                    item['count'] = ty.size
            elif ty.domain:
                item['domain'] = ty.domain.name.s
            elif ty.kind in ('view', 'slot', 'receipt'):
                item['count'] = ty.size
            if ty.kind in ('slot', 'receipt', 'signal') and 'wasm32' in supported:
                supported.remove('wasm32')
            params.append(item)
        effects = []
        for op, name, code in proc.effects:
            item = dict(effect=op.s, parameter=name.s)
            if op.s == 'write' and name.s in proc.write_fields:
                item['fields'] = proc.field_names(name.s)
            if code is not None:
                # A u64 success code must survive JSON clients that use IEEE 754 numbers.
                success = str(bool(code)).lower() if proc.result == 1 else str(code)
                item.update(success=success, ordering='release')
                if proc.returns and not signed(proc.returns):
                    item['variant'] = proc.returns.label(code)
            if op.s == 'acquire':
                item['ordering'] = 'acquire'
            effects.append(item)
        procedures.append(dict(
            symbol=proc.name.s, parameters=params, effects=effects,
            arguments=[a.descriptor(target) for a in arguments(proc)],
            result=dict(type=word_type(proc.result, proc.returns),
                        extension=None if real(proc.returns) else extension(proc.result, target))))
        if proc.fp:
            procedures[-1]['fp'] = 'ieee-rne'
        if proc.compute:
            procedures[-1]['execution_profile'] = 'compute'
        if proc.workspaces:
            procedures[-1]['workspaces'] = [
                dict(name=g.name.s, layout=g.layout.name.s, access=g.mode, first=g.first,
                     count=len(g.layout.fields)) for g in proc.workspaces
            ]
        if proc.order:
            procedures[-1]['completion_order'] = [name.s for name in proc.order]
            procedures[-1]['group_atomic'] = False
        if proc.returns and not signed(proc.returns) and not real(proc.returns):
            procedures[-1]['result']['domain'] = proc.returns.name.s
        if proc.ensures:
            from postcheck import render_clause
            procedures[-1]['ensures'] = [render_clause(x, proc) for x in proc.ensures]
        if proc.internal:
            from postcheck import render_clause

            procedures[-1].update(internal=True, requires=[render_clause(x, proc) for x in proc.requires])
            if proc.effectful:
                procedures[-1]['effectful'] = True
        if proc.loops:
            procedures[-1]['loops'] = [
                dict(
                    line=line, index=index, start=lo, limit=hi, dynamic=dynamic, maximum_iterations=hi - lo
                )
                for line, index, lo, hi, dynamic in proc.loops
            ]
        if proc.retries:
            procedures[-1]['retries'] = [
                dict(
                    line=line,
                    minimum_attempts=1,
                    maximum_attempts=limit,
                    repeat_when=True,
                    exhausted='terminal',
                )
                for line, limit in proc.retries
            ]
        if proc.loop_labels:
            procedures[-1]['loop_labels'] = {
                name: dict(line=t.line, column=t.col, kind=t.s) for name, t in proc.loop_labels.items()
            }
    wires = [dict(name=w.name.s, width=w.width,
                  fields=[dict(name=f.name.s, start=f.start, end=f.end, reserved=f.name.s == '_')
                          for f in w.fields])
             for w in module.wires.values()]
    data = dict(format='aid.module', version=FORMAT_VERSION, target=target_info(target, simd=simd),
                supported_targets=supported, procedures=procedures, wires=wires)
    if module.constants or module.domains or module.records or any(p.order or p.ensures for p in module.procs.values()):
        data['version'] = 2
    if any(p.internal for p in module.procs.values()):
        from flow import Compute
        from flowcheck import call_budget
        budgets={}
        for item in procedures:
            graph=module.graphs[item['symbol']]
            depth,work=call_budget(graph,budgets,module.procs[item['symbol']].call_limit)
            budgets[item['symbol']]=(depth,work)
            item['call_depth']=depth
            item['call_limit']=work
            item['calls']=[dict(function=inst.resource,line=inst.token.line,column=inst.token.col)
                           for block in graph.blocks for inst in block.instructions
                           if isinstance(inst,Compute) and inst.op=='call']
        data['version'] = 3
        data['functions'] = [item for item in procedures if item.get('internal')]
        data['procedures'] = [item for item in procedures if not item.get('internal')]
    if any(p.loops or p.retries for p in module.procs.values()):
        data['version']=3
    if module.constants:
        data['constants'] = [dict(name=c.name.s, type=c.domain.name.s if c.domain else word_type(c.width, None),
                                  value=str(bool(c.value)).lower() if c.width == 1 else str(c.value))
                             for c in module.constants.values()]
        for const, item in zip(module.constants.values(), data['constants'], strict=True):
            if real(const.domain):
                item.update(value=repr(unpack(const.value,const.width)),bits=f'0x{const.value:0{const.width//4}x}')
    if module.domains:
        if any(d.address or d.value_class for d in module.domains.values()):
            data['version'] = 3
        data['domains'] = [dict(name=d.name.s, kind=d.kind, representation=f'u{d.width}',
                                variants=[dict(name=t.s, code=str(v)) for t,v in d.variants])
                           for d in module.domains.values()]
        for item,domain in zip(data['domains'],module.domains.values(),strict=True):
            if domain.value_class:
                del item['variants']
                item.update(member=domain.member, minimum=str(domain.low),maximum=str(domain.high))
    if module.records:
        data['records'] = [dict(name=rec.name.s, bytes=rec.size, alignment=rec.alignment,
                                zero_padding=[dict(offset=i, bytes=4) for i in rec.padding],
                                fields=[dict(name=m.name.s, offset=m.offset, bytes=m.width//8,
                                             type=m.domain.name.s if m.domain else f'u{m.width}')
                                        for m in rec.fields]) for rec in module.records.values()]
        for description, rec in zip(data['records'],module.records.values(),strict=True):
            if rec.fixed:
                description['layout'] = 'fixed'
                data['version'] = 3
    if module.package:
        data['version']=3
        data['modules']=list(module.package.scopes)
        data['names']=[dict(qualified=s.qualified,symbol=s.key,public=s.public,kind=s.kind)
                       for s in module.package.symbols.values()]
        for item in [*data['procedures'], *data.get('functions',[])]:
            item['qualified']=module.source_name(item['symbol'])
    if any(p.aliases or any(ty.mode for _,ty in p.params) for p in module.procs.values()):
        data['version']=3
    if any(p.fp for p in module.procs.values()):
        data['version'] = 4
        features = fp_features(target, simd=simd is not None)
        data['target']['fp_features'] = features.split(',') if features else []
    if any(ty.block for p in module.procs.values() for _, ty in p.params):
        data['version'] = 5
    if any(ty.buffer for p in module.procs.values() for _, ty in p.params):
        data['version'] = 6
    if groups := module.workspaces:
        data['version'] = 7
        data['workspaces'] = [workspace_descriptor(layout) for layout in groups.values()]
    if any(c.width == 1 for c in module.constants.values()) or any(
        p.result == 1 or any(ty.width == 1 for _, ty in p.params) for p in module.procs.values()
    ):
        data['version'] = 8
    return data


C_RESERVED = set('''auto break case char const continue default do double else enum extern float for
goto if inline int long register restrict return short signed sizeof static struct switch typedef
union unsigned void volatile while _Alignas _Alignof _Atomic _Bool _Complex _Generic _Imaginary
_Noreturn _Static_assert _Thread_local uint8_t uint16_t uint32_t uint64_t int8_t int16_t int32_t
int64_t intptr_t uintptr_t intmax_t uintmax_t'''.split())
RUST_RESERVED = set('''as break const continue crate else enum extern false fn for if impl in let loop
match mod move mut pub ref return self Self static struct super trait true type unsafe use where
while async await dyn abstract become box do final macro override priv typeof unsized virtual yield
try gen _'''.split())


def annotations(proc):
    if proc.fp:
        yield 'IEEE binary32/64, nearest ties to even, gradual underflow, traps disabled'
    if proc.ensures:
        from postcheck import render_clause
        for clause in proc.ensures:
            yield 'ensures ' + render_clause(clause, proc)
    if proc.order:
        yield 'disjoint endpoints, ordered releases (not group-atomic): ' + ', '.join(n.s for n in proc.order)
    for group in proc.workspaces:
        access = 'exclusive' if group.mode=='edit' else 'shared'
        yield f'{group.name.s} requires one {access} {group.layout.name.s} allocation of {group.layout.size} bytes'
    for name, ty in proc.params:
        if ty.record:
            rec = ty.record
            if ty.block:
                yield f'{name.s}: {ty.size} consecutive {rec.name.s} records, stride {rec.size} bytes, alignment {rec.alignment}'
            else:
                yield f'{name.s}: {ty.kind} of {rec.name.s}, {rec.size} bytes, alignment {rec.alignment}'
            if ty.kind != 'slot':
                for member in rec.fields:
                    if member.domain and member.domain.value_class:
                        yield f'{name.s}.{member.name.s} requires {member.domain.low}..{member.domain.high}'
                    elif member.domain and not member.domain.address and not (signed(member.domain) or real(member.domain)):
                        yield f'{name.s}.{member.name.s} must be a declared {member.domain.name.s} code'
        if ty.domain and ty.domain.value_class:
            yield f'{name.s} requires {ty.domain.low}..{ty.domain.high} ({ty.domain.name.s})'
        elif ty.domain and ty.domain.address:
            yield f'{name.s} is an address in {ty.domain.name.s} and grants no memory access'
        elif ty.domain and not (signed(ty.domain) or real(ty.domain)):
            yield f'{name.s} must be a declared {ty.domain.name.s} code'
        if ty.writable:
            yield f'{name.s} requires an initialized exclusive object disjoint from all other arguments'
            if ty.mode=='own':
                yield f'drop ends the right to {name.s} without freeing its backing storage'
        elif ty.block:
            yield f'{name.s} requires {ty.size} stable, initialized records'
        elif ty.record and ty.kind == 'view':
            yield f'{name.s} requires one stable, initialized record'
        elif ty.record and ty.kind == 'slot':
            yield f'{name.s} requires one exclusive record and a separate atomic u32 tail'
        elif ty.record and ty.kind == 'receipt':
            yield f'{name.s} requires one stable record and a separate atomic u32 head'
        elif ty.kind == 'view':
            yield f'{name.s} requires {ty.size} stable initialized {word_type(ty.width, ty.domain)} words'
        elif ty.kind == 'slot':
            yield f'{name.s} requires {ty.size} exclusive u{ty.width} words and a separate atomic u32 tail'
        elif ty.kind == 'receipt':
            yield f'{name.s} requires {ty.size} stable readable u{ty.width} words and a separate atomic u32 head'
        elif ty.kind == 'signal':
            yield f'{name.s} requires an aligned atomic u{ty.width} for acquire loads'
    for effect, name, code in proc.effects:
        if effect.s == 'publish':
            yield f'return {code} publishes {name.s} with release ordering, other codes cancel'
        elif effect.s == 'consume':
            yield f'return {code} advances {name.s} with release ordering, other codes retain the entry'


class CNameError(ValueError):
    """The exported symbol cannot be declared as-is in a C11 header."""


def field_names(tokens, reserved):
    used = {t.s for t in tokens}
    for token in tokens:
        key = token.s
        if key in reserved or key.startswith('_'):
            key = 'aid_' + key
            while key in used:
                key += '_'
            used.add(key)
        yield key


def record_parts(record, names):
    """Insert explicit byte arrays only for fixed layouts. Keep v2 ABI text stable."""
    cursor = 0
    used = set(names)
    def gap_name():
        name = f'aid_gap_{cursor}'
        while name in used:
            name += '_'
        used.add(name)
        return name
    for member,key in zip(record.fields, names,strict=True):
        if record.fixed and cursor < member.offset:
            yield gap_name(),None,member.offset-cursor
        yield key,member,member.width//8
        cursor = member.offset + member.width//8
    if record.fixed and cursor < record.size:
        yield gap_name(),None,record.size-cursor


def c_types(module):
    names = set(module.procs)
    def unique(key):
        if key in names:
            raise CNameError(f'{key!r} collides with another C declaration')
        names.add(key)
        return key

    for d in module.domains.values():
        if not module.visible(d.name.s):continue
        ty = unique(f'Aid_{d.name.s}')
        yield f'typedef uint{d.width}_t {ty};'
        if d.address:
            continue
        if d.value_class:
            fn=unique(f'Aid_valid_{d.name.s}')
            checks=[]
            if d.low:
                checks.append(f'value >= UINT{d.width}_C({d.low})')
            if d.high!=(1<<d.width)-1:
                checks.append(f'value <= UINT{d.width}_C({d.high})')
            term=' && '.join(checks) or '((void)value, 1)'
            yield f'static inline int {fn}({ty} value) {{ return {term}; }}'
            continue
        for token, value in d.variants:
            key = unique(f'{ty}_{token.s}')
            yield f'#define {key} (({ty})UINT{d.width}_C({value}))'
        fn = unique(f'Aid_valid_{d.name.s}')
        allowed = ' || '.join(f'value == {ty}_{t.s}' for t,_ in d.variants)
        yield f'static inline int {fn}({ty} value) {{ return {allowed}; }}'
    for c in module.constants.values():
        if not module.visible(c.name.s):continue
        key = unique(f'Aid_const_{c.name.s}')
        if c.width == 1:
            yield f'#define {key} ((_Bool){c.value})'
        elif real(c.domain):
            suffix = 'f' if c.width == 32 else ''
            yield f'#define {key} ({unpack(c.value,c.width).hex()}{suffix})'
        elif signed(c.domain):
            value = (f'INT{c.width}_MIN' if c.value == c.domain.low
                     else ('-' if c.value < 0 else '') + f'INT{c.width}_C({abs(c.value)})')
            yield f'#define {key} ({value})'
        else:
            yield f'#define {key} UINT{c.width}_C({c.value})'
    for rec in module.records.values():
        if not module.visible(rec.name.s):continue
        ty = unique(f'Aid_{rec.name.s}')
        names_c = list(field_names([m.name for m in rec.fields], C_RESERVED))
        yield f'typedef struct {ty} {{'
        for i,(key,field,count) in enumerate(record_parts(rec,names_c)):
            prefix = f'_Alignas({rec.alignment}) ' if not i and rec.fixed else ''
            if field is None:
                yield f'    {prefix}unsigned char {key}[{count}];'
                continue
            member = c_type(field.width, field.domain)
            yield f'    {prefix}{member} {key};'
        yield f'}} {ty};'
        yield f'_Static_assert(sizeof({ty}) == {rec.size} && _Alignof({ty}) == {rec.alignment}, "{ty} layout");'
        for field, key in zip(rec.fields, names_c, strict=True):
            yield f'_Static_assert(offsetof({ty}, {key}) == {field.offset}, "{ty}.{key} offset");'
    for layout in module.workspaces.values():
        if not module.visible(layout.name.s):
            continue
        ty = unique(f'Aid_{layout.name.s}')
        keys = list(field_names([f.name for f in layout.fields],C_RESERVED))
        yield f'typedef struct {ty} {{'
        for key,field in zip(keys,layout.fields,strict=True):
            t = field.ty
            element = 'Aid_' + t.record.name.s if t.record else c_type(t.width,t.domain)
            yield f'    {element} {key}[{t.size}];'
        yield f'}} {ty};'
        yield f'_Static_assert(sizeof({ty}) == {layout.size} && _Alignof({ty}) == {layout.alignment}, "{ty} layout");'
        for key,field in zip(keys,layout.fields,strict=True):
            yield f'_Static_assert(offsetof({ty}, {key}) == {field.offset}, "{ty}.{key} offset");'


# Functions declared by the C11 standard I/O header. A standalone client
# can still generate a header. Only report an integration hazard, without
# silently changing the external name or calling convention.
STDIO_FUNCTIONS = frozenset('''
remove rename tmpfile tmpnam fclose fflush fopen freopen setbuf setvbuf
fprintf fscanf printf scanf snprintf sprintf sscanf vfprintf vfscanf vprintf
vscanf vsnprintf vsprintf vsscanf fgetc fgets fputc fputs getc getchar putc
putchar puts ungetc fread fwrite fgetpos fseek fsetpos ftell rewind clearerr
feof ferror perror
'''.split())


def c_header_warnings(module):
    for proc in module.exports.values():
        symbol = proc.name.s
        if symbol in STDIO_FUNCTIONS:
            yield (f"export {symbol!r} can conflict with <stdio.h>. "
                   "Choose a distinct AID procedure name when linking with the C library.")


def c_header(module, *, guest=False):
    if guest != (module.target == 'wasm32'):
        raise ValueError('wasm32 requires a guest interface, use --format target-c')
    declarations = []
    atomic_widths = set()
    for proc in module.exports.values():
        symbol = proc.name.s
        if symbol in C_RESERVED or symbol.startswith(('_', 'atomic_', 'memory_order_')):
            raise CNameError(f'{symbol!r} is reserved in C headers, rename the exported procedure')
        args = list(arguments(proc))
        atomic_widths.update(a.width for a in args if a.atomic)
        params = ', '.join(a.c() for a in args) or 'void'
        declarations.extend(f'/* {line} */' for line in annotations(proc))
        ret = c_type(proc.result, proc.returns)
        declarations.append(f'extern {ret} {symbol}({params});')
    body = ['#include <stdint.h>']
    if any(p.fp for p in module.procs.values()):
        body.extend(['#include <float.h>',
            '_Static_assert(FLT_RADIX == 2 && FLT_MANT_DIG == 24 && sizeof(float) == 4 && FLT_MAX_EXP == 128, "AID f32 ABI");',
            '_Static_assert(DBL_MANT_DIG == 53 && sizeof(double) == 8 && DBL_MAX_EXP == 1024, "AID f64 ABI");'])
    if atomic_widths:
        body.append('#include <stdatomic.h>')
    if module.records or module.workspaces:
        body.append('#include <stddef.h>')
    body.extend(c_types(module))
    if guest:
        if atomic_widths:
            raise ValueError('atomic endpoints cannot be declared for a wasm32 guest')
        body.extend([
            '#ifndef __wasm32__',
            '#error "AID guest declarations require a wasm32 compiler"',
            '#endif',
            '_Static_assert(sizeof(void *) == 4, "AID guest requires 32-bit pointers");',
        ])
    else:
        body.append('_Static_assert(sizeof(void *) == 8, "AID requires 64-bit pointers");')
    for w in sorted(atomic_widths):
        body.append(f'_Static_assert(sizeof(_Atomic uint{w}_t) == {w // 8} && '
                    f'_Alignof(_Atomic uint{w}_t) >= {w // 8}, "AID atomic u{w} ABI");')
    body.extend(['', *declarations])
    content = '\n'.join(body)
    guard = 'AID_HEADER_' + sha256(content.encode()).hexdigest()[:16].upper()
    return f'#ifndef {guard}\n#define {guard}\n{content}\n#endif\n'


def rust_declarations(module):
    lines = []
    generated = {f'Aid_{k}' for k in module.domains} | {f'Aid_const_{k}' for k in module.constants}
    if len(generated) != len(module.domains) + len(module.constants):
        raise ValueError('colliding names in Rust domain and constant declarations')
    used = set(module.procs) | generated
    for d in module.domains.values():
        if not module.visible(d.name.s):continue
        name = f'Aid_{d.name.s}'
        if d.value_class:
            lines += ['#[allow(non_camel_case_types)]', '#[repr(transparent)]',
                      '#[derive(Clone, Copy, PartialEq, Eq, Debug)]',f'pub struct {name}(pub u{d.width});',
                      '#[allow(dead_code)]',f'impl {name} {{',
                      f'    pub const fn is_valid(self) -> bool {{ matches!(self.0, {d.low}..={d.high}) }}',
                      f'    pub const fn new(value: u{d.width}) -> ::core::option::Option<Self> {{',
                      '        if Self(value).is_valid() { ::core::option::Option::Some(Self(value)) }',
                      '        else { ::core::option::Option::None }','    }','}']
            continue
        if d.address:
            lines += ['#[allow(non_camel_case_types)]', '#[repr(transparent)]',
                      '#[derive(Clone, Copy, PartialEq, Eq, Debug)]',f'pub struct {name}(pub u{d.width});']
            continue
        lines += ['#[allow(non_camel_case_types)]', '#[repr(transparent)]',
                  '#[derive(Clone, Copy, PartialEq, Eq, Debug)]',
                  f'pub struct {name}(pub u{d.width});',
                  '#[allow(non_upper_case_globals, dead_code)]', f'impl {name} {{']
        reserved = RUST_RESERVED | {'is_valid', 'from_code'}
        for key, (_, value) in zip(field_names([t for t, _ in d.variants], reserved),
                                   d.variants, strict=True):
            lines.append(f'    pub const {key}: Self = Self({value});')
        patterns = ' | '.join(str(v) for _,v in d.variants)
        lines += [f'    pub const fn is_valid(self) -> bool {{ matches!(self.0, {patterns}) }}',
                  f'    pub const fn from_code(value: u{d.width}) -> ::core::option::Option<Self> {{',
                  '        if Self(value).is_valid() { ::core::option::Option::Some(Self(value)) }',
                  '        else { ::core::option::Option::None }',
                  '    }']
        lines.append('}')
    for c in module.constants.values():
        if not module.visible(c.name.s):continue
        ty = rust_type(c.width, c.domain)
        value = f'{ty}({c.value})' if c.domain and not signed(c.domain) else str(c.value)
        if c.width == 1:
            value = str(bool(c.value)).lower()
        if real(c.domain):
            value = f'{ty}::from_bits({c.value})'
        lines += ['#[allow(non_upper_case_globals)]', f'pub const Aid_const_{c.name.s}: {ty} = {value};']
    for rec in module.records.values():
        if not module.visible(rec.name.s):continue
        name = f'Aid_{rec.name.s}'
        names_rs = list(field_names([m.name for m in rec.fields], RUST_RESERVED))
        layout = f'#[repr(C, align({rec.alignment}))]' if rec.fixed else '#[repr(C)]'
        lines += ['#[allow(non_camel_case_types, non_snake_case)]',layout,f'pub struct {name} {{']
        for key,field,count in record_parts(rec,names_rs):
            if field is None:
                lines.append(f'    pub {key}: [u8; {count}],')
                continue
            ty = rust_type(field.width, field.domain)
            lines.append(f'    pub {key}: {ty},')
        lines += ['}', 'const _: () = {',
                  f'    assert!(::core::mem::size_of::<{name}>() == {rec.size});',
                  f'    assert!(::core::mem::align_of::<{name}>() == {rec.alignment});']
        for field, key in zip(rec.fields, names_rs, strict=True):
            lines.append(f'    assert!(::core::mem::offset_of!({name}, {key}) == {field.offset});')
        lines.append('};')
    for layout in module.workspaces.values():
        if not module.visible(layout.name.s):
            continue
        name = f'Aid_{layout.name.s}'
        if name in generated:
            raise ValueError('colliding names in Rust workspace declarations')
        generated.add(name)
        used.add(name)
        keys = list(field_names([f.name for f in layout.fields],RUST_RESERVED))
        lines += ['#[allow(non_camel_case_types, non_snake_case)]','#[repr(C)]',f'pub struct {name} {{']
        for key,field in zip(keys,layout.fields,strict=True):
            t = field.ty
            element = 'Aid_' + t.record.name.s if t.record else rust_type(t.width,t.domain)
            lines.append(f'    pub {key}: [{element}; {t.size}],')
        lines += ['}', 'const _: () = {',
                  f'    assert!(::core::mem::size_of::<{name}>() == {layout.size});',
                  f'    assert!(::core::mem::align_of::<{name}>() == {layout.alignment});']
        for key,field in zip(keys,layout.fields,strict=True):
            lines.append(f'    assert!(::core::mem::offset_of!({name}, {key}) == {field.offset});')
        lines.append('};')
    lines.append('unsafe extern "C" {')
    for symbol, proc in module.exports.items():
        lines.extend(f'    // {line}' for line in annotations(proc))
        name = symbol
        if symbol in RUST_RESERVED or symbol in generated:
            name = 'aid_' + symbol
            while name in used:
                name += '_'
            used.add(name)
            lines.append(f'    #[link_name = "{symbol}"]')
        args = ', '.join(a.rust() for a in arguments(proc))
        ret = rust_type(proc.result, proc.returns)
        lines.append(f'    pub fn {name}({args}) -> {ret};')
    lines.append('}')
    return '\n'.join(lines) + '\n'


def interface(module, style='json', *, simd=None):
    if style == 'json':
        return json.dumps(describe(module, simd=simd), indent=2, ensure_ascii=False) + '\n'
    if style == 'target-c':
        return c_header(module, guest=module.target == 'wasm32')
    if module.target == 'wasm32':
        raise ValueError('wasm32 requires a guest interface, use --format target-c or json')
    if style == 'c':
        return c_header(module)
    if style == 'rust':
        return rust_declarations(module)
    raise ValueError(f'unknown ABI format {style!r}')
