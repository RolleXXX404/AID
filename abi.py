"""One physical calling convention shared by LLVM, JSON, C11 and Rust declarations."""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import json

from aidllvm import TARGETS
from syntax import Procedure

FORMAT_VERSION = 1
CALLING_CONVENTION = {
    'aarch64': 'AAPCS64',
    'riscv64': 'LP64',
    'x86_64': 'System V AMD64',
    'wasm32': 'wasm32',
}


def extension(width, target):
    return 'signext' if width == 32 and target == 'riscv64' else None


@dataclass(frozen=True)
class Argument:
    name: str
    source: str
    role: str
    width: int  # scalar or element width, never the address width
    count: int = 1

    @property
    def indirect(self):
        return self.role not in ('value', 'next')

    @property
    def writable(self):
        return self.role in ('row', 'tail', 'head')

    @property
    def atomic(self):
        return self.role in ('signal', 'tail', 'head')

    def llvm(self, target):
        ty = 'ptr' if self.indirect else f'i{self.width}'
        if not self.indirect and extension(self.width, target):
            ty += ' signext'
        return f'{ty} %{self.name}'

    def descriptor(self, target):
        result = dict(name=self.name, source=self.source, role=self.role)
        if self.indirect:
            result.update(type='pointer', element=f'u{self.width}', count=self.count,
                          alignment=self.width // 8, bytes=self.count * self.width // 8,
                          writable=self.writable, atomic=self.atomic)
        else:
            result.update(type=f'u{self.width}', extension=extension(self.width, target))
        return result

    def c(self):
        ty = f'uint{self.width}_t'
        if not self.indirect:
            return f'{ty} {self.name}'
        qualifiers = ('' if self.writable else 'const ') + ('_Atomic ' if self.atomic else '')
        return f'{qualifiers}{ty} *{self.name}'

    def rust(self):
        prefix = ''
        if self.indirect:
            prefix = '*mut ' if self.writable else '*const '
        return f'{self.name}: {prefix}u{self.width}'


def arguments(proc: Procedure):
    for i, (name, ty) in enumerate(proc.params):
        key = f'p{i}'
        if ty.kind in ('slot', 'receipt'):
            cursor = 'tail' if ty.kind == 'slot' else 'head'
            role = 'row' if ty.kind == 'slot' else 'receipt'
            yield Argument(key, name.s, role, ty.width, ty.size)
            yield Argument(key + cursor, name.s, cursor, 32)
            yield Argument(key + 'next', name.s, 'next', 32)
        else:
            role = 'value' if ty.kind == 'int' else ty.kind
            yield Argument(key, name.s, role, ty.width, ty.size)


def target_info(target):
    profile = TARGETS[target]
    return dict(name=target, triple=profile.triple.decode(), cpu=profile.cpu.decode(),
                features=profile.features.decode().split(',') if profile.features else [],
                relocation='pic' if profile.reloc == 2 else 'static',
                calling_convention=CALLING_CONVENTION[target], endian='little',
                pointer_bits=32 if target == 'wasm32' else 64,
                object_format='wasm' if target == 'wasm32' else 'elf64')


def describe(module):
    target = module.target
    supported = list(TARGETS)
    procedures = []
    for proc in module.procs.values():
        params = []
        for token, ty in proc.params:
            item = dict(name=token.s, kind=ty.kind, width=ty.width)
            if ty.kind in ('view', 'slot', 'receipt'):
                item['count'] = ty.size
            if ty.kind in ('slot', 'receipt', 'signal') and 'wasm32' in supported:
                supported.remove('wasm32')
            params.append(item)
        effects = []
        for op, name, code in proc.effects:
            item = dict(effect=op.s, parameter=name.s)
            if code is not None:
                # A u64 success code must survive JSON clients that use IEEE 754 numbers.
                item.update(success=str(code), ordering='release')
            if op.s == 'acquire':
                item['ordering'] = 'acquire'
            effects.append(item)
        procedures.append(dict(
            symbol=proc.name.s, parameters=params, effects=effects,
            arguments=[a.descriptor(target) for a in arguments(proc)],
            result=dict(type=f'u{proc.result}', extension=extension(proc.result, target))))
        if proc.order:
            procedures[-1]['completion_order'] = [name.s for name in proc.order]
            procedures[-1]['group_atomic'] = False
    wires = [dict(name=w.name.s, width=w.width,
                  fields=[dict(name=f.name.s, start=f.start, end=f.end, reserved=f.name.s == '_')
                          for f in w.fields])
             for w in module.wires.values()]
    return dict(format='aid.module', version=FORMAT_VERSION, target=target_info(target),
                supported_targets=supported, procedures=procedures, wires=wires)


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
    if proc.order:
        yield 'disjoint endpoints, ordered releases (not group-atomic): ' + ', '.join(n.s for n in proc.order)
    for name, ty in proc.params:
        if ty.kind == 'view':
            yield f'{name.s} requires {ty.size} stable initialized u{ty.width} words'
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


def c_header(module):
    declarations = []
    atomic_widths = set()
    for proc in module.procs.values():
        symbol = proc.name.s
        if symbol in C_RESERVED or symbol.startswith(('_', 'atomic_', 'memory_order_')):
            raise CNameError(f'{symbol!r} is reserved in C headers, rename the exported procedure')
        args = list(arguments(proc))
        atomic_widths.update(a.width for a in args if a.atomic)
        params = ', '.join(a.c() for a in args) or 'void'
        declarations.extend(f'/* {line} */' for line in annotations(proc))
        declarations.append(f'extern uint{proc.result}_t {symbol}({params});')
    body = ['#include <stdint.h>']
    if atomic_widths:
        body.append('#include <stdatomic.h>')
    body.append('_Static_assert(sizeof(void *) == 8, "AID requires 64-bit pointers");')
    for w in sorted(atomic_widths):
        body.append(f'_Static_assert(sizeof(_Atomic uint{w}_t) == {w // 8} && '
                    f'_Alignof(_Atomic uint{w}_t) >= {w // 8}, "AID atomic u{w} ABI");')
    body.extend(['', *declarations])
    content = '\n'.join(body)
    guard = 'AID_HEADER_' + sha256(content.encode()).hexdigest()[:16].upper()
    return f'#ifndef {guard}\n#define {guard}\n{content}\n#endif\n'


def rust_declarations(module):
    lines = ['unsafe extern "C" {']
    used = set(module.procs)
    for symbol, proc in module.procs.items():
        lines.extend(f'    // {line}' for line in annotations(proc))
        name = symbol
        if symbol in RUST_RESERVED:
            name = 'aid_' + symbol
            while name in used:
                name += '_'
            used.add(name)
            lines.append(f'    #[link_name = "{symbol}"]')
        args = ', '.join(a.rust() for a in arguments(proc))
        lines.append(f'    pub fn {name}({args}) -> u{proc.result};')
    lines.append('}')
    return '\n'.join(lines) + '\n'


def interface(module, style='json'):
    if style == 'json':
        return json.dumps(describe(module), indent=2, ensure_ascii=False) + '\n'
    if module.target == 'wasm32':
        raise ValueError('wasm32 requires a guest interface, use --format json')
    if style == 'c':
        return c_header(module)
    if style == 'rust':
        return rust_declarations(module)
    raise ValueError(f'unknown ABI format {style!r}')
