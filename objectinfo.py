"""Read section and function metadata for relocatable objects produced by aidc."""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import struct

from aidllvm import disassemble

ELF_HEADER = struct.Struct('<16sHHIQQQIHHHHHH')
SECTION = struct.Struct('<IIQQQQIIQQ')
SEGMENT = struct.Struct('<IIQQQQQQ')
SYMBOL = struct.Struct('<IBBHQQ')
MACHINES = {'aarch64': 183, 'riscv64': 243, 'x86_64': 62}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def string_at(strings, start):
    end = strings.find(b'\0', start)
    require(0 <= start <= end, 'invalid ELF string index')
    return strings[start:end].decode('utf-8')


@dataclass(frozen=True)
class Section:
    name: str
    kind: int
    flags: int
    offset: int
    size: int
    link: int
    info: int
    align: int
    stride: int

    def read(self, data):
        require(self.kind != 8 and self.offset + self.size <= len(data), 'missing ELF section data')
        return data[self.offset:self.offset + self.size]


def elf_sections(data, target):
    require(len(data) >= ELF_HEADER.size, 'truncated ELF header')
    ident, kind, machine, _, _, _, sh, _, _, _, _, step, count, names = ELF_HEADER.unpack_from(data)
    require(ident[:6] == b'\x7fELF\x02\x01' and kind == 1 and machine == MACHINES[target],
            f'expected a little-endian ELF64 object for {target}')
    require(step == SECTION.size and 0 < names < count and sh + count * step <= len(data),
            'invalid ELF section table')
    rows = [SECTION.unpack_from(data, sh + index * step) for index in range(count)]
    offset, size = rows[names][4:6]
    require(rows[names][1] == 3 and offset + size <= len(data), 'invalid ELF section names')
    strings = data[offset:offset + size]
    return [Section(string_at(strings, row[0]), row[1], row[2], *row[4:]) for row in rows]


def functions(data, sections):
    for table in sections:
        if table.kind != 2:  # SHT_SYMTAB
            continue
        require(table.stride == SYMBOL.size and table.size % table.stride == 0
                and table.link < len(sections), 'invalid ELF symbol table')
        strings = sections[table.link].read(data)
        for name, info, _, index, value, size in SYMBOL.iter_unpack(table.read(data)):
            if not index or info & 15 != 2:  # defined STT_FUNC
                continue
            require(index < len(sections), 'invalid function section')
            section = sections[index]
            require(section.flags & 4 and 0 < size and value + size <= section.size,
                    'invalid function bounds')
            code = section.read(data)[value:value + size]
            yield string_at(strings, name), info >> 4, index, value, code


def inspect_elf(data, target, references):
    sections = elf_sections(data, target)
    relocated = {s.info for s in sections if s.kind in (4, 9) and s.size}
    sizes = [dict(name=s.name, bytes=s.size, alignment=s.align, writable=bool(s.flags & 1),
                  executable=bool(s.flags & 4), allocated=bool(s.flags & 2)) for s in sections[1:]]
    symbols = []
    listing = []
    for name, binding, index, start, code in functions(data, sections):
        assembly = disassemble(code, target, start)
        digest = sha256(code).hexdigest()
        match = references.get(target, {}).get(name)
        if not match or digest != match['sha256'] or index in relocated:
            match = None
        symbols.append(dict(name=name, global_symbol=binding != 0, section=sections[index].name,
                            offset=start, bytes=len(code), sha256=digest, instructions=len(assembly),
                            reference=match['listing'] if match else None,
                            stack_frame_bytes=match['stack_frame_bytes'] if match else None))
        listing.append(f'{name} ({sections[index].name} + {start:#x}):')
        for pc, raw, text in assembly:
            listing.append(f'  {pc:08x}  {raw.hex():<32} {text}')
        listing.append('')
    require(symbols, 'no defined ELF functions')
    return dict(sections=sizes, functions=symbols), '\n'.join(listing)


def uleb32(data, offset):
    result = 0
    for shift in range(0, 35, 7):
        require(offset < len(data), 'truncated Wasm section length')
        byte = data[offset]
        offset += 1
        result |= (byte & 127) << shift
        if byte < 128:
            require(result < 1 << 32, 'Wasm length exceeds u32')
            return result, offset
    raise ValueError('invalid Wasm section length')


def wasm_imports(section):
    """Decode LLVM's Wasm32 import vector within its own section bounds."""
    pos = 0

    def uint():
        nonlocal pos
        value, pos = uleb32(section, pos)
        return value

    def byte():
        nonlocal pos
        require(pos < len(section), 'truncated Wasm import')
        pos += 1
        return section[pos - 1]

    def name():
        nonlocal pos
        length = uint()
        require(length <= len(section) - pos, 'truncated Wasm import name')
        start = pos
        pos += length
        return section[start:pos].decode('utf-8')

    kinds = ('function', 'table', 'memory', 'global')
    items = []
    for _ in range(uint()):
        module, field, kind = name(), name(), byte()
        require(kind < len(kinds), 'unsupported Wasm import kind')
        item = dict(module=module, name=field, kind=kinds[kind])
        if kind == 0:
            item['type_index'] = uint()
        elif kind in (1, 2):
            if kind == 1:
                require(byte() in (0x70, 0x6f), 'unsupported Wasm table element type')
            flags = byte()
            require(flags in ((0, 1) if kind == 1 else (0, 1, 3)), 'unsupported Wasm32 limits')
            minimum = uint()
            maximum = uint() if flags & 1 else None
            require(maximum is None or minimum <= maximum, 'invalid Wasm import limits')
            if kind == 2:
                require(minimum <= 65536 and (maximum is None or maximum <= 65536),
                        'Wasm32 memory exceeds 4 GiB')
                item.update(minimum_pages=minimum, maximum_pages=maximum, shared=bool(flags & 2))
            else:
                item.update(minimum=minimum, maximum=maximum)
        else:
            require(byte() in (0x7f, 0x7e, 0x7d, 0x7c, 0x7b, 0x70, 0x6f), 'unsupported Wasm global type')
            mutable = byte()
            require(mutable <= 1, 'invalid Wasm global mutability')
            item['mutable'] = bool(mutable)
        items.append(item)
    require(pos == len(section), 'trailing bytes in Wasm imports')
    return items


def inspect_wasm(data):
    require(data[:8] == b'\0asm\1\0\0\0', 'expected a Wasm object')
    sections = []
    imports = None
    pos = 8
    while pos < len(data):
        kind = data[pos]
        size, pos = uleb32(data, pos + 1)
        end = pos + size
        require(end <= len(data), 'truncated Wasm section')
        section = dict(id=kind, bytes=size)
        if kind == 0:
            body = data[pos:end]
            length, start = uleb32(body, 0)
            require(start + length <= len(body), 'invalid custom section name')
            section['name'] = body[start:start + length].decode('utf-8')
        elif kind == 2:
            require(imports is None, 'duplicate Wasm import section')
            imports = wasm_imports(data[pos:end])
        sections.append(section)
        pos = end
    return dict(sections=sections, functions=None, imports=imports or [])
