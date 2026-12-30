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


def inspect_elf(data, target, references, *, simd=None, inspect_code=None, fp_symbols=()):
    sections = elf_sections(data, target)
    relocated = {s.info for s in sections if s.kind in (4, 9) and s.size}
    sizes = [dict(name=s.name, bytes=s.size, alignment=s.align, writable=bool(s.flags & 1),
                  executable=bool(s.flags & 4), allocated=bool(s.flags & 2)) for s in sections[1:]]
    symbols = []
    listing = []
    for name, binding, index, start, code in functions(data, sections):
        assembly = disassemble(code, target, start, simd=simd, fp=name in fp_symbols)
        if inspect_code is not None:
            inspect_code(name, assembly)
        digest = sha256(code).hexdigest()
        match = references.get(target, {}).get(name) if simd is None and name not in fp_symbols else None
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


class _WasmReader:
    """Stay within one section, subsection, or individual function."""

    def __init__(self, data):
        self.data = data
        self.pos = 0

    def uint(self):
        value, self.pos = uleb32(self.data, self.pos)
        return value

    def byte(self):
        require(self.pos < len(self.data), 'truncated Wasm item')
        self.pos += 1
        return self.data[self.pos - 1]

    def field(self):
        length = self.uint()
        start = self.pos
        self.pos += length
        require(self.pos <= len(self.data), 'truncated Wasm field')
        return self.data[start:self.pos]

    def name(self):
        return self.field().decode('utf-8')

    def sections(self):
        while self.pos < len(self.data):
            yield self.byte(), self.field()

    def finish(self):
        require(self.pos == len(self.data), 'trailing bytes in Wasm section')


def wasm_imports(section):
    """Decode LLVM's Wasm32 import vector within its own section bounds."""
    reader = _WasmReader(section)
    uint, byte, name = reader.uint, reader.byte, reader.name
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
    reader.finish()
    return items


def _function_symbols(linking):
    # WebAssembly tool conventions, linking metadata v2, symbol table (8).
    require(linking.uint() == 2, 'unsupported Wasm linking version')
    tables = [body for kind, body in linking.sections() if kind == 8]
    require(len(tables) == 1, 'expected a single Wasm symbol table')
    symbols = _WasmReader(tables[0])
    functions = {}
    for _ in range(symbols.uint()):
        kind, flags = symbols.byte(), symbols.uint()
        defined = not (flags & 0x10)
        if kind == 1:  # data
            symbols.name()
            require(flags & 3 != 3, 'unsupported Wasm common symbol')
            if defined:
                symbols.uint()  # segment
                symbols.uint()  # offset
                symbols.uint()  # size
        elif kind == 3:  # section
            symbols.uint()
        else:
            require(kind in (0, 2, 4, 5), 'unsupported Wasm symbol')
            index = symbols.uint()
            name = symbols.name() if defined or flags & 0x40 else None
            if kind == 0 and defined:
                require(name and index not in functions, 'ambiguous Wasm function symbol')
                functions[index] = name
    symbols.finish()
    require(len(set(functions.values())) == len(functions), 'duplicate Wasm function name')
    return functions


def _inspect_wasm_code(code, linking, imports, simd, inspect_code):
    from aidllvm import wasm_instructions
    names = _function_symbols(linking)
    first = sum(item['kind'] == 'function' for item in imports)
    stream = _WasmReader(code)
    count = stream.uint()
    require(len(names) == count, 'Wasm code and function symbols disagree')
    for index in range(first, first + count):
        require(index in names, 'missing Wasm function symbol')
        body = _WasmReader(stream.field())
        for _ in range(body.uint()):
            body.uint()  # local count
            require(body.byte() in (0x7f, 0x7e, 0x7d, 0x7c, 0x7b), 'unsupported Wasm local')
        instructions = body.data[body.pos:]
        require(instructions and instructions[-1] == 0x0b, 'unterminated Wasm body')
        inspect_code(names[index], wasm_instructions(instructions, simd=simd))
    stream.finish()


def inspect_wasm(data, *, simd=None, inspect_code=None):
    require(data[:8] == b'\0asm\1\0\0\0', 'expected a Wasm object')
    sections = []
    imports = None
    linking = code = None
    for kind, body in _WasmReader(data[8:]).sections():
        section = dict(id=kind, bytes=len(body))
        if kind == 0:
            reader = _WasmReader(body)
            section['name'] = reader.name()
            if inspect_code is not None and section['name'] == 'linking':
                require(linking is None, 'duplicate Wasm linking section')
                linking = reader
        elif kind == 2:
            require(imports is None, 'duplicate Wasm import section')
            imports = wasm_imports(body)
        elif kind == 10 and inspect_code is not None:
            require(code is None, 'duplicate Wasm code section')
            code = body
        sections.append(section)
    if inspect_code is not None:
        require(linking is not None and code is not None, 'missing Wasm code or linking metadata')
        _inspect_wasm_code(code, linking, imports or [], simd, inspect_code)
    return dict(sections=sections, functions=None, imports=imports or [])
