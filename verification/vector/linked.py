"""Check the code and mergeable constant references of timed ELF functions.

Only the actual relocations seen in the AArch64 and x86-64 vector fixtures
are accepted. Unknown forms, changed opcodes and changed constants fail closed.
"""

from hashlib import sha256
from struct import Struct
import subprocess

from objectinfo import ELF_HEADER, MACHINES, SEGMENT, SYMBOL, elf_sections, functions, require

RELA = Struct('<QQq')
WORD = Struct('<I')


def _reader(binary, target):
    image = binary.read_bytes()
    identity, kind, machine, _, _, offset, _, _, _, step, count, *_ = ELF_HEADER.unpack_from(image)
    require(
        identity[:6] == b'\x7fELF\x02\x01'
        and kind == 2
        and machine == MACHINES[target]
        and step == SEGMENT.size,
        'invalid benchmark executable',
    )
    segments = [SEGMENT.unpack_from(image, offset + step * i) for i in range(count)]

    def read(address, size, *, code=False):
        matches = [
            pos + address - start
            for typ, flags, pos, start, _, length, _, _ in segments
            if typ == 1
            and (flags == 5 if code else flags in (4, 5))
            and start <= address
            and address + size <= start + length
        ]
        require(len(matches) == 1 and matches[0] + size <= len(image), 'wrong linked ELF segment')
        return image[matches[0] : matches[0] + size]

    return read


def _references(data, sections, index, begin, size):
    for rel in sections:
        if rel.info != index or rel.kind not in (4, 9) or not rel.size:
            continue
        require(rel.kind == 4 and rel.stride == RELA.size, 'unsupported code relocation table')
        symbols = sections[rel.link].read(data)
        for offset, info, addend in RELA.iter_unpack(rel.read(data)):
            if not begin <= offset < begin + size:
                continue
            _, _, _, section, value, _ = SYMBOL.unpack_from(symbols, SYMBOL.size * (info >> 32))
            entry = sections[section]
            require(
                entry.name.startswith('.rodata.cst')
                and entry.stride in (4, 8, 16, 32, 64)
                and entry.flags & 7 == 2,
                'expected a constant pool entry',
            )
            kind = info & 0xFFFFFFFF
            # R_X86_64_PC32 refers to the end of the displacement.
            start = value + addend + (4 if kind == 2 else 0)
            require(
                start >= 0 and start % entry.stride == 0 and start + entry.stride <= entry.size,
                'bad constant offset',
            )
            yield offset - begin, kind, entry.read(data)[start : start + entry.stride]


def _verify(code, address, original, refs, target, read):
    restored = bytearray(code)
    pages = {}
    patched = set()
    for pos, kind, constant in refs:
        require(pos + 4 <= len(code) and not patched.intersection(range(pos, pos + 4)), 'bad fixup site')
        patched.update(range(pos, pos + 4))
        pc = address + pos
        after = WORD.unpack_from(code, pos)[0]
        before = WORD.unpack_from(original, pos)[0]
        if target == 'x86_64' and kind == 2:
            dest = pc + 4 + int.from_bytes(code[pos : pos + 4], 'little', signed=True)
            require(read(dest, len(constant)) == constant, 'changed RIP-relative constant')
            mask = 0xFFFFFFFF
        elif target == 'aarch64' and kind == 275:  # R_AARCH64_ADR_PREL_PG_HI21
            require(after & 0x9F000000 == 0x90000000 and not pc % 4, 'expected adrp')
            mask = 0x60FFFFE0
            immediate = ((after >> 29) & 3) | (((after >> 5) & 0x7FFFF) << 2)
            delta = ((immediate ^ 0x100000) - 0x100000) << 12
            dest = (pc & ~4095) + delta
            reg = after & 31
            require(reg not in pages, 'replaced adrp before its load')
            pages[reg] = (dest, constant)
        elif target == 'aarch64' and kind == 299:  # R_AARCH64_LDST128_ABS_LO12_NC
            require(after & 0xFFC00000 == 0x3DC00000 and not pc % 4, 'expected ldr q')
            mask = 0x003FFC00
            reg = (after >> 5) & 31
            require(reg in pages and len(constant) == 16, 'missing adrp for vector load')
            page, expected = pages.pop(reg)
            dest = page + ((after >> 10) & 4095) * 16
            require(
                page == dest & ~4095 and read(dest, 16) == constant == expected, 'changed adrp/ldr constant'
            )
        else:
            raise ValueError(f'unsupported {target} relocation {kind}')
        require((before ^ after) & ~mask == 0, 'linked instruction changed outside fixup')
        WORD.pack_into(restored, pos, before)
    require(not pages and restored == original, 'changed code or unpaired relocations')


def check_link(binary, objects, target):
    read = _reader(binary, target)
    rows = subprocess.check_output(['nm', '-gS', '--defined-only', binary], text=True, timeout=30)
    table = [line.split() for line in rows.splitlines()]
    result = {}
    for path in objects:
        data = path.read_bytes()
        sections = elf_sections(data, target)
        for name, binding, index, start, raw in functions(data, sections):
            if not binding:
                continue
            matches = [r for r in table if len(r) == 4 and r[2:] == ['T', name]]
            require(name not in result and len(matches) == 1, f'expected one linked definition of {name}')
            address, size = (int(s, 16) for s in matches[0][:2])
            require(size == len(raw), f'bad linked size of {name}')
            code = read(address, size, code=True)
            refs = list(_references(data, sections, index, start, size))
            _verify(code, address, raw, refs, target, read)
            result[name] = dict(
                address=address,
                bytes=size,
                fixups=len(refs),
                sha256=sha256(raw).hexdigest(),
                linked_sha256=sha256(code).hexdigest(),
            )
    require(result, 'no linked functions')
    return result
