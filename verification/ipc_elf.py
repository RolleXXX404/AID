"""Narrow build checks for the reviewed AArch64 O2 decoder and its EL0 image.

The input comes from LLVM/aidctl. This is not a general-purpose ELF loader.
"""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

from audit import closed

# .text of verification/asm/ipc.aarch64.s assembled with GNU as, binutils 2.44.
# Changing this requires reviewing all instructions and their ABI effects.
TEXT_SHA256 = 'b8b3a4ffe592328a0432498ab2ddbf049272bf4960cb0963942e82cc410acf16'
TEXT_SIZE = 64
HEADER = struct.Struct('<16sHHIQQQIHHHHHH')
SECTION = struct.Struct('<IIQQQQIIQQ')
SEGMENT = struct.Struct('<IIQQQQQQ')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def extract_init(package: bytes) -> bytes:
    """Locate the unique 'init' program in the pinned AIDPKG format."""
    magic, size, count = struct.unpack_from('<8sII', package)
    end = 32 + 64 * count
    require(magic == b'AIDPKG\0\x01' and end <= size == len(package) and count <= 64,
            'unexpected AID boot package')
    matches = []
    for pos in range(32, end, 64):
        name, kind, flags, offset, length = struct.unpack_from('<40sIIQQ', package, pos)
        if name == b'init'.ljust(40, b'\0'):
            require(kind == 1 and not flags and offset % 16 == 0 and
                    end <= offset < offset + length <= size, 'invalid init entry')
            matches.append(package[offset:offset + length])
    require(len(matches) == 1, 'expected a single init program')
    return matches[0]


def function_addresses(data: bytes, linked: bool, sizes: dict[str, int]) -> dict[str, int]:
    closed(data)
    with TemporaryDirectory() as work:
        path = Path(work) / 'image'
        path.write_bytes(data)
        result = subprocess.run(['nm', '-gS', '--defined-only', path], check=True,
                                capture_output=True, text=True, timeout=30)
    symbols = [line.split() for line in result.stdout.splitlines() if line.strip()]
    require(linked or len(symbols) == 1, 'unexpected additional export')
    require(not any(s[-1] == 'post_completion' for s in symbols), 'host CQ producer in EL0')
    addresses = {}
    for symbol, length in sizes.items():
        matches = [s for s in symbols if s[-1] == symbol]
        require(len(matches) == 1 and len(matches[0]) == 4, f'expected one {symbol} definition')
        addr, size, kind, _ = matches[0]
        require(kind == 'T' and int(size, 16) == length, f'unexpected {symbol} type or size')
        addresses[symbol] = int(addr, 16)
    return addresses


def check_elf(data: bytes, *, linked: bool, client: dict[str, bytes] | None = None) -> bytes:
    client = client or {}
    require((linked or not client) and 'ipc_extra' not in client, 'unexpected client symbols')
    ident, kind, arch, _, _, ph, sh, _, _, psz, pn, ssz, sn, names = HEADER.unpack_from(data)
    require(ident[:6] == b'\x7fELF\x02\x01' and arch == 183 and kind == (3 if linked else 1),
            'expected AArch64 ELF64 LE, ET_DYN for init or ET_REL for ipc.o')
    require(ssz == SECTION.size and 0 < names < sn and sh + sn * ssz <= len(data),
            'unexpected section table')
    sections = [SECTION.unpack_from(data, sh + i * ssz) for i in range(sn)]
    name_offset, name_size = sections[names][4:6]
    strings = data[name_offset:name_offset + name_size]
    text = [s for s in sections if strings[s[0]:].startswith(b'.text\0')]
    require(len(text) == 1, 'missing or duplicate .text')
    _, section_type, flags, start, offset, length, _, _, align, _ = text[0]
    require(section_type == 1 and flags == 6 and align >= 4 and offset + length <= len(data),
            'expected aligned executable read-only .text')
    sizes = {name: len(blob) for name, blob in client.items()}
    sizes['ipc_extra'] = TEXT_SIZE
    addresses = function_addresses(data, linked, sizes)
    for name, addr in addresses.items():
        require(start <= addr and addr % 4 == 0 and addr + sizes[name] <= start + length,
                f'{name} outside .text')
        pos = offset + addr - start
        buf = data[pos:pos + sizes[name]]
        if name == 'ipc_extra':
            require(sha256(buf).hexdigest() == TEXT_SHA256, 'unreviewed ipc_extra instructions')
            code = buf
        else:
            require(buf == client[name], f'linked {name} differs from checked client object')
    if not linked:
        require(pn == 0 and length == TEXT_SIZE and all(
            (s == text[0] or not (s[2] & 7)) and s[1] not in (4, 9) for s in sections),
            'object has extra allocated sections or relocations')
        return code

    require(psz == SEGMENT.size and ph + pn * psz <= len(data), 'unexpected segment table')
    mappings = dict.fromkeys(addresses, 0)
    for i in range(pn):
        typ, flags, pos, va, _, size, _, _ = SEGMENT.unpack_from(data, ph + i * psz)
        require(typ != 3, 'unexpected ELF interpreter')
        if typ == 1:  # PT_LOAD
            require(flags & 3 != 3, 'writable executable segment')
            for name, addr in addresses.items():
                if va <= addr and addr + sizes[name] <= va + size:
                    require(flags == 5 and offset + addr - start == pos + addr - va,
                            f'incorrect load mapping for {name}')
                    mappings[name] += 1
        if typ == 0x6474e551:  # PT_GNU_STACK
            require(not (flags & 1), 'executable stack')
    require(all(count == 1 for count in mappings.values()), 'expected one RX mapping per function')
    for section in sections:
        if section[1] not in (4, 9):  # SHT_RELA and SHT_REL
            continue
        _, typ, _, _, base, size, _, _, _, stride = section
        require(typ == 4 and stride == 24 and not size % stride, 'unexpected relocation table')
        for pos in range(base, base + size, stride):
            dest, info = struct.unpack_from('<QQ', data, pos)
            require(info == 1027 and (dest + 8 <= start or dest >= start + length),
                    'expected only R_AARCH64_RELATIVE outside .text')
    return code
