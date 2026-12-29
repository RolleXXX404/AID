"""Small strict ELF import check. Does not verify the linked image."""
from pathlib import Path
import re
import tempfile
import subprocess


def _function_table(data):
    """Return whether a known relocatable object has undefined symbols.

    None asks for both traditional nm passes. Only a structurally validated
    global function in executable code can replace the definition probe.
    """
    from objectinfo import ELF_HEADER, MACHINES, SYMBOL, elf_sections, functions, require
    require(len(data) >= ELF_HEADER.size, 'truncated ELF header')
    _, kind, machine, *_ = ELF_HEADER.unpack_from(data)
    target = next((name for name, value in MACHINES.items() if value == machine), None)
    if kind != 1 or target is None:
        return None
    sections = elf_sections(data, target)
    tables = [s for s in sections if s.kind == 2]
    if len(tables) != 1 or any(s.kind in (11, 18) for s in sections):
        return None  # SHT_DYNSYM, extended indexes or unusual symbol tables
    table, = tables
    require(table.link < len(sections) and sections[table.link].kind == 3,
            'expected a linked ELF string table')
    has_function = False
    for name, binding, index, _, _ in functions(data, sections):
        if (binding == 1 and sections[index].kind == 1 and sections[index].flags == 6
                and re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', name)):
            has_function = True
    if not has_function:
        return None
    # STN_UNDEF at index zero is mandatory. Any other SHN_UNDEF must also
    # appear in nm's independent import audit, even for a weak reference.
    entries = SYMBOL.iter_unpack(table.read(data))
    require(next(entries, None) == (0, 0, 0, 0, 0, 0), 'bad ELF null symbol')
    return any(index == 0 for _, _, _, index, _, _ in entries)


def imports(data):
    if data[:6] != b'\x7fELF\x02\x01':
        raise ValueError('expected a little-endian ELF64 object')
    has_undefined = _function_table(data)
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / 'module.o'
        path.write_bytes(data)
        def nm(flag):
            proc = subprocess.run(['nm', flag, str(path)], capture_output=True, text=True)
            if proc.returncode or proc.stderr.strip():
                raise RuntimeError('nm could not examine the object: ' + proc.stderr)
            return proc.stdout.strip()
        if has_undefined is None and not nm('--defined-only'):
            raise RuntimeError('no definitions found')
        undefined = nm('--undefined-only')
        if has_undefined and not undefined:
            raise RuntimeError('ELF references a symbol missing from the nm import report')
        return undefined


def check_imports(symbols, *, target=None, opt=None):
    if symbols:
        where = f'{target} O{opt}: ' if target is not None and opt is not None else ''
        raise ValueError(f'{where}unresolved symbols in object: {symbols}')


def closed(data, *, target=None, opt=None):
    check_imports(imports(data), target=target, opt=opt)
