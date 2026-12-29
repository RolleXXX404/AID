"""Build the freestanding guest from our adapter and the four hash-pinned AID texts."""

from pathlib import Path
import subprocess

from abi import interface
from aidllvm import emit_bundle
from audit import closed
from check import compile_with_proofs
from objectinfo import require
from verification.aid_ark import MANIFEST
from verification.frontend import RUST
from verification.lumen import digest
from verification.lumen.execution import run
from verification.proof_cases import reader

HERE = Path(__file__).resolve().parent
UNITS = ('machine', 'image', 'weave', 'relay')


def inputs(case):
    return reader(case, MANIFEST)


def compile_aid(folder, read):
    result = {}
    for unit in UNITS:
        text = read(f'aid/{unit}.aid')
        module, proofs = compile_with_proofs(text, 'aarch64')
        ir = module.ir
        other = subprocess.run(
            [RUST, 'raw', '-', '--target', 'aarch64'], input=text.encode(), capture_output=True, timeout=240
        )
        require(
            not other.returncode and not other.stderr and other.stdout == ir.encode(),
            f'{unit}: IR mismatch or Rust refusal',
        )
        blob = emit_bundle(ir, 'aarch64', 2)['obj']
        closed(blob)
        (folder / f'{unit}.h').write_text(interface(module, 'c'))
        (folder / f'{unit}.o').write_bytes(blob)
        n = sum(p.conditions for p in proofs)
        result[unit] = dict(
            source_sha256=digest(text.encode()),
            claims=n,
            ir_sha256=digest(ir.encode()),
            object_sha256=digest(blob),
        )
        print(f'PASS Ark {unit} O2: both frontends, {n} claims, closed ELF', flush=True)
    require(sum(v['claims'] for v in result.values()) == 156, 'missing proof')
    return result


def guest(folder):
    flags = [
        '--target=aarch64-none-elf',
        '-ffreestanding',
        '-fno-pic',
        '-fno-stack-protector',
        '-mgeneral-regs-only',
        '-mstrict-align',
        '-ffunction-sections',
        '-fdata-sections',
        '-I.',
        '-O2',
        '-Wall',
        '-Wextra',
        '-Werror',
        '-c',
    ]
    for src in ('entry.S', 'disk.c', 'snapshot.c'):
        run(folder, 'clang-19', *flags, HERE / src, '-o', src + '.o')
    run(
        folder,
        'ld.lld',
        '-T',
        HERE / 'layout.ld',
        '--gc-sections',
        '-static',
        'entry.S.o',
        'disk.c.o',
        'snapshot.c.o',
        *(k + '.o' for k in UNITS),
        '-o',
        'guest.elf',
    )
    elf = (folder / 'guest.elf').read_bytes()
    closed(elf)
    return digest(elf)
