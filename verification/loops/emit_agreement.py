"""Assemble the RV64 listing again and compare executable bytes with both emitters."""

import argparse
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from aidllvm import emit, emit_bundle, version
from check import compile_source
from objectinfo import elf_sections, require
from verification.frontend import ROOT, example_source


def instructions(data, link=False):
    sections = elf_sections(data, 'riscv64')
    if link:
        # Compare the same final addresses, including the resolved constant
        # pool or internal function calls. No start-up files or libraries.
        with TemporaryDirectory() as work:
            path = Path(work)
            (path / 'unit.o').write_bytes(data)
            subprocess.run(
                [
                    'ld.lld',
                    '-m',
                    'elf64lriscv',
                    '--no-relax',
                    '--oformat=binary',
                    '-e',
                    '0',
                    'unit.o',
                    '-o',
                    'linked.bin',
                ],
                cwd=path,
                check=True,
                timeout=30,
            )
            result = (path / 'linked.bin').read_bytes()
            require(result, 'empty linked image')
            return result
    require(
        not any(s.size and s.kind in (4, 9) and sections[s.info].flags & 4 for s in sections),
        'unresolved text relocation in test',
    )
    (text,) = [s for s in sections if s.flags & 4 and s.size]
    require(text.name == '.text', 'unexpected executable section')
    return text.read(data)


def assemble(assembly, link=False):
    cc = shutil.which('clang-19') or shutil.which('clang')
    require(cc, 'need Clang with RV64 assembler')
    with TemporaryDirectory() as work:
        obj = Path(work) / 'result.o'
        subprocess.run(
            [
                cc,
                '--target=riscv64-linux-gnu',
                '-march=rv64ima',
                '-mabi=lp64',
                '-mno-relax',
                '-c',
                '-x',
                'assembler',
                '-',
                '-o',
                obj,
            ],
            input=assembly,
            check=True,
            timeout=30,
        )
        return instructions(obj.read_bytes(), link)


def compare(files):
    sections = elf_sections(files['obj'], 'riscv64')
    link = any(s.size and s.kind in (4, 9) and sections[s.info].flags & 4 for s in sections)
    code = instructions(files['obj'], link)
    require(code == assemble(files['asm'], link), 'instruction mismatch')
    return ('linked' if link else '.text'), code


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    add = parser.add_mutually_exclusive_group()
    add.add_argument('--source', type=Path, help='also check a self-contained AID example')
    add.add_argument('--examples', action='store_true', help='check compact loops in the local corpus')
    options = parser.parse_args()
    print('LLVM', version())
    inputs = {'stop.ll': Path(__file__).with_name('stop.ll').read_text('ascii')}
    if options.examples:
        for path in sorted((ROOT / 'examples').rglob('*.aid')):
            module = compile_source(example_source(path), 'riscv64')
            if not any(p.loops or p.retries for p in module.procs.values()):
                continue
            for mode in ('keep', '4', 'auto'):
                ir = module.llvm_ir(loops=mode)
                if '!llvm.loop ' in ir:
                    inputs[f'{path.relative_to(ROOT)}-{mode}'] = ir
    if options.source:
        source = options.source.read_text('utf-8')
        for mode in ('expand', 'keep', '4'):
            inputs[f'{options.source.name}-{mode}'] = compile_source(source, 'riscv64', loops=mode).llvm_ir(
                loops=mode
            )
    for label, ir in inputs.items():
        for level in range(int(options.examples and label != 'stop.ll'), 4):
            files = emit_bundle(ir, 'riscv64', level)
            for ext, artifact in files.items():
                require(artifact == emit(ir, 'riscv64', ext, level), f'{label} O{level} mismatched {ext}')
            kind, code = compare(files)
            print(
                f'PASS {label} O{level} IR, assembly, object, reassembled {kind} {len(code)} bytes {sha256(code).hexdigest()}',
                flush=True,
            )


if __name__ == '__main__':
    main()
