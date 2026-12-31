"""Build the external Serpent application locally, never executing supplied objects."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from objectinfo import require
from verification.native import native_target
from verification.serpent import contents, MANIFEST


def prepare(source, dest):
    require(
        not dest.resolve().is_relative_to(source.resolve()), 'use a new path outside the supplied folder'
    )
    dest.mkdir()
    for path, data in contents(source):
        if path.parts[0] in ('tools', 'web', 'src', 'tests') or str(path) in (
            'SNAPSHOT',
            'reports/controls.json',
        ):
            out = dest / path
            out.parent.mkdir(exist_ok=True, parents=True)
            with out.open('xb') as f:
                f.write(data)

    def replace(name, old, new, expected=1):
        script = dest / 'tools' / name
        text = script.read_text()
        require(text.count(old) == expected, f'{name} does not match expected host adaptation')
        script.write_text(text.replace(old, new))

    target = native_target()
    require(target in ('aarch64', 'x86_64'), 'expected an AArch64 or x86-64 native host')
    if target == 'aarch64':
        for name, count in [
            ('build.sh', 1),
            ('native.py', 1),
            ('cross.py', 1),
            ('radius.py', 2),
            ('benchmark.py', 2),
        ]:
            if name == 'build.sh':
                replace(name, 'if [[ $t == x86_64 ]]', 'if [[ $t == aarch64 ]]')
            else:
                replace(name, 'x86_64', 'aarch64', count)
    if not all(shutil.which(f'{arch}-linux-gnu-as') for arch in ('aarch64', 'riscv64')):
        require(shutil.which('clang-19'), 'need Clang 19 or both cross assemblers')
        replace(
            'cross.py',
            "target+'-linux-gnu-as',*flags",
            "'clang-19','--target='+target+'-linux-gnu','-c',*flags",
        )
    replace(
        'cross.py',
        'stream.write_text(json.dumps(rows))',
        "stream.write_text(json.dumps(rows))\n        Path('reports/commands.json').write_bytes(stream.read_bytes())",
    )
    # Keep two independent benchmark orders. Leave campaign counts, input
    # commands and validation of all 477 outputs in each pass intact.
    replace('benchmark.py', 'for i in range(10):', 'for i in range(20):')
    replace('benchmark.py', 'if i%2 else', 'if (i+int(os.environ.get("REVERSE","0")))%2 else')
    require(not (dest / 'build').exists(), 'a supplied object entered the new build directory')
    print('PASS 216 input hashes', MANIFEST, 'native', target, 'sources only, original case unchanged')


def compare(source, dest):
    inputs = {str(p): b for p, b in contents(source)}
    require(inputs['src/temple.aid'] == (dest / 'src/temple.aid').read_bytes(), 'game source changed')
    for target in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
        kit = dest / 'build' / target
        files = ['raw.ll', 'target.ll', 'module.s', 'module.o', 'abi.json']
        if target == 'wasm32':
            files.extend(['module.wasm', 'module.mjs', 'module.d.mts'])
        for name in files:
            data = (kit / name).read_bytes()
            require(data == inputs[f'build/{target}/{name}'], f'changed {target}/{name}')
        require(
            (dest / 'build' / f'{target}.rs.ll').read_bytes() == (kit / 'raw.ll').read_bytes(),
            f'Rust IR mismatch for {target}',
        )
        print(
            'PASS',
            target,
            'verified',
            *files,
            'object',
            sha256((kit / 'module.o').read_bytes()).hexdigest(),
        )
    for frontend in ('python', 'rust'):
        proofs = json.loads((dest / 'reports' / f'{frontend}.json').read_bytes())
        expected = json.loads(inputs[f'reports/{frontend}.json'])
        table = lambda rows: [(r['procedure'], r['conditions']) for r in rows]
        require(
            table(proofs) == table(expected)
            and len(proofs) == 27
            and sum(x['conditions'] for x in proofs) == 230,
            'incomplete procedure list',
        )
        law = next(x['sumsq'] for x in proofs if x['procedure'] == 'radius')
        require(law['elements'] == 2 and law['order'] == 'ascending', 'missing ordered square check')
        print('PASS', frontend, '27 definitions, 230 obligations, ordered radius')
    page = (dest / 'Serpent.html').read_bytes()
    require(page == inputs['Serpent.html'], 'different offline page')
    print('PASS rebuilt page', len(page), 'bytes', sha256(page).hexdigest())


def x86(source, dest, *, expected=None):
    """Run the same trace in a third QEMU guest with a fresh static ELF."""
    inputs = {str(p): b for p, b in contents(source)}
    obj = dest / 'build/x86_64/module.o'
    if expected is None:
        expected = inputs['build/x86_64/module.o']
    require(obj.read_bytes() == expected, 'unexpected x86 object')
    rows = json.loads((dest / 'reports/commands.json').read_bytes())
    summary = json.loads((dest / 'reports/cross.json').read_text())
    require(
        len(rows) == summary['wasm32']['calls'] and len(rows) > 1000, 'expected a complete command stream'
    )
    arity = {
        'start': (2, 2),
        'onward': (2, 0),
        'echo': (3, 0),
        'route': (3, 1),
        'tick': (4, 2),
        'turnBack': (3, 0),
    }
    regs = ('rdi', 'rsi', 'rdx', 'rcx', 'r8', 'r9')
    asm = ['.text', '.globl _start', '_start:', 'lea arena(%rip),%r12']
    for name, pointers, values, code, digest in rows:
        require(arity.get(name) == (len(pointers), len(values)), 'invalid row shape')
        require(
            all(type(v) is int and 0 <= v < 65536 for v in [*pointers, *values, code]),
            'unexpected trace value',
        )
        for k, arg in enumerate(pointers + values):
            dst = '%' + regs[k]
            asm.append(f'lea {arg}(%r12),{dst}' if k < len(pointers) else f'mov ${arg},{dst}')
        asm.extend([f'call {name}', f'cmp ${code},%eax', 'jne bad', 'call dump'])
    asm.extend(
        [
            'xor %edi,%edi',
            'jmp quit',
            'bad: mov $1,%edi',
            'quit: mov $60,%eax',
            'syscall',
            'dump: mov $1,%eax',
            'mov $1,%edi',
            'mov %r12,%rsi',
            'mov $65536,%edx',
            'syscall',
            'cmp $65536,%rax',
            'jne bad',
            'ret',
            '.bss',
            '.balign 64',
            'arena: .zero 65536',
        ]
    )
    with TemporaryDirectory() as work:
        d = Path(work)
        (d / 'client.s').write_text('\n'.join(asm) + '\n', encoding='ascii')
        subprocess.run(
            ['clang-19', '--target=x86_64-linux-gnu', '-c', 'client.s', '-o', 'client.o'],
            cwd=d,
            check=True,
            timeout=60,
        )
        subprocess.run(['ld.lld', '-static', 'client.o', obj, '-o', 'guest'], cwd=d, check=True, timeout=60)
        with (d / 'memory').open('wb') as stream:
            subprocess.run(['qemu-x86_64', './guest'], cwd=d, stdout=stream, timeout=120, check=True)
        with (d / 'memory').open('rb') as stream:
            for i, row in enumerate(rows):
                block = stream.read(65536)
                require(
                    len(block) == 65536 and sha256(block).hexdigest() == row[-1],
                    f'x86 state mismatch at {i}',
                )
            require(not stream.read(1), 'extra state snapshot')
    print('PASS x86_64 user-mode QEMU', len(rows), 'calls and complete 65536-byte snapshots', rows[-1][-1])


def compare_reports(source, dest):
    """Compare stable observations separately from host names and elapsed times."""
    data = {str(p): b for p, b in contents(source) if p.parts[0] == 'reports'}
    for file in ('scenarios', 'interpreter', 'cross', 'radius', 'ui', 'controls'):
        name = f'reports/{file}.json'
        before = json.loads(data[name])
        after = json.loads((dest / name).read_bytes())
        if file == 'cross':
            require(after['native'] == native_target(), 'incorrect host label')
            before['native'] = after['native']
        if file == 'controls':

            def rows(controls):
                require(len(controls) == 22, 'missing negative control')
                return [{k: v for k, v in row.items() if k != 'message'} for row in controls]

            before, after = rows(before), rows(after)
        require(before == after, f'unexpected {name}')
        print('PASS supplied results reproduced', file)


def names(source, dest):
    from abi import c_header_warnings, interface
    from check import compile_source
    from proof_profile import Session
    from sumsq import require_sumsq
    from verification.frontend import checked_ir

    text = next(v for p, v in list(contents(source)) if p.as_posix() == 'src/temple.aid').decode()
    require(text.count('proc turnBack(') == 1, 'ambiguous entry')
    with Session():
        for key in ('turnBack', 'rewind'):
            code = text.replace('proc turnBack(', f'proc {key}(')
            module = compile_source(code, native_target())
            require_sumsq(module, ['radius'])
            checked_ir(code, module, True, require_sumsq=['radius'])
            warnings = list(c_header_warnings(module))
            require(len(warnings) == int(key == 'rewind'), 'missing or spurious C name warning')
            header = interface(module, 'c').encode()
            if key == 'turnBack':
                require(
                    header == (dest / 'build' / native_target() / 'module.h').read_bytes(), 'header changed'
                )
            for stdio in (False, True):
                client = (b'#include <stdio.h>\n' if stdio else b'') + header
                p = subprocess.run(
                    ['cc', '-x', 'c', '-std=c11', '-Werror', '-fsyntax-only', '-'],
                    input=client,
                    capture_output=True,
                    timeout=30,
                )
                reject = stdio and key == 'rewind'
                require(
                    (p.returncode != 0) == reject and (not reject or b'rewind' in p.stderr),
                    'wrong C result',
                )
                print('PASS C11', key, 'stdio', stdio, 'conflict' if reject else 'compatible', warnings)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = {
        'prepare': prepare,
        'compare': compare,
        'x86': x86,
        'reports': compare_reports,
        'names': names,
    }
    parser.add_argument('action', choices=actions)
    parser.add_argument('source', type=Path)
    parser.add_argument('dest', type=Path)
    args = parser.parse_args()
    actions[args.action](args.source.resolve(), args.dest.resolve())


if __name__ == '__main__':
    main()
