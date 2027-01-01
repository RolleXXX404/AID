"""Compare checked common guards against explicit early exits on the same atomic inputs."""

from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import emit_bundle
from check import compile_source
from objectinfo import require
from semantic_verify import checked
from verification.c11 import exercise
from verification.frontend import ROOT, checked_ir
from verification.native import native_target

SOURCE = (ROOT / 'examples/systems/checked_choice.aid').read_text(encoding='ascii')


def uncontracted(text):
    head, rest = text.split('    ensures [')
    return head + '    {' + rest.split('    ] {')[1]


def direct():
    head = SOURCE.split('    let safe =')[0]
    return (
        head
        + """    guard i < 4 else return 9;
    guard acquire(primary) != 0 || acquire(backup) != 0 else return 9;
    return table[i];
}
"""
    )


def versions(target):
    for source in (SOURCE, direct()):
        module = compile_source(source, target)
        ir = checked_ir(source, module, True)
        bare = uncontracted(source)
        require(ir == checked_ir(bare, compile_source(bare, target), True), 'contracts changed raw IR')
        require(ir.count('load atomic i32') == 3, 'wrong number of acquire sites')
        yield ir, interface(module, 'target-c')


def check(cross):
    host = native_target()
    _, err, _ = checked(SOURCE, 'wasm32', True)
    require(err and err.code == 'E07', 'single-threaded Wasm profile must refuse signals')
    print('PASS wasm32 E07 in Python and Rust')
    with TemporaryDirectory(prefix='aid-choice-') as name:
        folder = Path(name)
        obj = folder / 'choice.o'
        for target in ('aarch64', 'riscv64', 'x86_64') if cross else (host,):
            pair = tuple(versions(target))
            for level in range(4):
                artifacts = []
                for ir, header in pair:
                    bundle = emit_bundle(ir, target, level)
                    require(bundle['ir'].count(b'load atomic i32') == 3, 'optimized away an acquisition')
                    if target == 'aarch64':
                        require(bundle['asm'].count(b'ldar\t') == 3, 'wrong AArch64 load sequence')
                    obj.write_bytes(bundle['obj'])
                    (folder / 'choice.h').write_text(header, encoding='ascii')
                    exercise(folder, target, [obj], cross, host, driver=Path(__file__).with_suffix('.c'))
                    artifacts.append(bundle)
                a, b = artifacts
                print(
                    f'PASS {target} O{level} per profile 2 x 250 calls, three acquire sites per function, '
                    f'object bytes {len(a["obj"])} / {len(b["obj"])}, '
                    f'equal object={a["obj"] == b["obj"]} assembly={a["asm"] == b["asm"]}',
                    flush=True,
                )


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        '--cross', action='store_true', help='include AArch64, RV64, x86-64 under QEMU user'
    )
    check(parser.parse_args().cross)
