"""Cross-check one-bit return values across C11, Rust and Wasm call boundaries."""

from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import re

from abi import interface
from aidllvm import TARGETS, emit_bundle
from check import compile_source
from objectinfo import require
from verification.c11 import exercise, execute
from verification.frontend import ROOT, checked_ir
from verification.native import native_target

HERE = Path(__file__).resolve()
SRC = (ROOT / 'examples/systems/flags.aid').read_text(encoding='ascii')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        '--cross', action='store_true', help='also link freestanding C11 clients in QEMU and Node'
    )
    args = parser.parse_args()
    host = native_target()
    plain = re.sub(r'\s+ensures \[[^]]+\]', '', SRC)
    require(plain != SRC and 'ensures' not in plain, 'failed to remove only proof clauses')
    with TemporaryDirectory(prefix='aid-flags-') as name:
        work = Path(name)
        for target in TARGETS if args.cross else (host,):
            full = compile_source(SRC, target)
            ir = checked_ir(SRC, full, True)
            require(
                ir == checked_ir(plain, compile_source(plain, target), True),
                'contract changed flag lowering',
            )
            (work / 'flags.h').write_text(interface(full, 'target-c'), encoding='ascii')
            if target == host:
                (work / 'flags.rs').write_text(interface(full, 'rust'), encoding='ascii')
                (work / 'client.rs').write_bytes(HERE.with_suffix('.rs').read_bytes())
            for level in range(4):
                files = emit_bundle(ir, target, level, no_builtins=True)
                obj = work / 'flags.o'
                obj.write_bytes(files['obj'])
                exercise(work, target, [obj], args.cross, host, driver=HERE.with_suffix('.c'))
                if target == host:
                    execute(
                        work,
                        'rustc',
                        '--edition=2024',
                        '-Dwarnings',
                        'client.rs',
                        '-C',
                        'link-arg=flags.o',
                        '-o',
                        'rust-client',
                    )
                    execute(work, work / 'rust-client')
                    print(f'PASS native Rust {host} O{level}', flush=True)
                print(
                    f'PASS flags {target} O{level}: 327680 calls per client, {len(files["obj"])} object bytes',
                    flush=True,
                )


if __name__ == '__main__':
    main()
