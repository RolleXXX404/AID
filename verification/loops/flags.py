"""Cross-check loop-carried booleans, short-circuiting and retry exits at O0–O3."""

from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import TARGETS
from bundle import generate
from check import compile_source
from loopir import POLICIES
from objectinfo import require
from verification.c11 import exercise
from verification.frontend import checked_ir
from verification.native import native_target
from verification.wasm_exports import command

HERE = Path(__file__).resolve()
SOURCE = HERE.with_suffix('.aid').read_text('ascii')
FUNCTIONS = ('any', 'parity', 'toggles', 'done', 'advanced')


def test_target(root, target, host, cross):
    wasm = target == 'wasm32'
    objects = [[] for _ in range(4)]
    declarations, clients, bundles = [], [], []
    for mode in POLICIES:
        # Link all policies together per optimization level. The JS driver
        # instantiates an independent module for each pair and needs no prefix.
        prefix = '' if wasm else f'mode{mode}__'
        text = SOURCE.replace('proc ', 'proc ' + prefix)
        module = compile_source(text, target, loops=mode)
        expected = [prefix + name for name in FUNCTIONS]
        require(list(module.exports) == expected, 'flag fixture and driver disagree')
        ir = checked_ir(text, module, True)
        require('alloca' not in ir, 'unexpected storage for loop flags')
        if not wasm:
            declarations.append(interface(module, 'target-c'))
            clients.append('{' + ', '.join(expected) + '},')
        for level, group in enumerate(objects):
            files, report = generate(
                module,
                text.encode(),
                level,
                not wasm,
                no_builtins=True,
                loops=mode,
                wasm_export=expected if wasm else (),
            )
            require(files['raw.ll'] == ir.encode(), 'bundle changed the checked input')
            if mode == 'expand':
                require('!llvm.loop' not in ir, 'expanded fixture retained a loop')
            else:
                edges = report['loops']['backedges']['raw']
                require(set(edges) == set(expected) and sum(edges.values()), 'missing retained loops')
                if mode == 'keep':
                    require(all(v == 1 for v in edges.values()), 'expected one loop per function')
            path = root / f'{mode}-O{level}'
            if wasm:
                path.mkdir()
                for name in ('module.wasm', 'module.mjs', 'module.d.mts'):
                    (path / name).write_bytes(files[name])
                bundles.append(path)
            else:
                obj = path.with_suffix('.o')
                obj.write_bytes(files['module.o'])
                group.append(obj)
    if wasm:
        command(root, 'node', HERE.with_suffix('.mjs'), *bundles)
        print(f'PASS Node {len(bundles)} direct Wasm bundles, loan and memory guards', flush=True)
    else:
        (root / 'flags.h').write_text('\n'.join(declarations), 'ascii')
        (root / 'modes.inc').write_text('\n'.join(clients), 'ascii')
        for level, group in enumerate(objects):
            print(f'Executing {target} O{level}', flush=True)
            exercise(root, target, group, cross, host, driver=HERE.with_suffix('.c'))
    calls = len(FUNCTIONS) * 256 * 36 * 2 * len(POLICIES) * len(objects)
    print(
        f'PASS {target}: {len(POLICIES)} identical Python/Rust IR pairs, {calls} calls per profile',
        flush=True,
    )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        '--cross', action='store_true', help='also run QEMU user and direct Node/Wasm clients'
    )
    args = parser.parse_args()
    host = native_target()
    for target in TARGETS if args.cross else (host,):
        with TemporaryDirectory(prefix='aid-loop-flags-') as name:
            test_target(Path(name), target, host, args.cross)


if __name__ == '__main__':
    main()
