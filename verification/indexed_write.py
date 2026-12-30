"""Compare direct variable stores with checked one-word slices on each backend."""

from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import TARGETS, emit_bundle
from objectinfo import require
from verification.blocks import checked
from verification.buffers import erase
from verification.c11 import exercise
from verification.frontend import ROOT
from verification.native import native_target


def main():
    source = (ROOT / 'examples/systems/indexed_write.aid').read_text('ascii')
    sliced = source.replace(
        'data[at_index].value +%= delta;', 'let item=slice_mut(data,at_index,1); item[0].value +%= delta;'
    ).replace('image[point] = pixel;', 'let item=slice_mut(image,point,1); item[0]=pixel;')
    require(sliced.count('slice_mut') == 2, 'missing slice controls')
    with TemporaryDirectory() as work:
        folder = Path(work)
        path = folder / 'checked.o'
        for target in TARGETS:
            module, direct, proofs = checked(source, target, 'expand')
            _, indirect, _ = checked(sliced, target, 'expand')
            _, plain, _ = checked(erase(source), target, 'expand')
            require(plain == direct and len(proofs) == 2, 'postcondition erasure in raw IR')
            require(
                'trunc i64' not in direct and 'alloca' not in direct, 'changed address width or allocation'
            )
            (folder / 'numbers.h').write_text(interface(module, 'target-c'), encoding='ascii')
            for level in range(4):
                files = emit_bundle(direct, target, level)
                require(files == emit_bundle(plain, target, level), 'contract changed emitted bytes')
                control = emit_bundle(indirect, target, level)
                same = files['obj'] == control['obj']
                require(level == 0 or same, 'optimized indexed store differs from a verified slice')
                for raw in [files['obj']] if same else [files['obj'], control['obj']]:
                    path.write_bytes(raw)
                    exercise(
                        folder,
                        target,
                        [path],
                        True,
                        native_target(),
                        driver=Path(__file__).with_suffix('.c'),
                    )
                print(
                    f'PASS {target} O{level} direct={len(files["obj"])} slice={len(control["obj"])} same_object={same}',
                    sha256(files['obj']).hexdigest(),
                    flush=True,
                )


if __name__ == '__main__':
    main()
