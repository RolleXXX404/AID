"""Verify three compositions as separate and fused objects, then execute both."""

from pathlib import Path
import shutil
import tempfile

from aidllvm import TARGETS
from audit import closed
from objectinfo import require
from verification.cross import FLAGS
from verification.lumen.execution import run
from verification.native import native_target
from verification.vector.checks import CFLAGS, FREESTANDING

from .compiler import build

HERE = Path(__file__).parent
STAGES = (('floor', 'ceiling', 'clip'), ('transpose', 'restore', 'identity'), ('transform', 'bias', None))


def source(key):
    sub = 'cases' if key in ('transpose', 'transform') else 'pipelines'
    return (HERE / sub / (key + '.aid')).read_text()


def compile_all(work, target, level):
    objects = []
    headers = []
    for first, second, ref in STAGES:
        for unit, options in (
            (first, {}),
            (second, {}),
            (first, dict(then=source(second), against=source(ref) if ref else None)),
        ):
            checked, files = build(source(unit), target=target, opt=level, strict=True, **options)
            require(not checked.rejected and checked.selected.opt == level, 'unexpected fallback')
            if options:
                require(
                    checked.pipeline and checked.pipeline.intermediate.name not in checked.spec.law.views,
                    'public intermediate',
                )
            key = checked.spec.law.name
            objects.append(f'{key}.o')
            (work / objects[-1]).write_bytes(files['module.o'])
            if target != 'wasm32':
                headers.append(files['module.h'])
    (work / 'entrypoints.h').write_bytes(b'\n'.join(headers))
    return objects


def execute(work, target, objects):
    cc = shutil.which('clang-19') or shutil.which('clang')
    require(cc, 'need clang')
    driver = HERE / 'fusion_cases.c'
    if target == 'wasm32':
        run(work, cc, '--target=wasm32', *CFLAGS, *FREESTANDING, '-c', driver, '-o', 'driver.o')
        run(work, 'wasm-ld', '--no-entry', '--export=test_cases', 'driver.o', *objects, '-o', 'cases.wasm')
        js = "const b=require('fs').readFileSync('cases.wasm');const i=new WebAssembly.Instance(new WebAssembly.Module(b),{});process.exit(i.exports.test_cases())"
        run(work, 'node', '-e', js)
        return
    if target == native_target():
        run(work, 'cc', *CFLAGS, '-I.', '-no-pie', '-fno-tree-vectorize', driver, *objects, '-o', 'host')
        run(work, work / 'host')
    flags = [
        cc,
        f'--target={target}-linux-gnu',
        *FLAGS[target],
        *CFLAGS,
        *FREESTANDING,
        '-fno-pie',
        '-I.',
        '-c',
    ]
    run(work, *flags, driver, '-o', 'driver.o')
    run(work, *flags, HERE.parents[1] / 'cross.c', '-o', 'entry.o')
    run(work, 'ld.lld', '-static', '-e', '_start', 'entry.o', 'driver.o', *objects, '-o', 'cases')
    closed((work / 'cases').read_bytes())
    run(work, 'qemu-' + target, work / 'cases')


def main():
    with tempfile.TemporaryDirectory() as name:
        work = Path(name)
        for target in TARGETS:
            for level in range(4):
                objects = compile_all(work, target, level)
                execute(work, target, objects)
                print(
                    f'PASS {target} O{level}: {len(objects)} strict objects, 4096 inputs per pipeline',
                    flush=True,
                )
    print(f'PASS 3 pipelines, 144 builds, host={native_target()}, 4 native, 12 QEMU, 4 Node', flush=True)


if __name__ == '__main__':
    main()
