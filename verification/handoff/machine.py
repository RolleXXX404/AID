"""Link a checked C entry against independent status probes and the actual AID callees."""

from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import TARGETS, emit
from audit import closed
from check import compile_source
from objectinfo import require
from verification.c11 import exercise
from verification.frontend import checked_ir
from verification.native import native_target

from . import Rejected
from .adapter import bind_adapter
from .execution import identity
from .plan import analyze, read_plan

HERE = Path(__file__).parent
LAB = HERE.parent / 'lab'


def laboratory(target):
    source = (LAB / 'Handoff.aid').read_text('ascii')
    text = (LAB / 'Handoff.json').read_text('ascii')
    adapter = (LAB / 'Handoff.c').read_bytes()
    exits = {'done': 0, 'reject': 1}
    report = analyze(source, text, target=target, rust=True, adapter=adapter, exits=exits)
    require(report['status'] == 'proved', 'unproved handoff')
    module = compile_source(source, target=target)
    plan, contract, _, _ = read_plan(source, module, text)
    units = {name: (source, module) for name in module.exports}
    bound = bind_adapter(plan, contract, units, exits, adapter)
    require(
        report['adapter'] == bound.report and report['adapter_ir'] == bound.ir,
        'the checked entry differs from the one selected for linking',
    )
    return plan, contract, units, bound


def mixer(target, read):
    from verification.onair.handoff import bind, flow

    units, stages, closure = bind(read, target)
    plan, contract = flow(stages)
    require(len(closure['lemmas']) == 5, 'incomplete linkage proof')
    code = (HERE.parent / 'onair/handoff.c').read_bytes()
    exits = {'ready': 0, 'reject': 1}
    bound = bind_adapter(plan, contract, units, exits, code)
    for old, new in (
        (b'plan + 16', b'plan + 15'),
        (b'plan, plan + 16', b'plan + 4, plan'),
        (b'output, scratch', b'output, samples'),
        (b'locks[0]', b'locks[1]'),
        (b'!= 0', b'== 0'),
        (b'return 1', b'return 2'),
    ):
        require(old in code, 'missing mutation')
        try:
            bind_adapter(plan, contract, units, exits, code.replace(old, new, 1))
        except Rejected:
            continue
        raise ValueError(f'accepted a different adapter: {new!r}')
    print('PASS 6 OnAir adapter mutations, including a within-bounds pointer swap', flush=True)
    return plan, contract, units, bound


def stage_objects(folder, units, target, read):
    headers = []
    objects = {}
    seen = set()
    for name, (source, module) in units.items():
        if source in seen:
            continue
        seen.add(source)
        header = f'stage{len(seen)}.h'
        (folder / header).write_text(interface(module, 'target-c'), encoding='ascii')
        headers.append(f'#include "{header}"')
        objects[name] = checked_ir(source, module, True)

    def build(level):
        paths = []
        for name, ir in objects.items():
            if name == 'bus':
                from verification.onair.pipeline import bus_law
                from verification.research.matrix.compiler import build as matrix_build

                matrix, files = matrix_build(
                    read('aid/bus.matrix'), target=target, opt=level, schedule='tile', strict=True
                )
                bus_law(matrix)
                require(files['raw.ll'] == ir.encode(), 'different matrix implementation')
                obj = files['module.o']
            else:
                obj = emit(ir, target, 'obj', level)
            if target != 'wasm32':
                closed(obj, target=target, opt=level)
            path = folder / f'{name}.o'
            path.write_bytes(obj)
            paths.append(path)
        return paths

    return '\n'.join(headers), build


def check(target, read, folder):
    name = 'OnAir' if read else 'lab'
    plan, contract, units, bound = mixer(target, read) if read else laboratory(target)
    binding = bound.report['binding']
    print(f'{target} {name} schedule {identity(plan, contract)}', flush=True)
    print(
        f'PASS {binding["blocks"]} blocks, {binding["status_edges"]} edges, IR {bound.report["ir_sha256"]}',
        flush=True,
    )
    headers, build = stage_objects(folder, units, target, read)
    for level in range(4):
        path = folder / 'handoff.o'
        obj = emit(bound.ir, target, 'obj', level)
        path.write_bytes(obj)
        digest = sha256(obj).hexdigest()
        print(f'{target} {name} O{level} adapter {len(obj)} bytes {digest}', flush=True)
        for scripted in (True, False):
            (folder / 'declarations.h').write_text(
                f'#define ONAIR {int(bool(read))}\n#define SCRIPTED {int(scripted)}\n{headers}\n',
                encoding='ascii',
            )
            stages = [] if scripted else build(level)
            require(path.read_bytes() == obj, 'adapter changed before link')
            exercise(folder, target, [path, *stages], True, native_target(), driver=HERE / 'caller.c')
        counts = '216 scripted, 259 real' if read else '36 scripted, 260 real'
        print(f'PASS {target} {name} O{level} {counts} calls per runtime, same adapter', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--onair', type=Path, help='also validate the three-stage OnAir case')
    parser.add_argument('--target', choices=TARGETS)
    args = parser.parse_args()
    cases = [None]
    if args.onair:
        from verification.onair import case, MANIFEST

        cases.append(case(args.onair))
        print('OnAir SHA256SUMS', MANIFEST, flush=True)
    for read in cases:
        for target in [args.target] if args.target else TARGETS:
            with TemporaryDirectory() as work:
                check(target, read, Path(work))


if __name__ == '__main__':
    main()
