"""Verify the use of the small-angle functions in a local copy of Horizon."""

from hashlib import sha256
from pathlib import Path
import argparse
import shutil
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import TARGETS, emit
from bundle import generate
from check import compile_with_proofs
from flow import Branch, Compute, Finish, Store
from objectinfo import require
from postcheck import group_claims
from verification.arithmetic.angle_proof import LIMITS, helper
from verification.arithmetic.precision import SELECTORS, template
from verification.frontend import ROOT, checked_ir
from verification.c11 import exercise
from verification.native import native_target


def graph_values(module, name, args=None):
    """Expand only straight-line, pure helpers. Preserve operand order, types,
    guard edges, destinations and store order. Compare the resulting DAGs."""
    graph = module.graphs[name]
    env = {} if args is None else {f'p{i}': v for i, v in enumerate(args)}
    events = []

    def value(r):
        return env.get(r.key, ('word', r.key, r.width, r.domain.name.s if r.domain else None))

    for block in graph.blocks:
        for inst in block.instructions:
            if isinstance(inst, Compute):
                operands = tuple(value(r) for r in inst.args)
                if inst.op == 'bind':
                    (term,) = operands
                elif inst.op == 'call':
                    require(args is None and inst.resource in ('sin_small', 'cos_small'), 'unexpected call')
                    term = graph_values(module, inst.resource, operands)
                else:
                    require(inst.op in ('>=', '<=', '*', '/', '-'), 'unsupported expression in rotation')
                    term = (inst.op, inst.result.width, operands)
                env[inst.result.key] = term
            elif isinstance(inst, Store):
                events.append((block.label, 'store', inst.resource, inst.index, value(inst.value)))
            else:
                raise ValueError('unexpected instruction')
        end = block.end
        if args is not None:
            require(
                len(graph.blocks) == 1 and not events and isinstance(end, Finish),
                'unexpected helper effects',
            )
            return value(end.result)
        if isinstance(end, Branch):
            events.append((block.label, 'branch', value(end.condition), end.yes, end.no))
        else:
            require(isinstance(end, Finish), 'unexpected terminator')
            events.append((block.label, 'return', value(end.result)))
    return events


def paired_run(old, obj, module, width):
    tool = shutil.which('llvm-objcopy-19') or shutil.which('llvm-objcopy')
    require(tool, 'llvm-objcopy needed for comparing native entry points')
    with TemporaryDirectory() as work:
        folder = Path(work)
        (folder / 'old.o').write_bytes(old)
        (folder / 'new.o').write_bytes(obj)
        subprocess.run(
            [tool, '--prefix-symbols=ref_', 'old.o', 'ref.o'], cwd=folder, check=True, timeout=30
        )
        header = (
            interface(module, 'target-c')
            + '\ntypedef '
            + ('float' if width == 32 else 'double')
            + ' Real;\n'
        )
        (folder / 'numbers.h').write_text(header, encoding='ascii')
        exercise(
            folder,
            module.target,
            [folder / 'ref.o', folder / 'new.o'],
            True,
            native_target(),
            driver=Path(__file__).with_suffix('.c'),
            fp=True,
        )


def integrate(text):
    """Adapt only the three known numerical sites in the pinned input."""
    lines = text.splitlines()
    for field, function in [('dc', 'cos_small'), ('ds', 'sin_small')]:
        hits = [i for i, line in enumerate(lines) if line.startswith(f'    ray.{field} = ')]
        require(len(hits) == 1, 'ambiguous rotation field')
        lines[hits[0]] = f'    ray.{field} = {function}(h);'
    square = '    let z = h * h;'
    require(lines.count(square) == 1, 'ambiguous rotation argument')
    lines.remove(square)
    at = next(i for i, line in enumerate(lines) if line.startswith('proc launch('))
    lines.insert(at, (ROOT / 'library/angles.aid').read_text('ascii'))
    return '\n'.join(lines) + '\n'


def artifact(text, target, width, library):
    module, proofs = compile_with_proofs(text, target, loops='keep')
    if library:
        for name in LIMITS[width]:
            helper(module, name, width)
        launch = next(p for p in proofs if p.procedure == 'launch')
        require(launch.call_checks == 2, 'the two domain checks are missing')
    ir = checked_ir(text, module, True)
    if target == 'wasm32':
        files, _ = generate(
            module, text.encode(), 3, False, wasm_export=('launch', 'march', 'sample', 'residual')
        )
        return module, files['module.wasm']
    return module, emit(ir, target, 'obj', 3, pic=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('horizon', type=Path)
    args = parser.parse_args()
    text, refs = template(args.horizon)
    body = integrate(text)
    with group_claims(8):
        for width in LIMITS:
            precision = f'f{width}'
            src = (SELECTORS / (precision + '.aid')).read_text() + '\n' + body
            for target in TARGETS:
                baseline, old = artifact(refs[precision], target, width, False)
                selected, obj = artifact(src, target, width, True)
                require(
                    graph_values(baseline, 'launch') == graph_values(selected, 'launch'),
                    'different rotation',
                )
                require(len(old) == len(obj), 'unexpected object size change')
                if target in ('aarch64', 'wasm32'):
                    require(old == obj, f'{precision} on {target}: different code after inlining')
                if target != 'wasm32':
                    paired_run(old, obj, selected, width)
                print(
                    f'PASS {precision} {target} identical operation graph, O3 {len(obj)} bytes '
                    f'byte_equal={old == obj} {sha256(obj).hexdigest()}',
                    flush=True,
                )


if __name__ == '__main__':
    main()
