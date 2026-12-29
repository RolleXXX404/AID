"""Static 8x8 transpose from a wider surface. No new syntax, object export or FFI.

The layout planner can be wrong. Project every physical input load in both
raw and optimized IR onto the independent logical law before any execution.
"""

from argparse import ArgumentParser
from collections import Counter
import json
import os
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from unittest.mock import patch

from aidllvm import TARGETS, emit, emit_bundle, resolve_simd, version
from audit import closed
from objectinfo import require
from syntax import AidError
from verification.lumen import digest, output
from verification.lumen.execution import run
from verification.native import native_target
from verification.system_contracts import replay
from verification.proof import z3_api

from .agreement import agree, Rejected
from .compiler import compile_matrix
from .fusion_cross import execute
from .ir import Address, Data, Interpreter, REG, need, shape

HERE = Path(__file__).parent
GEP = re.compile(rf'getelementptr (?:inbounds )?i(8|32|64), ptr ({REG}), i(32|64) (\d+)')
RAW = re.compile(r'(  %v[0-9]+ = getelementptr i(?:32|64), ptr %p0, i(?:32|64) )([0-9]+)')


def source(bits):
    text = (HERE / 'cases/transpose.aid').read_text('ascii')
    return (
        text.replace('Row=2, Col=3', 'Row=8, Col=8')
        .replace('u64', f'u{bits}')
        .replace('matrix transpose', f'matrix from_surface{bits}')
    )


def lower(flat, *, pitch=13, exchange=False):
    """Planner uses a base offset and a constant row step, in words."""

    def place(m):
        index = int(m[2])
        if exchange and index in (0, 1):
            index = 1 - index
        physical = 29 + (index >> 3) * pitch + (index & 7)
        return m[1] + str(physical)

    ir, count = RAW.subn(place, flat)
    require(count == 64, 'expected a direct load of each input word')
    return ir


class Surface(Interpreter):
    """Fixed experiment only: (x,y)=(3,2), width 11, height 10, pitch 13."""

    def __init__(self, spec, target):
        super().__init__(spec, target)
        src, dst = self.law.views.values()
        need(
            src.name == 'src'
            and src.mode == 'loan'
            and tuple(src.axes) == ('Row', 'Col')
            and tuple(src.shape) == (8, 8)
            and dst.name == 'dst'
            and dst.mode == 'edit'
            and tuple(dst.axes) == ('Col', 'Row')
            and src.width == dst.width,
            'wrong matrix signature',
        )
        # Enumerate physical cells row by row. The last row is not padded.
        self.cells = {}
        for pos in range(128):
            row, column = divmod(pos, 13)
            if row >= 2 and 3 <= column < 11:
                self.cells[pos] = len(self.cells)
        need(len(self.cells) == 64 and self.cells[127] == 63, 'incomplete projection')
        self.loaded = []

    def instruction(self, rhs):
        if address := GEP.fullmatch(rhs):
            base = self.address(address[2])
            if base.name == 'src':
                idx = int(address[4])
                byte = base.offset + idx * (int(address[1]) // 8)
                need(
                    idx < (1 << (int(address[3]) - 1))
                    and 0 <= byte < 128 * self.law.views['src'].width // 8,
                    'address outside the physical surface',
                )
                return Address(base.name, byte)
        return super().instruction(rhs)

    def access_at(self, a, ty, align, store=None):
        if a.name != 'src':
            return super().access_at(a, ty, align, store)
        n, w = shape(ty)
        need(
            w == self.law.views['src'].width and int(align) == w // 8 and a.offset % (w // 8) == 0,
            'wrong physical load width or alignment',
        )
        need(store is None and self.on == 'true', 'expected unconditional reads only')
        result = []
        for lane in range(n):
            pos = a.offset // (w // 8) + lane
            need(pos in self.cells, 'read outside the selected rectangle')
            self.loaded.append(pos)
            result.append(self.q.inputs['src', self.cells[pos]])
        return Data(w, tuple(result))

    def check(self, ir):
        proof = super().check(ir)
        need(sorted(self.loaded) == sorted(self.cells), 'repeated or missing physical load')
        return proof


def controls(item, raw, optimized):
    spec = item.spec
    target = item.target
    w = spec.law.views['src'].width
    flat = item.selected.raw
    try:
        agree(source(w).replace('src[i,j]', 'src[j,i]'))
    except AidError as ex:
        require(ex.code == 'M04', 'wrong axis refusal')
    else:
        raise ValueError('accepted swapped axes')
    extra = f'  %extra = load i{w}, ptr %p0, align {w // 8}\n'
    base = raw.replace('entry:\n', 'entry:\n' + extra, 1)
    after = optimized.replace('entry:\n', 'entry:\n' + extra, 1)
    swap = lower(flat, exchange=True)
    opt_swap = emit(swap, target, 'ir', item.selected.opt, simd=item.selected.profile).decode()
    for change, code in [
        (lower(flat, pitch=12), 'M11'),
        (lower(flat, pitch=14), 'M11'),
        (base, 'M11'),
        (after, 'M11'),
        (swap, 'M12'),
        (opt_swap, 'M12'),
    ]:
        require(change not in (raw, optimized), 'control unchanged')
        try:
            Surface(spec, target).check(change)
        except Rejected as ex:
            require(
                ex.code == code and (code != 'M12' or ex.detail.get('witness')), f'wrong rejection: {ex}'
            )
        else:
            raise ValueError('incorrect physical implementation accepted')
    return 7


def build(work, solver, target, profile, level, bits):
    item = compile_matrix(source(bits), target=target, opt=level, profile=profile, strict=True)
    require(not item.rejected and item.selected.opt == level, 'unexpected fallback')
    raw = lower(item.selected.raw)
    logical = item.spec
    before = Surface(logical, target).check(raw)
    optimized = emit(raw, target, 'ir', level, simd=profile).decode()
    after = Surface(logical, target).check(optimized)
    proofs = []
    for proof in (before, after):
        require(len(proof.clauses) == 65, 'incomplete proof')
        replay(solver, proof.script, len(proof.clauses), False)
        proofs.append(
            dict(
                bytes=len(proof.script),
                claims=len(proof.clauses),
                sha256=digest(proof.script.encode()),
                ns=proof.ns,
            )
        )
    negative = controls(item, raw, optimized) if level == 3 and profile else 0
    products = emit_bundle(raw, target, level, simd=profile)
    require(products['ir'] == optimized.encode(), 'backend changed after validation')
    if target != 'wasm32':
        closed(products['obj'])
    (work / f'w{bits}.o').write_bytes(products['obj'])
    return dict(
        bits=bits,
        object_sha256=digest(products['obj']),
        object_bytes=len(products['obj']),
        controls=negative,
        proofs=proofs,
    )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--json', type=Path, required=True)
    path = parser.parse_args().json
    output(path)
    rows = []
    counts = Counter()
    solver = z3_api()
    for target in TARGETS:
        settings = [(i, None) for i in range(4)] + [(3, resolve_simd(target, 'auto'))]
        for level, profile in settings:
            with TemporaryDirectory() as name:
                work = Path(name)
                tests = [build(work, solver, target, profile, level, w) for w in (32, 64)]
                extra = (
                    {'QEMU_CPU': 'rv64,v=true,vlen=128,elen=64,vext_spec=v1.0'} if profile == 'rvv' else {}
                )
                with patch.dict(os.environ, extra):
                    execute(work, target, ['w32.o', 'w64.o'], driver=HERE / 'physical.c')
                counts['Node' if target == 'wasm32' else 'QEMU'] += 1
                if target == native_target():
                    counts['native'] += 1
                if profile == 'rvv':
                    for vlen in (256, 512):
                        run(
                            work,
                            'qemu-riscv64',
                            '-cpu',
                            f'rv64,v=true,vlen={vlen},elen=64,vext_spec=v1.0',
                            work / 'cases',
                        )
                        counts['QEMU'] += 1
                rows.append(dict(target=target, level=level, profile=profile, tests=tests))
                print(
                    f'PASS {target} O{level} {profile or "scalar"}: u32 + u64, 260 claims and replays',
                    flush=True,
                )
    controls_count = sum(t['controls'] for r in rows for t in r['tests'])
    require(len(rows) == 20 and controls_count == 56, 'incomplete trial')
    print('PASS 40 physical layouts, 5200 claims replayed, 56 negative controls')
    print('PASS', dict(counts), 4096 * sum(counts.values()), 'calls including complementary row padding')
    with path.open('x') as out:
        json.dump(dict(llvm=version(), host=native_target(), runs=counts, builds=rows), out, indent=2)
        out.write('\n')


if __name__ == '__main__':
    main()
