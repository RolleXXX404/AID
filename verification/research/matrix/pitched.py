"""Translation validation for the experimental transpose with a runtime pitch."""

from __future__ import annotations

import re

from aidwindow.lowering import Window
from .agreement import Rejected
from .ir import Address, Data, Interpreter, REG, need, parse_header, shape, strided_form
from .positions import Affine, Positions
from .proof import bv

INDEX = rf'({REG}|\d+)'
BINARY = re.compile(rf'(add|mul|lshr|and|shl|or disjoint) i(32|64) {INDEX}, {INDEX}')
GEP = re.compile(rf'getelementptr (?:inbounds )?i(8|32|64), ptr ({REG}), i(32|64) {INDEX}')
VECTOR_LOADS = dict(strided_form(n, w, variable=True) for n, w in ((4, 32), (8, 32), (4, 64), (8, 64)))


class Pitched(Interpreter):
    """Accept only the arithmetic and loads of this single, unconditional window."""

    def __init__(self, spec, target, profile=None):
        super().__init__(spec, target)
        need(len(self.law.views) == 2 and not self.law.guards, 'expected one input and one output')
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
            'wrong named axes, element widths or access rights',
        )
        self.bits = 32 if target == 'wasm32' else 64
        self.width = src.width
        self.addresses = Positions(Window(*src.shape, src.width), self.bits)
        self.registers['%pitch0'] = self.addresses.pitch
        self.registers['%p0'] = Address(src.name, self.addresses.literal(0))
        self.loads = VECTOR_LOADS if target == 'riscv64' and profile == 'rvv' else {}
        self.gathers = 0
        self.lanes = 0

    def header(self, line, law, target):
        need('readnone' not in line, 'the transpose uses both buffers')
        symbol = f'@aid_window_{law.name}('
        pitch = f', i{self.bits} %pitch0)'
        need(line.count(symbol) == 1 and line.count(pitch) == 1, 'wrong window symbol or pitch argument')
        logical = line.replace(symbol, f'@{law.name}(').replace(pitch, ')')
        return parse_header(logical, law, target)

    def index(self, s):
        if s.isdecimal():
            return self.addresses.literal(int(s))
        value = self.lookup(s)
        need(isinstance(value, Affine), 'address depends on unverified data')
        return value

    def instruction(self, rhs):
        proof = self.addresses
        if conversion := re.fullmatch(r'trunc i64 (\d+) to i32', rhs):
            k = int(conversion[1])
            need(self.bits == 32 and k < proof.window.words, 'unsupported truncation or logical index')
            return proof.define(0, k, f'((_ extract 31 0) {bv(k, 64)})')
        if a := BINARY.fullmatch(rhs):
            need(int(a[2]) == self.bits, 'wrong address arithmetic width')
            return proof.arithmetic(a[1], self.index(a[3]), self.index(a[4]))
        if m := GEP.fullmatch(rhs):
            base = self.address(m[2])
            need(int(m[1]) in (8, self.width), 'bad GEP units')
            if base.name == 'src':
                need(int(m[3]) == self.bits, 'wrong pitch index width')
                return Address(base.name, proof.address(base.offset, self.index(m[4]), int(m[1]) // 8))
            # A fixed output store also uses i32 indices on 64-bit targets.
            need(
                m[4].isdecimal() and int(m[4]) < 1 << (min(self.bits, int(m[3])) - 1),
                'pitch-dependent or unknown output offset',
            )
            return super().instruction(rhs)
        if rhs.startswith(('load ', 'shufflevector ', 'insertelement ', 'extractelement ')):
            return super().instruction(rhs)
        for lanes, width, pattern in self.strided:
            if m := pattern.fullmatch(rhs):
                base = self.address(m[1])
                stride = self.index(m[2])
                need(
                    base.name == 'src'
                    and width == self.width
                    and (stride.scale, stride.bias) == (proof.size, 0),
                    'RVV requires one full input row per byte stride',
                )
                self.gathers += 1
                self.lanes += lanes
                terms = []
                for i in range(lanes):
                    offset = proof.address(base.offset, stride, i)
                    value = self.access_at(Address('src', offset), f'i{width}', proof.size)
                    terms.append(value.live()[0])
                return Data(width, tuple(terms))
        raise Rejected('M11', f'unsupported pitched instruction: {rhs[:120]}')

    def access_at(self, address, ty, align, store=None):
        need(self.on == 'true', 'conditional memory access in transpose')
        if address.name != 'src':
            return super().access_at(address, ty, align, store)
        n, w = shape(ty)
        proof = self.addresses
        need(w == self.width and int(align) == proof.size and store is None, 'invalid window access')
        terms = []
        for i in range(n):
            pos = address.offset
            if i:
                pos = proof.address(pos, proof.literal(i), proof.size)
            terms.append(self.q.inputs['src', proof.load(pos)])
        return Data(w, tuple(terms))

    def verify(self, ir):
        law = super().check(ir)
        locations = self.addresses.prove()
        return law, locations
