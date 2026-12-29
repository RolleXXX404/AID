"""Pack independent lanes of a verified, unrolled unsigned min/max reduction.

Read the typed LLVM graph through the C API, never AID names or input spelling.
Unsupported shapes keep the original scalar IR. Only this module's recognizer
can construct a plan. The builder is entered after the complete function matches.
"""

from __future__ import annotations

import ctypes as C
from dataclasses import dataclass

# LLVM 19 llvm-c/Core.h, LLVMOpcode and LLVMIntPredicate.
RET, BR, ADD, SUB, MUL, SHL, LSHR, AND, OR, XOR = 1, 2, 8, 10, 12, 20, 21, 23, 24, 25
LOAD, GEP, ICMP, PHI = 27, 29, 42, 44
UGT, UGE, ULT, ULE = 34, 35, 36, 37
TOTAL = {ADD, SUB, MUL, SHL, LSHR, AND, OR, XOR, ICMP}


def bind_api(bind):
    ptr, num, text = C.c_void_p, C.c_uint, C.c_char_p
    array = C.POINTER(ptr)
    for name in ('GetParam', 'GetSuccessor', 'GetIncomingBlock', 'GetIncomingValue'):
        bind(name, ptr, ptr, num)
    for name in (
        'GetCondition',
        'GetReturnType',
        'GlobalGetValueType',
        'GetGEPSourceElementType',
        'IsAConstantInt',
        'ConstNull',
        'ConstAllOnes',
        'Int16TypeInContext',
        'GetPoison',
        'CreateBuilderInContext',
    ):
        bind(name, ptr, ptr)
    for name in (
        'GetInstructionOpcode',
        'GetNumOperands',
        'CountParams',
        'GetLinkage',
        'CountIncoming',
        'GetAlignment',
        'GetNumSuccessors',
        'GetICmpPredicate',
        'GetIntTypeWidth',
        'GetNUW',
        'GetNSW',
        'GetExact',
        'IsInBounds',
    ):
        bind(name, num, ptr)
    bind('ConstIntGetZExtValue', C.c_uint64, ptr)
    bind('ConstInt', ptr, ptr, C.c_uint64, C.c_int)
    bind('VectorType', ptr, ptr, num)
    bind('ConstVector', ptr, array, num)
    bind('InsertBasicBlockInContext', ptr, ptr, ptr, text)
    bind('PositionBuilderAtEnd', None, ptr, ptr)
    bind('DisposeBuilder', None, ptr)
    bind('BuildGEP2', ptr, ptr, ptr, ptr, array, num, text)
    bind('BuildLoad2', ptr, ptr, ptr, ptr, text)
    bind('SetAlignment', None, ptr, num)
    bind('BuildSelect', ptr, ptr, ptr, ptr, ptr, text)
    bind('BuildShuffleVector', ptr, ptr, ptr, ptr, ptr, text)
    bind('BuildZExt', ptr, ptr, ptr, ptr, text)
    bind('BuildBitCast', ptr, ptr, ptr, ptr, text)
    bind('BuildRet', ptr, ptr, ptr)
    for name in ('BuildICmp', 'BuildBinOp'):
        bind(name, ptr, ptr, num, ptr, ptr, text)
    bind('LookupIntrinsicID', num, text, C.c_size_t)
    bind('GetIntrinsicDeclaration', ptr, ptr, num, array, C.c_size_t)
    bind('BuildCall2', ptr, ptr, ptr, ptr, array, num, text)


class _Skip(Exception):
    """No transformation. This is only raised during recognition."""


def need(test):
    if not test:
        raise _Skip


@dataclass(frozen=True)
class _Literal:
    value: int  # LLVM constant, kept alive by the original module


@dataclass(frozen=True)
class _Step:
    op: int
    predicate: int
    ty: int
    left: int | _Literal
    right: int | _Literal


@dataclass(frozen=True)
class _Lane:
    index: int
    steps: tuple[_Step, ...]
    guards: tuple[int, ...]
    candidate: int

    def shape(self):
        def slot(val):
            return val if isinstance(val, int) else None

        return (
            self.guards,
            self.candidate,
            tuple((s.op, s.predicate, s.ty, slot(s.left), slot(s.right)) for s in self.steps),
        )


@dataclass(frozen=True)
class _Plan:
    source: int
    word: int
    width: int
    seed: int
    maximum: bool
    lanes: tuple[_Lane, ...]


class _Reader:
    def __init__(self, lib, fn):
        self.lib = lib
        self.block = lib.LLVMGetFirstBasicBlock(fn)
        self.inst = lib.LLVMGetFirstInstruction(self.block)
        self.source = lib.LLVMGetParam(fn, 0)
        self.word = lib.LLVMGetReturnType(lib.LLVMGlobalGetValueType(fn))
        need(lib.LLVMGetTypeKind(self.word) == 8)  # integer
        self.width = lib.LLVMGetIntTypeWidth(self.word)
        need(self.width in (32, 64))

    def opcode(self):
        need(self.inst)
        return self.lib.LLVMGetInstructionOpcode(self.inst)

    def pop(self, op):
        need(self.opcode() == op)
        inst = self.inst
        self.inst = self.lib.LLVMGetNextInstruction(inst)
        return inst

    def enter(self, block):
        need(not self.inst and block and self.lib.LLVMGetNextBasicBlock(self.block) == block)
        self.block = block
        self.inst = self.lib.LLVMGetFirstInstruction(block)

    def number(self, value):
        need(
            self.lib.LLVMIsAConstantInt(value)
            and self.lib.LLVMGetIntTypeWidth(self.lib.LLVMTypeOf(value)) in (32, 64)
        )
        return self.lib.LLVMConstIntGetZExtValue(value)

    def jump(self):
        end = self.pop(BR)
        need(self.lib.LLVMGetNumSuccessors(end) == 1)
        return self.lib.LLVMGetSuccessor(end, 0)

    def join(self, other):
        lib = self.lib
        taken = self.block
        dest = self.jump()
        self.enter(other)
        need(self.jump() == dest)
        self.enter(dest)
        phi = self.pop(PHI)
        need(lib.LLVMCountIncoming(phi) == 2 and lib.LLVMTypeOf(phi) == self.word)
        paths = {lib.LLVMGetIncomingBlock(phi, i): lib.LLVMGetIncomingValue(phi, i) for i in range(2)}
        need(taken != other and taken in paths and other in paths)
        return phi, paths[taken], paths[other]

    def lane(self):
        lib = self.lib
        addr = self.pop(GEP)
        need(lib.LLVMGetGEPSourceElementType(addr) == self.word and not lib.LLVMIsInBounds(addr))
        need(lib.LLVMGetNumOperands(addr) == 2 and lib.LLVMGetOperand(addr, 0) == self.source)
        index = lib.LLVMGetOperand(addr, 1)
        need(self.number(index) < 64)
        load = self.pop(LOAD)
        need(lib.LLVMGetOperand(load, 0) == addr and lib.LLVMTypeOf(load) == self.word)
        need(not lib.LLVMGetVolatile(load) and not lib.LLVMGetOrdering(load))
        need(lib.LLVMGetAlignment(load) == self.width // 8)

        # The only load is unconditional. All nested true arms are pure
        # and total. No call, write, dynamic shift, or early exit can match.
        ops, tests, other = [], [], []
        while True:
            while self.opcode() in TOTAL:
                ops.append(self.pop(self.opcode()))
            br = self.pop(BR)
            need(lib.LLVMGetNumSuccessors(br) == 2)
            tests.append(lib.LLVMGetCondition(br))
            other.append(lib.LLVMGetSuccessor(br, 1))
            self.enter(lib.LLVMGetSuccessor(br, 0))
            if self.opcode() == BR and lib.LLVMGetNumSuccessors(self.inst) == 1:
                break

        cond = tests.pop()
        need(ops and cond == ops.pop() and lib.LLVMGetInstructionOpcode(cond) == ICMP)
        pred = lib.LLVMGetICmpPredicate(cond)
        need(pred in (UGT, UGE, ULT, ULE))
        merged, value, old = self.join(other.pop())
        left, right = (lib.LLVMGetOperand(cond, i) for i in range(2))
        need((left, right) in ((value, old), (old, value)))
        maximum = (left == value) == (pred in (UGT, UGE))
        for branch in reversed(other):
            phi, active, inactive = self.join(branch)
            need(active == merged and inactive == old)
            merged = phi

        # Values must belong to this lane or be constants. In particular,
        # no operation or mask can depend on the previous accumulator.
        slots = {load: 0}

        def operand(x):
            if lib.LLVMIsAConstantInt(x):
                return _Literal(x)
            need(x in slots)
            return slots[x]

        steps = []
        for inst in ops:
            op = lib.LLVMGetInstructionOpcode(inst)
            a, b = (lib.LLVMGetOperand(inst, i) for i in range(2))
            ty = lib.LLVMTypeOf(a)
            need(
                ty == self.word
                or (
                    op in (AND, OR, XOR)
                    and lib.LLVMGetTypeKind(ty) == 8
                    and lib.LLVMGetIntTypeWidth(ty) == 1
                )
            )
            if op in (SHL, LSHR):
                need(self.number(b) < self.width)
            if op in (ADD, SUB, MUL, SHL):
                need(not lib.LLVMGetNUW(inst) and not lib.LLVMGetNSW(inst))
            if op == LSHR:
                need(not lib.LLVMGetExact(inst))
            p = lib.LLVMGetICmpPredicate(inst) if op == ICMP else 0
            steps.append(_Step(op, p, ty, operand(a), operand(b)))
            slots[inst] = len(steps)
        need(value in slots and all(x in slots for x in tests))
        return (
            _Lane(index, tuple(steps), tuple(slots[x] for x in tests), slots[value]),
            old,
            merged,
            maximum,
        )

    def plan(self):
        first, seed, previous, kind = self.lane()
        self.number(seed)
        shape, base = first.shape(), self.number(first.index)
        lanes = [first]
        while self.opcode() != RET:
            lane, old, merged, maximum = self.lane()
            need(old == previous and maximum == kind and lane.shape() == shape)
            need(self.number(lane.index) == base + len(lanes))
            lanes.append(lane)
            previous = merged
        need(len(lanes) * self.width >= 128)
        ret = self.pop(RET)
        need(self.lib.LLVMGetNumOperands(ret) == 1 and self.lib.LLVMGetOperand(ret, 0) == previous)
        need(not self.inst and not self.lib.LLVMGetNextBasicBlock(self.block))
        return _Plan(self.source, self.word, self.width, seed, kind, tuple(lanes))


def significant_bits(op, left, right, shift=None):
    """Upper bound in 0..32. Inputs denote the sets [0,2**left), [0,2**right)."""
    if op == AND:
        return min(left, right)
    if op in (OR, XOR):
        return max(left, right)
    if op == LSHR:
        return max(0, left - shift)
    if op == SHL:
        return min(32, left + shift)
    if op == ADD:
        return min(32, max(left, right) + 1)
    if op == MUL:
        return min(32, left + right)
    return 32


def _halfword_products(lib, rows):
    """Track a conservative significant bit count across *all* packet lanes.

    Every value in slot i is below 2**bits[i]. No branch assumptions,
    no truncation and no extra LLVM flags. Unhandled operations get 32
    bits, in particular subtraction can wrap all the way to UINT32_MAX.
    """
    low = high = False
    bits = [32]
    products, shifts = {}, {}

    def limit(values):
        if isinstance(values[0], int):
            return bits[values[0]]
        return max(lib.LLVMConstIntGetZExtValue(x.value).bit_length() for x in values)

    for pos, group in enumerate(zip(*(row.steps for row in rows), strict=True), 1):
        step = group[0]
        x, y = step.left, step.right
        a = limit([s.left for s in group])
        b = limit([s.right for s in group])
        shift = None
        if step.op == AND:
            low |= (x == 0 and b <= 16) or (y == 0 and a <= 16)
        elif step.op == LSHR:
            shift = min(lib.LLVMConstIntGetZExtValue(s.right.value) for s in group)
            high |= x == 0 and shift >= 16
        elif step.op == MUL:
            if isinstance(x, int) and isinstance(y, int) and max(a, b) <= 16:
                products[pos] = (x, y) if a >= b else (y, x)
        elif step.op == SHL:
            shift = max(lib.LLVMConstIntGetZExtValue(s.right.value) for s in group)
            if x in products:
                wide, small = products[x]
                if bits[small] + shift <= 16:
                    shifts[pos] = (wide, small)
        bits.append(significant_bits(step.op, a, b, shift))
    if low and high and products:
        return shifts, bits[rows[0].candidate]
    return None


def _build(lib, ctx, mod, fn, plan, profile):
    # A new entry block preserves the original function ABI and attributes.
    # The old, unreachable body is removed by LLVM's ordinary O2/O3 pipeline.
    entry = lib.LLVMInsertBasicBlockInContext(ctx, lib.LLVMGetFirstBasicBlock(fn), b'aid.reduce')
    builder = lib.LLVMCreateBuilderInContext(ctx)

    def array(*args):
        return (C.c_void_p * len(args))(*args)

    def combine(a, b):
        cond = lib.LLVMBuildICmp(builder, UGT if plan.maximum else ULT, a, b, b'')
        return lib.LLVMBuildSelect(builder, cond, a, b, b'')

    def deinterleave(first, ty, n):
        # Little endian. Expose both even and odd halfwords from the same
        # load, so LLVM can use packed 16-bit ops and widening multiplies.
        pair = lib.LLVMVectorType(lib.LLVMInt16TypeInContext(ctx), 2 * n)
        bits = lib.LLVMBuildBitCast(builder, first, pair, b'')

        def constants(indices):
            items = array(*(lib.LLVMConstInt(plan.word, i, 0) for i in indices))
            return lib.LLVMConstVector(items, n)

        def part(offset):
            mask = constants(range(offset, 2 * n, 2))
            words = lib.LLVMBuildShuffleVector(builder, bits, lib.LLVMGetPoison(pair), mask, b'')
            return lib.LLVMBuildZExt(builder, words, ty, b'')

        low, high = part(0), part(1)
        upper = lib.LLVMBuildBinOp(builder, SHL, high, constants([16] * n), b'')
        return lib.LLVMBuildBinOp(builder, OR, low, upper, b'')

    def packet(rows):
        n = len(rows)
        ty = lib.LLVMVectorType(plan.word, n) if n > 1 else plan.word
        ptr = lib.LLVMBuildGEP2(builder, plan.word, plan.source, array(rows[0].index), 1, b'')
        first = lib.LLVMBuildLoad2(builder, ty, ptr, b'')
        lib.LLVMSetAlignment(first, plan.width // 8)
        shifts, width = {}, plan.width
        if profile in ('neon', 'sse2') and plan.width == 32 and n >= 8:
            paired = _halfword_products(lib, rows)
            if paired is not None:
                shifts, width = paired
                first = deinterleave(first, ty, n)
        values = [first]

        def pack(args):
            if isinstance(args[0], int):
                return values[args[0]]
            return lib.LLVMConstVector(array(*(a.value for a in args)), n) if n > 1 else args[0].value

        for group in zip(*(lane.steps for lane in rows), strict=True):
            op = group[0]
            lhs = pack([step.left for step in group])
            rhs = pack([step.right for step in group])
            if len(values) in shifts:
                # (x*y)<<k == x*(y<<k) modulo 2^32. The reader proved
                # k < 32 in every lane. Do not copy any no-wrap flags.
                a, b = shifts[len(values)]
                factor = lib.LLVMBuildBinOp(builder, SHL, values[b], rhs, b'')
                values.append(lib.LLVMBuildBinOp(builder, MUL, values[a], factor, b''))
            elif op.op == ICMP:
                values.append(lib.LLVMBuildICmp(builder, op.predicate, lhs, rhs, b''))
            else:
                values.append(lib.LLVMBuildBinOp(builder, op.op, lhs, rhs, b''))
        guards = rows[0].guards
        result = values[rows[0].candidate]
        if guards:
            mask = values[guards[0]]
            for check in guards[1:]:
                mask = lib.LLVMBuildBinOp(builder, AND, mask, values[check], b'')
            identity = lib.LLVMConstNull(ty) if plan.maximum else lib.LLVMConstAllOnes(ty)
            result = lib.LLVMBuildSelect(builder, mask, result, identity, b'')
        if n == 1:
            return result
        op = 'umax' if plan.maximum else 'umin'
        # In SSE2, the signed comparison avoids repeated sign-bit flips.
        # Every candidate and the masked-out identity (zero) must be
        # nonnegative. The seed and packet joins remain unsigned.
        if profile == 'sse2' and plan.maximum and width < 32:
            op = 'smax'
        name = f'llvm.vector.reduce.{op}.v{n}i{plan.width}'.encode()
        intrinsic = lib.LLVMLookupIntrinsicID(name, len(name))
        if not intrinsic:
            raise RuntimeError(f'no LLVM intrinsic {name!r}')
        callee = lib.LLVMGetIntrinsicDeclaration(mod, intrinsic, array(ty), 1)
        return lib.LLVMBuildCall2(
            builder, lib.LLVMGlobalGetValueType(callee), callee, array(result), 1, b''
        )

    try:
        lib.LLVMPositionBuilderAtEnd(builder, entry)
        acc = plan.seed
        start = 0
        while start < len(plan.lanes):
            left = len(plan.lanes) - start
            count = min(512 // plan.width, 1 << (left.bit_length() - 1))
            acc = combine(acc, packet(plan.lanes[start : start + count]))
            start += count
        lib.LLVMBuildRet(builder, acc)
    finally:
        lib.LLVMDisposeBuilder(builder)


def vectorize(lib, ctx, mod, *, profile):
    plans = []
    attr = lib.LLVMGetEnumAttributeKindForName(b'noimplicitfloat', len('noimplicitfloat'))
    fn = lib.LLVMGetFirstFunction(mod)
    while fn:
        if (
            lib.LLVMGetFirstBasicBlock(fn)
            and lib.LLVMGetLinkage(fn) == 0
            and lib.LLVMCountParams(fn) == 1
            and not lib.LLVMGetEnumAttributeAtIndex(fn, 0xFFFFFFFF, attr)
        ):
            try:
                plans.append((fn, _Reader(lib, fn).plan()))
            except _Skip:
                pass
        fn = lib.LLVMGetNextFunction(fn)
    for fn, plan in plans:
        _build(lib, ctx, mod, fn, plan, profile)
    return len(plans)
