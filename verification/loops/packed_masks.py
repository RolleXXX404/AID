"""Independent, narrow interpreter for the linked straight-line Wasm mask fixtures.

Accept only the expected two-i32 interface, one memory and the opcodes below.
Pointers identify valid 16-word rows. A pointer and a scalar never interchange.
"""

from dataclasses import dataclass
from hashlib import sha256

from objectinfo import _WasmReader, require
from verification.proof import z3_api
from verification.vector.equivalence import Query, run


@dataclass(frozen=True)
class Address:
    row: int
    offset: int = 0


def body(binary, symbol):
    require(binary[:8] == b'\0asm\1\0\0\0', 'invalid Wasm')
    parts = list(_WasmReader(binary[8:]).sections())
    require([tag for tag, _ in parts] == [1, 2, 3, 7, 10], 'unexpected linked sections')
    sections = dict(parts)
    require(sections[1] == bytes.fromhex('0160027f7f017f') and sections[3] == b'\1\0', 'not (i32,i32)->i32')
    require(sections[2] == b'\1\3env\x0f__linear_memory\2\0\0', 'unexpected imports')
    require(sections[7] == b'\1\6' + symbol.encode('ascii') + b'\0\0', 'unexpected export')
    section = _WasmReader(sections[10])
    require(section.uint() == 1, 'one function required')
    source = _WasmReader(section.field())
    section.finish()
    require(source.uint() == 1, 'one group of vector locals required')
    count = source.uint()
    require(0 < count <= 16 and source.byte() == 0x7B, 'invalid vector locals')
    return count, source.data[source.pos :]


def query(code, count, pair):
    stream = _WasmReader(code)
    q = Query()
    rows = [[q.input(f'w{k}_{i}', 32) for i in range(16)] for k in range(2 if pair else 1)]
    other = Address(1) if pair else q.input('color', 32)
    slots = [Address(0), other] + [('#x00000000',) * 4] * count
    stack = []

    def pop(ty):
        require(stack and type(stack[-1]) is ty, 'unexpected stack operand')
        return stack.pop()

    def op(name, a, b):
        return q.term(f'(bv{name} {a} {b})', 32)

    while True:
        tag = stream.byte()
        if tag == 0x0B:
            stream.finish()
            break
        if tag in (0x20, 0x22):  # local.get, local.tee
            index = stream.uint()
            require(index < len(slots), 'unknown local')
            if tag == 0x22:
                require(index >= 2, 'cannot replace an input')
                slots[index] = pop(tuple)
            stack.append(slots[index])
        elif tag == 0x41:
            # Positive one-byte signed LEB128 displacement only.
            displacement = stream.byte()
            require(displacement < 64, 'invalid displacement')
            stack.append(displacement)
        elif tag == 0x6A:
            delta = pop(int)
            addr = pop(Address)
            require(addr.offset + delta <= 48, 'pointer outside view')
            stack.append(Address(addr.row, addr.offset + delta))
        elif tag in (0x72, 0x73):
            stack.append(op('or' if tag == 0x72 else 'xor', pop(str), pop(str)))
        elif tag == 0xFD:
            sub = stream.uint()
            if sub == 0:  # v128.load
                addr = pop(Address)
                require(stream.uint() == 2, 'expected four-byte alignment')
                offset = addr.offset + stream.uint()
                require(offset % 4 == 0 and offset <= 48, 'load outside view')
                stack.append(tuple(rows[addr.row][offset // 4 : offset // 4 + 4]))
            elif sub == 17:
                stack.append((pop(str),) * 4)
            elif sub in (78, 80, 81):
                name = {78: 'and', 80: 'or', 81: 'xor'}[sub]
                stack.append(tuple(op(name, x, y) for x, y in zip(pop(tuple), pop(tuple), strict=True)))
            elif sub == 13:  # Require each shuffle group to move an intact little-endian word.
                b, a = pop(tuple), pop(tuple)
                lanes = []
                for _ in range(4):
                    indices = [stream.byte() for _ in range(4)]
                    base = indices[0]
                    require(
                        base < 32 and base % 4 == 0 and indices == list(range(base, base + 4)),
                        'non-word shuffle',
                    )
                    lanes.append((a + b)[base // 4])
                stack.append(tuple(lanes))
            elif sub == 27:
                lane = stream.byte()
                require(lane < 4, 'bad i32 lane')
                stack.append(pop(tuple)[lane])
            else:
                raise ValueError(f'unsupported SIMD subopcode {sub}')
        else:
            raise ValueError(f'unsupported opcode {tag}')
    actual = pop(str)
    require(not stack, 'unexpected final stack')
    expect = '#x00000000'
    for i, word in enumerate(rows[0]):
        rhs = rows[1][i] if pair else other
        expect = op('or', expect, op('xor', word, rhs))
    q.equal(actual, expect)
    return q.query()


def verify(binary, pair):
    count, code = body(binary, 'diff16' if pair else 'flat16')
    lib = z3_api()
    proof = query(code, count, pair)
    ns = run(lib, proof)
    # Replace the first OR in the reduction by XOR. No source-level information
    # or hints from the matcher enter the independent mismatch query.
    require(b'\xfd\x50' in code, 'missing control site')
    edited = code.replace(b'\xfd\x50', b'\xfd\x51', 1)
    control = query(edited, count, pair)
    negative_ns = run(lib, control, 'sat')
    return dict(
        status='unsat',
        ns=ns,
        sha256=sha256(proof.encode()).hexdigest(),
        bytes=len(proof),
        control='sat',
        control_ns=negative_ns,
        control_bytes=len(control),
    )
