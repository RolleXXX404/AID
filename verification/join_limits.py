#!/usr/bin/env python3
"""Exercise all 64 bits of a linear resource mask across 64 successive joins."""
import argparse
import ctypes as C
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from aidllvm import emit
from audit import closed
from check import compile_source
from model import run
from syntax import AidError
from verification.native import native_target

SIZE = 64
MAX = (1 << SIZE) - 1
VECTORS = [0, MAX, MAX // 3, 2 * (MAX // 3)]
VECTORS += [1 << i for i in range(SIZE)] + [MAX ^ (1 << i) for i in range(SIZE)]
ROW = [0x1000 + i for i in range(SIZE)]
BEFORE = (1 << 32) - 1


def require(ok, message):
    if not ok:
        raise ValueError(message)


def source(writer, omit=None):
    if writer:
        name, ty, effects = 'fill', 'slot', 'publish(q) on 0'
        abort, commit = 'cancel', 'publish'
    else:
        name, ty, effects = 'take', 'receipt', 'read(q), consume(q) on 0'
        abort, commit = 'retain', 'consume'
    lines = [f'proc {name}(q:{ty}<u64,64>, bits_in:u64, reject:u32)->u32 uses[{effects}]{{']
    for i in range(SIZE):
        arms = []
        for bit in (1, 0):
            if writer:
                op = f'stage q[{i}]={2*i + bit};'
                extra = ''
            else:
                op = f'let value=q[{i}];'
                # An optional read on a different edge must not fill a hole.
                extra = '' if bit else f'let other=q[{(i+1) % SIZE}];'
            arms.append(extra + ('' if (i, bit) == omit else op))
        lines.append(f'if bits(bits_in,{i},1)==1 {{{arms[0]}}} else {{{arms[1]}}}')
    lines.append(f'guard reject==0 else {{{abort} q->1;}} {commit} q->0;}}')
    return '\n'.join(lines)


def programs(target, rust):
    if rust:
        from verification.rust_frontend import Corpus, OUT
        corpus = Corpus()
        compile_case = corpus.record
    else:
        compile_case = compile_source
    modules = []
    for writer, code in ((True, 'E37'), (False, 'E38')):
        module = compile_case(source(writer), target)
        modules.append(module)
        graph, = module.graphs.values()
        ir = module.ir
        require(len(graph.blocks) == 3 * SIZE + 3, 'a continuation was duplicated')
        require(ir.count('phi i64') == (SIZE if writer else 0), 'wrong phi count')
        require(ir.count('load volatile i64') == (0 if writer else 3 * SIZE), 'wrong load count')
        require(ir.count('store atomic i32') == 1, 'expected one shared release')
        for index in range(SIZE):
            for bit in (0, 1):
                try:
                    compile_case(source(writer, (index, bit)), target)
                except AidError as exc:
                    require(exc.code == code, f'field {index}, bit {bit}: {exc.code} instead of {code}')
                else:
                    raise ValueError(f'missing {code} at field {index}, bit {bit}')
        print(f'PASS {next(iter(module.procs))}: {len(graph.blocks)} blocks, '
              f'{SIZE} joins, one release, {2*SIZE} expected {code} refusals', flush=True)
    if rust:
        for mode in ('debug', 'release'):
            units = corpus.compare(OUT / mode / 'examples/check_corpus', keep_ir=True)
    else:
        units = [m.ir for m in modules]
    return modules, '\n'.join(units)


def cases(modules):
    for module, name, cursor in zip(modules, ('fill', 'take'), ('tail', 'head'), strict=True):
        writer = name == 'fill'
        for flags in VECTORS:
            bits = [(flags >> i) & 1 for i in range(SIZE)]
            proposal = [2*i + bit for i, bit in enumerate(bits)]
            reads = []
            for i, bit in enumerate(bits):
                if not bit:
                    reads.append(['read', 'q', (i+1) % SIZE])
                reads.append(['read', 'q', i])
            for reject in (0, 1):
                snapshot = {'row': ROW, cursor: BEFORE, 'next': 0}
                out = run(module, name, [snapshot, flags, reject])
                words = proposal if writer and not reject else ROW
                after = BEFORE if reject else 0
                events = [] if writer else reads.copy()
                if reject:
                    events.append(['cancel' if writer else 'retain', 'q'])
                else:
                    if writer:
                        events += [['write', 'q', i] for i in range(SIZE)]
                    events.append(['release', 'q', 0])
                endpoint = out['slots' if writer else 'receipts']['q']
                require(out['result'] == reject and out['events'] == events and
                        endpoint == {'row': words, cursor: after, 'next': 0},
                        f'interpreter {name} flags={flags:#x} reject={reject}')
                yield name, flags, reject, after, [MAX, *words, MAX-1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true', help='also use debug and release check_corpus')
    args = parser.parse_args()
    target = native_target()
    modules, ir = programs(target, args.rust)
    vectors = list(cases(modules))
    print(f'PASS interpreter: {len(vectors)} paths including event order', flush=True)
    u32, u64 = C.c_uint32, C.c_uint64
    with tempfile.TemporaryDirectory(prefix='aid-wide-') as tmp:
        for opt in (0, 2):
            data = emit(ir, target, 'obj', opt, pic=True)
            closed(data)
            (Path(tmp) / 'wide.o').write_bytes(data)
            path = Path(tmp) / f'wide{opt}.so'
            subprocess.run(['cc', '-shared', 'wide.o', '-o', path], cwd=tmp, check=True, timeout=30)
            lib = C.CDLL(str(path))
            for fn in (lib.fill, lib.take):
                fn.argtypes = [C.POINTER(u64), C.POINTER(u32), u32, u64, u32]
                fn.restype = u32
            for name, flags, reject, after, words in vectors:
                row = (u64 * (SIZE+2))(MAX, *ROW, MAX-1)
                start = C.cast(C.byref(row, C.sizeof(u64)), C.POINTER(u64))
                index = u32(BEFORE)
                result = getattr(lib, name)(start, C.byref(index), 0, flags, reject)
                require((result, index.value, list(row)) == (reject, after, words),
                        f'O{opt} {name} flags={flags:#x} reject={reject}')
            print(f'PASS {target} O{opt}: {len(vectors)} native paths, cursor and guard words checked')


if __name__ == '__main__':
    main()
