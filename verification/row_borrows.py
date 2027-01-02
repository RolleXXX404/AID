"""Reproduce the record projection ABI and compare checked and plain encodings."""

from pathlib import Path
import re
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import TARGETS, emit
from objectinfo import require
from verification.blocks import checked
from verification.c11 import exercise
from verification.frontend import ROOT
from verification.native import native_target


SOURCE = (ROOT / 'examples/systems/row_borrow.aid').read_text('ascii')
EXTRA = """
internal proc transfer(src: loan Entry, dst: edit Entry, delta: u32) -> u32
    uses [read(src), read(dst), write(dst.value)]
    ensures [result == src.tag, dst.value == src.value +% delta] {
    dst.value = src.value +% delta;
    return src.tag;
}

proc from_slice(items: edit buffer<Entry,80>, i: u32) -> u32 uses [read(items), write(items)]
    ensures [i < 8 => items[i+40].value == old(items[i].value) +% (i+1),
             i < 8 => result == old(items[i].tag), i >= 8 => unwritten(items)] {
    guard i < 8 else return 0;
    let tail = slice_mut(items, 32, 24);
    let block = slice_mut(tail, 8, 8);
    return transfer(&items[i], &mut block[i], i+1);
}

proc stamp(items: edit view<Entry,8>) -> u32 uses [read(items), write(items)] {
    for k in 0..8 {
        let prior = set_value(&mut items[k], k+1);
    }
    return 0;
}
"""


def main():
    # A padded layout catches confusion between record size and field count.
    text = (
        SOURCE.replace(
            'record Entry { tag: u32; value: u32; }',
            'struct Entry layout(size=16,align=4) {tag:u32 at 0, value:u32 at 8,}',
        )
        + EXTRA
    )
    plain, edits = re.subn(r'\s+ensures\s*\[.*?\](?=\s*\{)', '', text, flags=re.S)
    require(edits == 4, 'expected exactly four erased postcondition lists')
    plain = plain.replace('write(item.value)', 'write(item)').replace('write(dst.value)', 'write(dst)')
    total = 0
    for target in TARGETS:
        for mode in ('expand', 'keep', '2', 'auto'):
            module, ir, proofs = checked(text, target, mode)
            _, erased, _ = checked(plain, target, mode)
            require(ir == erased and 'alloca' not in ir, 'projection emitted extra state')
            require(sum(p.conditions for p in proofs) == 12, 'projection obligations missing')
            with TemporaryDirectory() as work:
                root = Path(work)
                (root / 'rows.h').write_text(interface(module, 'target-c'), encoding='ascii')
                obj = root / 'program.o'
                for level in range(4) if mode == 'keep' else [3]:
                    code = emit(ir, target, 'obj', level)
                    require(
                        code == emit(erased, target, 'obj', level), 'postconditions changed object code'
                    )
                    obj.write_bytes(code)
                    print(f'{target} loops={mode} O{level} {len(code)} bytes', flush=True)
                    exercise(
                        root, target, [obj], True, native_target(), driver=Path(__file__).with_suffix('.c')
                    )
                    total += 1
    print(f'PASS {total} identical object pairs and execution checks')


if __name__ == '__main__':
    main()
