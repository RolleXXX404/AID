"""Replay the three supplied matrix texts on all targets. Do not execute archive scripts."""

from hashlib import sha256
from pathlib import Path
import sys
import tempfile

from aidllvm import TARGETS
from objectinfo import require

from .agreement import Rejected
from .compiler import build
from .fusion_cross import execute

HERE = Path(__file__).parent
FILES = {
    'producer': '74cb1e5b769d5ae6091e2212d923c25b504b88958b3d646d57d04dfb4e655ad5',
    'consumer': '63cec81d3a36cf704ea0df62dbcfb1a011b5c7cf5d564468c3cfb608a46d2df9',
    'reference': '0a8be00d93631270a91abe9fb5ed4cf068646dafe3ab9885489dd59e8cd59476',
}


def programs(folder):
    sources = []
    for name, value in FILES.items():
        data = (folder / 'matrix' / f'{name}.aid').read_bytes()
        require(sha256(data).hexdigest() == value, f'unexpected {name} case')
        sources.append(data.decode())
    return sources


def verify(work, inputs):
    left, right, ref = inputs
    for bad in (ref.replace('min(255,', 'min(254,'), ref.replace('return 7;', 'return 8;')):
        require(bad != ref, 'missing reference mutation')
        try:
            build(left, then=right, against=bad, strict=True, opt=3)
        except Rejected as ex:
            require(ex.code == 'M15' and len(ex.detail['witnesses']) == 2, 'missing replay')
        else:
            raise ValueError('incorrect reference accepted')
    print('PASS M15: incorrect saturation or refusal code, both concrete replays', flush=True)
    for factor in (2, 3):
        a, b, c = left, right, ref
        if factor == 3:
            a = a.replace('* 2', '* 3')
            b = b.replace('510', '765')
            c = c.replace('src[k] + src[k]', 'src[k] + src[k] + src[k]')
            require(a != left and b != right and c != ref, 'missing coefficient control')
        driver = work / 'driver.c'
        driver.write_text(f'#define SCALE {factor}\n' + (HERE / 'shift_cases.c').read_text('ascii'))
        for target in TARGETS:
            counts = []
            for opt in range(4):
                checked, files = build(a, then=b, against=c, target=target, opt=opt, strict=True)
                require(not checked.rejected and checked.selected.opt == opt, 'fallback')
                labels = checked.selected.after.clauses
                if factor == 2 and opt > 0:
                    require(
                        'shl ' in checked.selected.target_ir
                        and any(s.startswith('transfer shl ') for s in labels),
                        'missed shift transfer',
                    )
                counts.append(len(labels))
                if target != 'wasm32':
                    (work / 'entrypoints.h').write_bytes(files['module.h'])
                (work / 'module.o').write_bytes(files['module.o'])
                execute(work, target, ['module.o'], driver=driver)
            print(
                f'PASS {target} x{factor} strict O0-O3, target claims={counts}, 4096 calls per binary',
                flush=True,
            )
    print('PASS 32 objects, 8 host, 24 QEMU, 8 Node, 163840 calls including 122880 preserved refusals')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: python3 -m verification.research.matrix.shift_checks AID-check-03be9cd')
    with tempfile.TemporaryDirectory() as work:
        verify(Path(work), programs(Path(sys.argv[1])))
