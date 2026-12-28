"""ELF undefined-symbol checks and a controlled LLVM helper experiment."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import compile_source
from aidllvm import emit
from audit import closed, imports

ROOT = Path(__file__).resolve().parents[1]
src = ('proc clear_row(q: slot<u64,16>) -> u32 uses [publish(q) on 0] {'
       + ''.join('stage q[%d] = 0;' % i for i in range(16)) + 'publish q -> 0; }')


def main():
    for target in ['aarch64', 'riscv64', 'x86_64']:
        count = 0
        for path in sorted((ROOT / 'examples').glob('*.aid')):
            ir = compile_source(path.read_text(encoding="utf-8"), target).ir
            for opt in (0, 2):
                closed(emit(ir, target, 'obj', opt))
                count += 1
        raw = compile_source(src, target).ir
        if ' "no-builtins"' not in raw:
            raise RuntimeError('missing protection on slot function')
        without = raw.replace(' "no-builtins"', '')
        control = emit(without, target, 'obj', 2)
        original = imports(control)
        if original:
            try:
                closed(control)
            except ValueError:
                pass
            else:
                raise RuntimeError('unresolved control passed the strict check')
        closed(emit(raw, target, 'obj', 2))
        print(f'PASS {target}: {count} example objects, no undefined symbols; '
              f'16-zero control O2 without attribute: {original or "none"}; with: none')


if __name__ == '__main__':
    main()
