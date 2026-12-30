"""Build the standalone Echo lab with the AID compiler from this checkout."""
import argparse
import base64
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))

from aidllvm import emit
from check import compile_source
from objectinfo import inspect_wasm
from postcheck import group_claims
from verification.frontend import checked_ir


def compile_wave(rust):
    source = (HERE / 'wave.aid').read_text(encoding='utf-8')
    with group_claims(8):
        module = compile_source(source, 'wasm32', loops='auto')
    ir = checked_ir(source, module, rust, simd='simd128')
    # As in verification/wasm.py, export the entry points before LLVM emits
    # a relocatable object. Only a self-contained module can skip the linker.
    for name in module.exports:
        pattern = rf'(?m)^(define i32 @{name}\([^)]*\)) \{{'
        ir, count = re.subn(pattern, rf'\1 "wasm-export-name"="{name}" {{', ir)
        if count != 1:
            raise ValueError(f'Cannot export {name}')
    wasm = emit(ir, 'wasm32', 'obj', 3, simd='simd128')
    info = inspect_wasm(wasm)
    if any(s['id'] in (11, 12) or s.get('name', '').startswith('reloc.') for s in info['sections']):
        raise ValueError('Data or relocations need a linker and memory layout review')
    if [(i['module'], i['name'], i['kind']) for i in info['imports']] != [('env', '__linear_memory', 'memory')]:
        raise ValueError(f"Unexpected imports: {info['imports']}")
    return wasm


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true', help='also compare AID front ends')
    parser.add_argument('-o', type=Path, default=ROOT / 'build/echo.html')
    args = parser.parse_args()
    wasm = compile_wave(args.rust)
    html = (HERE / 'panel.html').read_text(encoding='utf-8')
    if html.count('/* ENGINE */') != 1 or html.count('WASM_BASE64') != 1:
        raise ValueError('Missing or duplicated template slot')
    html = html.replace('/* ENGINE */', (HERE / 'engine.js').read_text(encoding='utf-8'))
    html = html.replace('WASM_BASE64', base64.b64encode(wasm).decode('ascii'))
    args.o.parent.mkdir(parents=True, exist_ok=True)
    args.o.write_text(html, encoding='utf-8')
    print(f'{args.o} ({len(wasm)} bytes of Wasm)')


if __name__ == '__main__':
    main()
