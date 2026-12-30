"""Replay typed record blocks, fixed layouts and the partial Front integration."""

import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from abi import describe, interface
from abi_peer import compare
from aidllvm import TARGETS, emit
from bundle import generate
from check import compile_with_proofs
from model import run
from objectinfo import require
from postcheck import group_claims
from syntax import lex
from verification.arithmetic.front import read
from verification.arithmetic.precision import SELECTORS
from verification.c11 import exercise
from verification.frontend import ROOT, RUST
from verification.native import native_target

EXAMPLE = ROOT / 'examples/systems/blocks.aid'
DRIVER = Path(__file__).with_suffix('.c')


def checked(text, target, mode):
    with group_claims(8):
        m, proofs = compile_with_proofs(text, target, loops=mode)
        ir = m.llvm_ir(loops=mode)
    other = subprocess.check_output(
        [RUST, 'raw', '-', '--target', target, '--loops', mode, '--group-claims', '8'],
        input=text.encode(),
        timeout=90,
    )
    require(other == ir.encode(), 'record block IR differs between the front ends')
    return m, ir, proofs


def templates(front):
    # Migrate this pinned fixture once. Preserve all non-type tokens.
    src = read(front, 'src/gas.aid')
    tokens = list(lex(src))
    lines = src.splitlines(keepends=True)
    count = 0
    for i in reversed(range(len(tokens))):
        token = tokens[i]
        if token.s != 'double':
            continue
        require(tokens[i - 1].s in (':', '->', '<') or tokens[i + 1].s == '(', 'unexpected precision site')
        line, start = token.line - 1, token.col - 1
        lines[line] = lines[line][:start] + 'Real' + lines[line][start + 6 :]
        count += 1
    require(count == 93, 'different Front type sites')
    plain = ''.join(lines)
    typed = plain.replace('row:loan view<Real,54>', 'row:loan view<Cell,6>').replace(
        '        let j = i*9;\n', ''
    )
    for offset, field in ((0, 'rho'), (5, 'mx'), (6, 'my'), (7, 'energy'), (8, 'dye')):
        slot = 'row[j' + (f'+{offset}' if offset else '') + ']'
        require(typed.count(slot) == 1, 'ambiguous input channel')
        typed = typed.replace(slot, f'row[i].{field}')
    partial = typed.replace(
        'row:loan view<Cell,6>,t:edit Totals', 'row:loan view<Cell,6>,active:u32,t:edit Totals'
    )
    partial = partial.replace(
        'read(t),write(t)] {\n    scan: for i in 0..6 {',
        'read(t),write(t)] ensures[active>6 => result==1 && unwritten(t),'
        'active<=6 => result==0,active==0 => unwritten(t)] {\n'
        '    guard active<=6 else return 1;\n    scan: for i in 0..active limit 6 {',
    )
    require('active limit 6' in partial and 'row[j' not in typed, 'missing Front transformation')
    return plain, typed, partial


def front_model(module):
    p = module.procs['integrate']
    require(p.params[0][1].block, 'missing typed block')
    fields = p.params[0][1].record.fields
    totals = p.params[-1][1].record.fields
    rows = [{f.name.s: float(20 * i + j) for j, f in enumerate(fields)} for i in range(6)]
    for n in [*range(8), 2**32 - 1]:
        out = {f.name.s: -0.0 for f in totals}
        response = run(module, 'integrate', [rows, n, out])
        used = n if n <= 6 else 0
        reads = [item[2:] for item in response['events'] if item[:2] == ['read', 'row']]
        expected = [[i, field] for i in range(used) for field in ('rho', 'mx', 'my', 'energy', 'dye')]
        require(reads == expected and response['result'] == int(n > 6), 'read outside the active prefix')
        if not used:
            require(not response['events'], 'inactive row triggered a memory operation')


def test_driver(folder, module, ir, extra, levels):
    header = extra + interface(module, 'target-c')
    (folder / 'numbers.h').write_text(header, encoding='ascii')
    binary = folder / 'checked.o'
    for level in levels:
        obj = emit(ir, module.target, 'obj', level)
        binary.write_bytes(obj)
        exercise(folder, module.target, [binary], True, native_target(), driver=DRIVER, fp=bool(extra))
        print(f'PASS block {module.target} O{level} {len(obj)} bytes {sha256(obj).hexdigest()}', flush=True)


def plain_case(folder, target, source):
    for mode in ('keep', 'expand', 'auto', '2', '4'):
        m, ir, proofs = checked(source, target, mode)
        require(m.procs['pick'].params[0][1].cells == 12, 'invalid field count')
        require(m.procs['pick'].params[0][1].size == 6, 'invalid record count')
        require(
            all(p['arguments'][0]['bytes'] == 192 for p in describe(m)['procedures']), 'invalid ABI extent'
        )
        print(
            f'PASS {target} loops={mode} {sum(p.conditions for p in proofs)} claims '
            f'{sum(len(p.query) for p in proofs)} bytes',
            flush=True,
        )
        test_driver(folder, m, ir, '', range(4) if mode == 'keep' else [3])
    return m


def gas_case(folder, target, width, variants):
    selector = (SELECTORS / f'f{width}.aid').read_text('ascii') + '\n'
    baseline, typed, partial = [selector + body for body in variants]
    original, first, _ = checked(baseline, target, 'keep')
    m, second, _ = checked(typed, target, 'keep')
    plain_obj = emit(first, target, 'obj', 3)
    typed_obj = emit(second, target, 'obj', 3)
    require(typed_obj == plain_obj, 'fixed integration changed machine code')
    print(
        f'PASS f{width} {target} fixed sizes {len(plain_obj)} {len(typed_obj)} byte_equal={plain_obj == typed_obj}',
        flush=True,
    )
    arg = next(p for p in describe(m)['procedures'] if p['symbol'] == 'integrate')['arguments'][0]
    require(
        (arg['element'], arg['count'], arg['bytes']) == ('Cell', 6, 54 * width // 8), 'wrong Cell layout'
    )
    if target == 'wasm32':
        for text, checked_module in [(baseline, original), (typed, m)]:
            with group_claims(8):
                files, _ = generate(
                    checked_module, text.encode(), 3, False, wasm_export=tuple(checked_module.exports)
                )
            if text == baseline:
                reference = files['module.wasm']
            else:
                require(files['module.wasm'] == reference, 'Wasm changed with named fields')
                for artifact in ('module.wasm', 'module.mjs'):
                    (folder / artifact).write_bytes(files[artifact])
                subprocess.run(['node', DRIVER.with_suffix('.mjs'), folder], check=True, timeout=30)
    p, third, proofs = checked(partial, target, 'keep')
    integration = next(x for x in proofs if x.procedure == 'integrate')
    require(integration.conditions == 3, 'missing prefix proof')
    front_model(p)
    print(
        f'PASS f{width} {target} prefix counts 0..6, 7 and UINT32_MAX, '
        f'{len(integration.query)} bytes, {integration.query.count("(check-sat")} queries',
        flush=True,
    )
    extra = '#define FRONT\n' + 'typedef ' + ('double' if width == 64 else 'float') + ' Real;\n'
    test_driver(folder, p, third, extra, range(4))
    return p


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('front', nargs='?', type=Path)
    parser.add_argument('--target', choices=TARGETS)
    args = parser.parse_args()
    variants = templates(args.front) if args.front else None
    references = {}
    for target in [args.target] if args.target else TARGETS:
        with TemporaryDirectory() as work:
            folder = Path(work)
            module = plain_case(folder, target, EXAMPLE.read_text('ascii'))
            if 'base' in references:
                compare(module, references['base'])
            else:
                references['base'] = interface(module)
            if variants:
                for w in (32, 64):
                    p = gas_case(folder, target, w, variants)
                    if w in references:
                        compare(p, references[w])
                    else:
                        references[w] = interface(p)


if __name__ == '__main__':
    main()
