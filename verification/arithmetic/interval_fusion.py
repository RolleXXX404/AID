"""Independent capacity oracle and translation validation for compact interval guards."""

from hashlib import sha256
import sys

from aidllvm import TARGETS, emit_bundle
from check import compile_source
from loopir import POLICIES
from objectinfo import require
from verification.contracts import declarations
from verification.frontend import ROOT, OUT, checked_ir
from verification.fusion import specimen, functions, membership
from verification.guards_a64 import compare, MODULES
from verification.proof import mismatch, translate_tree, z3_api
from verification.publication import instructions
from verification.rust_frontend import Corpus

sys.path.insert(0, str(ROOT / 'tests'))
from test_interval_fusion import PAIR, controls


def family(solver):
    corpus = Corpus()
    for bits in (32, 64):
        for power in range(bits):
            k = 1 << power
            original = specimen(bits, power)
            start = original.index('guard ')
            stop = original.index('guard (', start)
            spec = declarations(('entries',), bits) + (
                f'(define-fun expected () (_ BitVec {bits}) (ite {membership(bits, power)} (_ bv1 {bits}) (_ bv0 {bits})))\n'
            )
            for span in (f'1..={k}', f'1..{k + 1}'):
                src = original[:start] + f'guard entries in {span} else return 0;\n' + original[stop:]
                before = compile_source(src, fuse_guards=False).ir
                after = corpus.record(src).ir
                require(
                    before.count('br i1') == 2 and after.count('br i1') == 1, 'wrong number of branches'
                )
                for text in (before, after):
                    term = translate_tree(text, 'fits', ('entries',), bits)
                    require(
                        mismatch(solver, term, spec=spec, inputs=('entries',), bits=bits) is None,
                        f'wrong result for u{bits} {span}',
                    )
        print(
            'PASS u' + str(bits),
            2 * bits,
            'interval forms',
            4 * bits,
            'UNSAT against explicit powers of two',
            flush=True,
        )
    for src in controls():
        require(
            corpus.record(src).ir == compile_source(src, fuse_guards=False).ir, 'rewrote an unmatched guard'
        )
    for profile in ('debug', 'release'):
        corpus.compare(OUT / profile / 'examples/check_corpus')
    print('PASS', len(controls()), 'fallbacks keep the full checked input', flush=True)


def target_code(solver):
    for stem, n in [('ring', 1), ('queue', 4)]:
        src = (ROOT / f'examples/{stem}.aid').read_text(encoding='ascii')
        interval = src.replace('guard n >= 1 else { return 0; }\n    guard n <= 256', 'guard n in 1..=256')
        require(interval.count('guard n in') == n, 'changed fixture')
        for target in ('aarch64', 'riscv64', 'x86_64'):
            old = checked_ir(src, compile_source(src, target), True)
            new = checked_ir(interval, compile_source(interval, target), True)
            direct = checked_ir(
                interval, compile_source(interval, target, fuse_guards=False), True, fuse_guards=False
            )
            require(direct.count('br i1') - new.count('br i1') == n, 'missing contraction')
            reference = functions(direct)
            for level in range(4):
                first = emit_bundle(old, target, level, no_builtins=True)['obj']
                second = emit_bundle(new, target, level, no_builtins=True)['obj']
                baseline = emit_bundle(direct, target, level, no_builtins=True)['obj']
                require(first == second, 'different machine code for the two optimized spellings')
                print(
                    'PASS',
                    target,
                    stem,
                    level,
                    'bytes direct',
                    len(baseline),
                    'fused',
                    len(second),
                    'identical to three guards',
                    sha256(second).hexdigest(),
                    flush=True,
                )
                if target != 'aarch64' or level == 0:
                    continue
                for name in MODULES[stem]:
                    if name == 'need_wakeup':
                        continue
                    code = instructions(second, name)
                    results = compare(solver, name, reference[name], code)
                    require(all(w is None for w in results), f'different {name} result or acquire')
                    print(
                        'PASS A64',
                        name,
                        level,
                        len(code),
                        'instructions',
                        len(results),
                        'UNSAT',
                        flush=True,
                    )
                    if name == 'sq_space' and level == 2:
                        bad = [line.replace('#0xffffff00', '#0xfffffe00') for line in code]
                        witnesses = compare(solver, name, reference[name], bad)
                        require(all(w is not None for w in witnesses), 'changed upper mask undetected')
                        print('PASS result and acquire negative controls SAT', witnesses, flush=True)


def loop_placements():
    src = PAIR.replace('256', '16').replace(
        'return n - 1;', 'let mut k:u32=0; for i in 0..n limit 16 {k+%=i;}return k;'
    )
    for target in TARGETS:
        for mode in POLICIES:
            for enabled in (False, True):
                m = compile_source(src, target, fuse_guards=enabled, loops=mode)
                ir = checked_ir(src, m, True, fuse_guards=enabled)
                emit_bundle(ir, target, 2, no_builtins=True)
        print(
            'PASS dynamic loop',
            target,
            'both guard settings',
            len(POLICIES),
            'policies, LLVM O2',
            flush=True,
        )


if __name__ == '__main__':
    solver = z3_api()
    family(solver)
    target_code(solver)
    loop_placements()
