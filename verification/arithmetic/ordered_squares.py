"""Independent frontends, order-sensitive witnesses and proof erasure for --require-sumsq."""

import argparse
import ctypes
from hashlib import sha256
import json
from math import ceil
from pathlib import Path
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from abi import interface
from aidllvm import TARGETS, SIMD_FEATURES
from bundle import generate
from check import compile_source, compile_with_proofs
from objectinfo import require
from proof_profile import Session
from sumsq import require_sumsq
from syntax import AidError
from verification.arithmetic.packed import FAST, FUSED
from verification.c11 import exercise
from verification.frontend import ROOT, OUT, RUST
from verification.native import native_target

sys.path.insert(0, str(ROOT / 'tests'))
from test_sumsq import EXAMPLE, cases

NAMES = ('power', 'norm32', 'norm64')
ARGS = ['--require-sumsq=' + name for name in NAMES]
SOURCE = EXAMPLE + ''.join(
    f"""
proc norm{w}(xs:loan buffer<f{w},16384>)->f{w} uses[fp, read(xs)] {{
    let mut s:f{w}=0.0;
    for k in 0..16384 invariant [k<=16384] {{
        s += xs[k]*xs[k];
    }}
    return s;
}}
"""
    for w in (32, 64)
)


def parity():
    for profile in ('debug', 'release'):
        tool = OUT / profile / 'aidc-rs'
        decisions = {}
        for i, (text, name, want) in enumerate(cases()):
            try:
                module, proofs = compile_with_proofs(text)
                law = require_sumsq(module, [name])[name]
            except AidError as ex:
                require(ex.code == want, f'Python {i}: expected {want}, got {ex}')
                pos = (ex.token.line, ex.token.col)
            else:
                require(want == 'OK', f'Python accepted {i}')
            child = subprocess.run(
                [tool, 'prove', '-', '--diagnostic-format=json', '--require-sumsq', name],
                capture_output=True,
                input=text.encode(),
                timeout=60,
            )
            if want == 'OK':
                require(child.returncode == 0 and not child.stderr, f'{i} rejected {child.stderr[:160]!r}')
                (row,) = json.loads(child.stdout)
                require(
                    row['procedure'] == name
                    and row['sumsq'] == law
                    and row['conditions'] == proofs[0].conditions,
                    f'{i} inconsistent law',
                )
            else:
                require(child.returncode == 1 and not child.stdout, f'Rust accepted {i}')
                issue = json.loads(child.stderr)
                require((issue['code'], issue['line'], issue['column']) == (want, *pos), f'{i} {issue}')
            decisions[want] = decisions.get(want, 0) + 1
        print('PASS', profile, sum(decisions.values()), decisions, flush=True)
    for binary in ([sys.executable, '-B', ROOT / 'aidc.py'], [RUST]):
        with TemporaryDirectory() as work:
            path = Path(work) / 'weights.aid'
            dst = Path(work) / 'result.ll'
            path.write_text(SOURCE.replace('xs[k]*xs[k]', 'xs[0]*xs[0]', 1))
            p = subprocess.run(
                [*binary, 'raw', path, *ARGS, '--diagnostic-format=json', '-o', dst],
                capture_output=True,
                timeout=60,
            )
            require(
                p.returncode == 1
                and not dst.exists()
                and not p.stdout
                and json.loads(p.stderr)['code'] == 'E73',
                'emitted an uncertified procedure',
            )
            print('PASS', Path(binary[0]).name, 'E73, no output', flush=True)


def fused():
    # The C expectations below come from two separate operations. Verify
    # independently that neither fused multiply-add can pass the same test.
    lib = ctypes.CDLL('libm.so.6')
    for w, t, name, operand, expected, other in (
        (32, ctypes.c_float, 'fmaf', '0x1.0016a8p0', '0x1.0016a8p1', '0x1.0016aap1'),
        (64, ctypes.c_double, 'fma', '0x1.000000402p0', '0x1.000000402p1', '0x1.0000004020001p1'),
    ):
        f = getattr(lib, name)
        f.argtypes = (t, t, t)
        f.restype = t
        x = float.fromhex(operand)
        once = f(x, x, 1.0)
        twice = t(t(x * x).value + 1.0).value
        require(
            once == float.fromhex(other) and twice == float.fromhex(expected) and once != twice,
            'not a witness',
        )
        print('PASS', w, 'separate', twice.hex(), 'fused', once.hex(), flush=True)


def machine(folder):
    for target in TARGETS:
        module = compile_source(SOURCE, target, loops='keep')
        laws = require_sumsq(module, NAMES)
        (folder / 'numbers.h').write_text(interface(module, 'target-c'), encoding='ascii')
        for profile in [None, *(p for p, (arch, _) in SIMD_FEATURES.items() if arch == target)]:
            flags = ['--simd=' + profile] if profile else []
            command = [RUST, 'raw', '-', '--target', target, '--loops=keep', *flags]
            raw = module.llvm_ir(simd=bool(profile), loops='keep').encode()
            for extra in ([], ARGS):
                other = subprocess.check_output([*command, *extra], input=SOURCE.encode(), timeout=80)
                require(raw == other, 'different unchecked or checked raw IR')
            for level in (2, 3) if profile else range(4):

                def build(names):
                    return generate(
                        module,
                        SOURCE.encode(),
                        level,
                        target != 'wasm32',
                        simd=profile,
                        no_builtins=True,
                        require_sumsq=names,
                    )

                ref, old = build(())
                files, report = build(NAMES)
                require('sumsq' not in old and report['sumsq'] == laws, 'missing build binding')
                require('sumsq.py' in report['compiler_sha256'], 'missing verifier digest')
                require(
                    ref.keys() == files.keys()
                    and all(ref[k] == files[k] for k in files if k not in ('report.json', 'SHA256SUMS')),
                    'changed artifact',
                )
                require(files['raw.ll'] == raw and not report['undefined_symbols'], 'unexpected external')
                require(
                    not FAST.search(files['target.ll']) and not FUSED.search(files['module.s']),
                    'reassociated or fused arithmetic',
                )
                obj = folder / 'checked.o'
                obj.write_bytes(files['module.o'])
                exercise(
                    folder,
                    target,
                    [obj],
                    True,
                    native_target(),
                    driver=Path(__file__).with_suffix('.c'),
                    fp=True,
                    simd=profile,
                )
                print(
                    'PASS pair',
                    target,
                    profile,
                    level,
                    len(files['module.o']),
                    sha256(files['module.o']).hexdigest(),
                    flush=True,
                )


def sizes(samples):
    """Keep process time for ordinary SMT apart from Python certificate time."""
    for count in (1, 8, 256, 16384, 65536):
        source = EXAMPLE.replace('16384', str(count))
        module, (proof,) = compile_with_proofs(source)
        python = proof.query.encode()
        command = [RUST, 'prove', '-', '--format=smt2', '--proc', 'power']
        rust = subprocess.check_output(command, input=source.encode(), timeout=60)
        require(
            rust
            == subprocess.check_output(
                [*command, '--require-sumsq=power'], input=source.encode(), timeout=60
            ),
            'SMT changed',
        )
        cert = require_sumsq(module, ['power'])
        require(cert['power']['elements'] == count and python == proof.query.encode(), 'wrong size')
        for label, script in [('Python', python), ('Rust', rust)]:
            require(script.count(b'(check-sat') == 2, 'unexpected invariant schedule')
            times = []
            for _ in range(samples):
                start = perf_counter_ns()
                replies = subprocess.check_output(['z3', '-smt2', '-in'], input=script, timeout=30)
                times.append((perf_counter_ns() - start) / 1e6)
                require(replies.split() == [b'unsat', b'unsat'], 'inconclusive invariant')
            print(
                'PASS ordinary',
                count,
                label,
                len(script),
                'bytes',
                sha256(script).hexdigest(),
                '2 queries',
                samples,
                'runs',
                f'median {median(times):.3f} ms',
                f'p95 {sorted(times)[ceil(0.95 * samples) - 1]:.3f} ms',
                flush=True,
            )
        extra = []
        for _ in range(samples):
            start = perf_counter_ns()
            for _ in range(1000):
                require_sumsq(module, ['power'])
            extra.append((perf_counter_ns() - start) / 1e6)
        print(
            'PASS structural',
            count,
            'Python',
            samples,
            'batches of 1000',
            f'median {median(extra):.3f} us p95 {sorted(extra)[ceil(0.95 * samples) - 1]:.3f} us per check',
            flush=True,
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--parity', action='store_true', help='only compare compiler decisions')
    modes.add_argument('--samples', type=int, help='measure size scaling separately')
    args = parser.parse_args()
    if args.samples is not None:
        require(args.samples > 0, 'expected a positive sample count')
        sizes(args.samples)
        return
    with Session(), TemporaryDirectory() as temp:
        parity()
        if not args.parity:
            fused()
            machine(Path(temp))


if __name__ == '__main__':
    main()
