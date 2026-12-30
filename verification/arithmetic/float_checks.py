"""Replay both FP encodings, compile generated bindings and validate code profiles."""

import argparse
from hashlib import sha256
import json
from math import ceil
from pathlib import Path
from random import Random
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from abi import interface
from abi_peer import compare
from aidllvm import TARGETS
from bundle import generate
from check import compile_source, compile_with_proofs
from objectinfo import require
from postcheck import group_claims
from verification.frontend import ROOT, OUT, RUST, checked_ir
from verification.native import native_target
from verification.rust_frontend import Corpus

SOURCE = ROOT / 'examples/arithmetic/floating.aid'
HOST = r"""
include!("module.rs");
fn main() {
    let v = [1.0f32, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0];
    let mut dst = -371.0f64;
    assert_eq!(Aid_const_OFFSET,0.125);
    assert_eq!(Aid_const_PRECISE,0.125);
    unsafe {
        assert_eq!(sum_samples(v.as_ptr()),36.0);
        assert_eq!(finite_sample(f64::INFINITY,&mut dst),1);
        assert_eq!(dst,-371.0);
        assert_eq!(finite_sample(9.25,&mut dst),0);
        assert_eq!(dst,9.25);
        assert_eq!(root(-0.0).to_bits(),(-0.0f64).to_bits());
        assert_eq!(adjust(4.0,0.25),1.125);
        assert_eq!(rounded_once().to_bits(),0x3f800001);
        assert_eq!(measure(i32::MIN),-2147483648.0);
        assert!(divide(0.0,0.0).is_nan());
    }
}
"""


def decimals():
    c = Corpus()
    random = Random(9281)
    for w in (32, 64):
        for i in range(512):
            n = random.randint(0, 10**33 - 1)
            exponent = random.randint(-120, 51) if w == 32 else random.randint(-398, 330)
            sign = '-' if i % 2 else ''
            text = f'{sign}{n // 1000}.{n % 1000:03d}e{exponent:+d}'
            c.add(f'proc f()->f{w} uses[fp] {{return {text};}}')
    print('Decimal corpus', dict(c.codes), flush=True)
    require(set(c.codes) == {'OK', 'E10'}, 'unexpected literal diagnostic')
    for mode in ('debug', 'release'):
        c.compare(OUT / mode / 'examples/check_corpus')


def timings(samples):
    text = SOURCE.read_text(encoding='ascii')
    for group in (1, 8):
        with group_claims(group):
            _, proofs = compile_with_proofs(text)
        summary = json.loads(
            subprocess.check_output([RUST, 'prove', SOURCE, '--group-claims', str(group)], timeout=60)
        )
        require(all(p['logic'] == 'QF_FPBV' for p in summary), 'wrong FP logic')
        checks = [
            (p['procedure'], p['conditions'], p.get('solver_queries', p['conditions'])) for p in summary
        ]
        require(
            checks == [(p.procedure, p.conditions, p.query.count('(check-sat')) for p in proofs],
            'different FP query counts',
        )
        print(
            'PASS group',
            group,
            'claims',
            sum(n for _, n, _ in checks),
            'queries',
            sum(n for _, _, n in checks),
            flush=True,
        )
    source = 'proc f(x:double)->double uses[fp] ensures[x>=0.0=>result==sqrt(x), x<0.0=>is_nan(result)]{return sqrt(x);}'
    _, (p,) = compile_with_proofs(source)
    rust = subprocess.check_output(
        [RUST, 'prove', '-', '--proc', 'f', '--format', 'smt2'], input=source.encode(), timeout=30
    )
    for frontend, script in [('Python', p.query.encode()), ('Rust', rust)]:
        require(
            script.count(b'(check-sat') == 2 and script.count(b'fpa2bv') == 2,
            'missing bit-vector conversion',
        )
        times = []
        for _ in range(samples):
            start = perf_counter_ns()
            answer = subprocess.check_output(['z3', '-in', '-smt2'], input=script, timeout=20).split()
            times.append((perf_counter_ns() - start) / 1e6)
            require(answer == [b'unsat', b'unsat'], 'uncertified FP query')
        print(
            frontend,
            'sqrt',
            len(script),
            'bytes, 2 queries',
            f'median {median(times):.3f} ms p95 {sorted(times)[ceil(0.95 * samples) - 1]:.3f} ms',
            'samples',
            ','.join(f'{v:.3f}' for v in times),
            flush=True,
        )


def profiles():
    text = SOURCE.read_text(encoding='ascii')
    baseline = None
    for target in TARGETS:
        for mode in ('expand', 'keep'):
            module = compile_source(text, target, loops=mode)
            raw = checked_ir(text, module, True)
            require(('phi float' in raw) == (mode == 'keep'), 'wrong floating accumulator')
            require(
                ' fast ' not in raw and ' contract ' not in raw and 'llvm.fma.' not in raw,
                'unsafe FP flags',
            )
            if target == 'riscv64':
                require('!"target-abi", !"lp64"' in raw, 'missing integer calling convention')
            if mode == 'expand':
                continue
            if baseline is None:
                baseline = interface(module)
            compare(module, baseline)
            files, report = generate(module, text.encode(), 2, target != 'wasm32', loops='keep')
            require(files['raw.ll'] == raw.encode(), 'changed input to backend')
            require('fp_features' in report['target'], 'missing FP profile')
            if target == 'riscv64':
                assembly = files['disassembly.txt']
                require(
                    b'fmv.w.x' in assembly and b'fmv.x.w' in assembly, 'incorrect RV64 FP register crossing'
                )
            print(
                'PASS',
                target,
                'two raw profiles, preserved loop, ABI and O2',
                sha256(files['module.o']).hexdigest(),
                flush=True,
            )
            if target == native_target():
                with TemporaryDirectory() as work:
                    root = Path(work)
                    for key in ('module.rs', 'module.o'):
                        (root / key).write_bytes(files[key])
                    (root / 'check.rs').write_text(HOST, encoding='ascii')
                    subprocess.run(
                        [
                            'rustc',
                            '--edition=2024',
                            '-D',
                            'warnings',
                            'check.rs',
                            '-C',
                            'link-arg=module.o',
                            '-o',
                            'client',
                        ],
                        cwd=work,
                        timeout=60,
                        check=True,
                    )
                    subprocess.run([root / 'client'], timeout=20, check=True)
                print('PASS generated Rust declarations and native calls', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--samples', type=int, default=5)
    opts = parser.parse_args()
    require(1 <= opts.samples <= 100, 'expected 1..100 samples')
    decimals()
    timings(opts.samples)
    profiles()


if __name__ == '__main__':
    main()
