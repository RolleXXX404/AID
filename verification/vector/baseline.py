"""Compare immutable AID releases on sources from the selected baseline."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
BEFORE = 'ce5a84e4b21b3e92ba6319cb18455b60785814a9'
AFTER = '27e934af11ba664fde0285f24e61864ee2245574'
BEFORE_LOOPS = '3c68d58d9d686e1d5ed18629b5e73e54a1386dc8'


def collect(out, include_simd=False):
    # Load the compiler from the archived release, not from the testing checkout.
    sys.path.insert(0, str(Path.cwd()))
    from abi import interface
    from aidllvm import emit_bundle
    from check import compile_with_proofs
    from syntax import AidError

    reference = out.parent / 'before-source'
    paths = sorted(p.relative_to(reference) for p in (reference / 'examples').rglob('*.aid'))
    if not paths or any(p.read_bytes() != (reference / p).read_bytes() for p in paths):
        raise ValueError('baseline examples missing or modified')

    for target in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
        counts = Counter()
        for path in paths:
            text = path.read_text(encoding='utf-8')
            if path == Path('examples/modules/main.aid'):
                text = path.with_name('math.aid').read_text(encoding='utf-8') + '\n' + text
            try:
                module, proofs = compile_with_proofs(text, target)
            except AidError as ex:
                if target != 'wasm32' or ex.code != 'E07':
                    raise
                counts['E07'] += 1
                continue
            directory = out / target / path
            directory.mkdir(parents=True)
            counts['sources'] += 1
            ir = module.ir
            (directory / 'raw.ll').write_bytes(ir.encode())
            (directory / 'abi.json').write_bytes(interface(module).encode())
            for proof in proofs:
                (directory / f'{proof.procedure}.smt2').write_bytes(proof.query.encode())
                counts['proofs'] += 1
            for opt in range(4):
                for kind, blob in emit_bundle(ir, target, opt).items():
                    (directory / f'O{opt}.{kind}').write_bytes(blob)
                    counts[kind] += 1
            if include_simd:
                from aidllvm import SIMD_FEATURES

                raw = module.llvm_ir(simd=True)
                (directory / 'simd.ll').write_bytes(raw.encode())
                for label, (owner, _) in SIMD_FEATURES.items():
                    if owner != target:
                        continue
                    (directory / f'{label}.json').write_bytes(interface(module, simd=label).encode())
                    for opt in range(4):
                        for kind, blob in emit_bundle(raw, target, opt, simd=label).items():
                            (directory / f'{label}-O{opt}.{kind}').write_bytes(blob)
                            counts['simd_' + kind] += 1
        print(target, dict(counts), flush=True)


def compare(work, after=AFTER, *, loops=False):
    print('AID baseline artifacts, local snapshots with no external inputs', flush=True)
    for side, revision in [('before', BEFORE_LOOPS if loops else BEFORE), ('after', after)]:
        print(side, revision, flush=True)
        source = work / (side + '-source')
        source.mkdir()
        archive = subprocess.check_output(
            ['git', '--no-replace-objects', 'archive', revision], cwd=ROOT, timeout=60
        )
        subprocess.run(['tar', '-xf', '-'], cwd=source, input=archive, check=True, timeout=60)
        subprocess.run(
            [
                sys.executable,
                '-I',
                '-B',
                Path(__file__).resolve(),
                '--collect-all' if loops else '--collect',
                work / side,
            ],
            cwd=source,
            check=True,
            timeout=600,
        )
    subprocess.run(['diff', '-qr', 'before', 'after'], cwd=work, check=True, timeout=120)
    data = work / 'after'
    paths = sorted(p for p in data.rglob('*') if p.is_file())
    listing = ''.join(f'{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(data)}\n' for p in paths)
    print('full byte comparison passed', len(paths), dict(Counter(p.suffix for p in paths)))
    print('manifest digest', sha256(listing.encode()).hexdigest())
    print('object bytes', sum(p.stat().st_size for p in paths if p.suffix == '.obj'))
    print('exit 0')


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] in ('--collect', '--collect-all'):
        collect(Path(sys.argv[2]), sys.argv[1] == '--collect-all')
    else:
        if sys.argv[1:] not in ([], ['--head'], ['--loops']):
            raise SystemExit('usage: python3 -m verification.vector.baseline [--head | --loops]')
        after = (
            subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True, timeout=30).strip()
            if sys.argv[1:]
            else AFTER
        )
        with TemporaryDirectory(prefix='aid-vector-baseline-') as tmp:
            compare(Path(tmp), after, loops=sys.argv[1:] == ['--loops'])
