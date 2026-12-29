"""Compare immutable AID releases on the original baseline sources, without --simd."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
BEFORE = 'ce5a84e4b21b3e92ba6319cb18455b60785814a9'
AFTER = '27e934af11ba664fde0285f24e61864ee2245574'


def collect(out):
    # Load the compiler from the archived release, not from the testing checkout.
    sys.path.insert(0, str(Path.cwd()))
    from abi import interface
    from aidllvm import emit_bundle
    from check import compile_with_proofs
    from syntax import AidError

    for target in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
        counts = Counter()
        for path in sorted(Path('examples').rglob('*.aid')):
            if path in (Path('examples/systems/simd.aid'), Path('examples/systems/loop_policy.aid')):
                continue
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
        print(target, dict(counts), flush=True)


def compare(work, after=AFTER):
    print('AID baseline artifacts, local snapshots with no external inputs', flush=True)
    for side, revision in [('before', BEFORE), ('after', after)]:
        print(side, revision, flush=True)
        source = work / (side + '-source')
        source.mkdir()
        archive = subprocess.check_output(
            ['git', '--no-replace-objects', 'archive', revision], cwd=ROOT, timeout=60
        )
        subprocess.run(['tar', '-xf', '-'], cwd=source, input=archive, check=True, timeout=60)
        subprocess.run(
            [sys.executable, '-I', '-B', Path(__file__).resolve(), '--collect', work / side],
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
    if len(sys.argv) == 3 and sys.argv[1] == '--collect':
        collect(Path(sys.argv[2]))
    else:
        if sys.argv[1:] not in ([], ['--head']):
            raise SystemExit('usage: python3 -m verification.vector.baseline [--head]')
        after = (
            subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True, timeout=30).strip()
            if sys.argv[1:]
            else AFTER
        )
        with TemporaryDirectory(prefix='aid-vector-baseline-') as tmp:
            compare(Path(tmp), after)
