"""Compile and execute the two binding examples from the window guide."""

from pathlib import Path
import sys
import subprocess
from tempfile import TemporaryDirectory

from objectinfo import require
from verification.doccheck import examples
from verification.frontend import ROOT
from verification.lumen.execution import run
from verification.native import native_target
from verification.windows.checks import HERE, REQUESTS


def main():
    (rs,) = examples('windows.md', 'call_sample(tile', language='rust')
    (js,) = examples('windows.md', 'api.sample.grid(', language='js')
    with TemporaryDirectory() as name:
        work = Path(name)
        for target in (native_target(), 'wasm32'):
            out = work / target
            args = [
                sys.executable,
                '-B',
                ROOT / 'aidc.py',
                'window',
                HERE / 'tiles.aid',
                *('--window=' + a for a in REQUESTS),
                '--target',
                target,
                '--loops',
                'auto',
                '-O3',
                '-o',
                out,
            ]
            if target != 'wasm32':
                args.append('--simd')
            run(work, *args)
            run(out, 'sha256sum', '-c', '--quiet', 'SHA256SUMS')
            if target == 'wasm32':
                (out / 'demo.cjs').write_text(js)
                run(out, 'node', 'demo.cjs')
            else:
                (out / 'main.rs').write_text(rs)
                run(out, 'rustc', '--edition', '2024', '-O', 'main.rs', '-C', 'link-arg=module.o')
                run(out, out / 'main')
            print(f'PASS {target}: window CLI and documentation example', flush=True)
        invalid = work / 'rejected'
        request = subprocess.run(
            [
                sys.executable,
                '-B',
                ROOT / 'aidc.py',
                'window',
                HERE / 'tiles.aid',
                '--window',
                'sample.dst=8x8',
                '-o',
                invalid,
            ],
            cwd=work,
            capture_output=True,
            timeout=60,
        )
        require(
            request.returncode and b'loan view' in request.stderr and not invalid.exists(),
            'bad CLI error for an edit parameter',
        )
        print('PASS no partial directory for an invalid edit window')


if __name__ == '__main__':
    main()
