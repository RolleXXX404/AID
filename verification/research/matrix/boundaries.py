"""Check native row extents and actual refusal stores at protected page edges."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from aidllvm import SIMD_DEFAULTS
from objectinfo import require
from verification.native import native_target

from .compiler import build, digest

HERE = Path(__file__).parent
SHAPES = ((1, 1, 1), (2, 3, 4), (3, 4, 2), (4, 2, 3), (4, 4, 4), (3, 7, 8), (8, 7, 3), (7, 7, 7), (8, 8, 8))


def trial(folder, host, profile, width, shape):
    rows, inner, cols = shape
    src = (HERE / 'cases/matmul.aid').read_text(encoding='ascii')
    src = (
        src.replace('Row=4', f'Row={rows}')
        .replace('Inner=4', f'Inner={inner}')
        .replace('Col=4', f'Col={cols}')
    )
    src = src.replace('view<u32', f'view<u{width}')
    checked, files = build(src, target=host, opt=3, profile=profile, strict=True)
    require(not checked.rejected, 'unexpected fallback')
    for key in ('module.h', 'module.o'):
        (folder / key).write_bytes(files[key])
    subprocess.run(
        [
            'cc',
            '-O2',
            '-fno-lto',
            '-fno-tree-vectorize',
            '-no-pie',
            '-std=c11',
            '-Wall',
            '-Wextra',
            '-Werror',
            '-I',
            folder,
            f'-DROWS={rows}',
            f'-DINNER={inner}',
            f'-DCOLS={cols}',
            f'-DWIDTH={width}',
            HERE / 'boundaries.c',
            'module.o',
            '-o',
            'bounds',
        ],
        cwd=folder,
        check=True,
        timeout=60,
    )
    reply = subprocess.check_output([folder / 'bounds'], cwd=folder, timeout=60)
    count, page = map(int, reply.split())
    require(count == 8 * (1 + rows * inner + inner * cols) and page >= 4096, 'incomplete boundary scan')
    print(
        f'PASS u{width} {rows}x{inner}x{cols} O3 {profile or "base"} {checked.decision} '
        f'page={page} calls={count} object={digest(files["module.o"])}',
        flush=True,
    )
    return count


def main():
    host = native_target()
    print('Host', host, flush=True)
    total = 0
    cases = 0
    with TemporaryDirectory(prefix='aid-row-edge-') as tmp:
        folder = Path(tmp)
        for width in (32, 64):
            for shape in SHAPES:
                for profile in (None, SIMD_DEFAULTS[host]):
                    total += trial(folder, host, profile, width, shape)
                    cases += 1
    print('PASS', cases, 'objects', total, 'calls,', total - 8 * cases, 'with read-only output')
    print('exit 0')


if __name__ == '__main__':
    main()
