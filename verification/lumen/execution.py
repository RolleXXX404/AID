"""Run Lumen checks only against binaries rebuilt in a private temporary directory."""

from pathlib import Path
import re
import shutil
import subprocess
import sys
import os

from audit import closed
from objectinfo import inspect_elf, require
from verification.cross import FLAGS
from verification.frontend import ROOT
from verification.loops.checks import CFLAGS, FREESTANDING, PROFILES
from verification.lumen import digest
from verification.lumen.builds import UNITS
from verification.native import native_target


def copy_inputs(read, dest, names):
    for name in names:
        local = dest / name
        local.parent.mkdir(exist_ok=True, parents=True)
        local.write_bytes(read(name, binary=True))


def run(work, *args, timeout=180, env=None, data=None):
    task = subprocess.run(args, cwd=work, input=data, capture_output=True, timeout=timeout, env=env)
    if task.returncode:
        raise RuntimeError(f'{Path(args[0]).name} exit {task.returncode}: {task.stderr[-1000:]!r}')
    return task.stdout


def objects(folder, label):
    target = label.split('-')[0]
    return [folder / 'artifacts' / (label if key == 'raster' else target) / (key + '.o') for key in UNITS]


def android_registers(blob):
    """Android reserves x18. The stand-alone AID target does not."""

    def no_x18(name, code):
        require(
            not any(re.search(r'\b[wx]18\b', s) for _, _, s in code),
            f'{name} uses the Android platform register',
        )

    inspect_elf(blob, 'aarch64', {}, simd='neon', inspect_code=no_x18)


def native(read, folder, *, ubsan=False, asan_cc=None):
    target = native_target()
    root = folder / 'artifacts' / target
    copy_inputs(read, folder, ['tests/native.c'])
    extra = []
    if asan_cc:
        extra = ['-O1', '-fsanitize=address,undefined', '-fno-omit-frame-pointer']
        if target == 'aarch64' and b'android' in run(folder, asan_cc, '-dumpmachine'):
            for path in objects(folder, target):
                android_registers(path.read_bytes())
    elif ubsan:
        extra = [
            '-O1',
            '-D_FORTIFY_SOURCE=3',
            '-fsanitize=undefined,bounds',
            '-fno-sanitize-recover=all',
            '-fno-omit-frame-pointer',
            '-no-pie',
        ]
    run(
        folder,
        asan_cc or 'cc',
        *CFLAGS,
        *extra,
        '-I',
        root,
        'tests/native.c',
        *objects(folder, target),
        '-o',
        'host',
    )
    if asan_cc:
        names = run(folder, 'nm', 'host')
        require(
            b'__asan_init' in names and b'__ubsan_handle_' in names, 'missing sanitizer instrumentation'
        )
    env = dict(os.environ, ASAN_OPTIONS='detect_leaks=0:halt_on_error=1', UBSAN_OPTIONS='halt_on_error=1')
    lines = run(folder, folder / 'host', env=env)
    require(lines == read('reports/native.txt', binary=True), 'native checks changed')
    return digest(lines)


# Only I/O is elided in user-mode QEMU. Preserve every assertion and the
# freestanding memory functions. A failed assertion becomes a nonzero exit.
HEADERS = {
    'assert.h': """_Noreturn void finish(int);
#define assert(x) ((x) ? (void)0 : finish(1+__LINE__%250))
""",
    'inttypes.h': '#include <stdint.h>\n#define PRIu64 "lu"\n',
    'stdio.h': """static inline int printf(const char *fmt,...) { (void)fmt; return 0; }
static inline int puts(const char *str) { (void)str; return 0; }
""",
    'string.h': """#include <stddef.h>
void *memset(void *,int,size_t);
int memcmp(const void *,const void *,size_t);
""",
}
CROSS = {
    'aarch64': 'neon',
    'x86_64': 'sse2',
    'x86_64-scalar': 'sse2',
    'x86_64-avx2': 'avx2',
    'riscv64': 'rvv',
}


def qemu(read, folder, label):
    compiler = shutil.which('clang-19') or shutil.which('clang')
    require(compiler, 'Clang required for --cross')
    target = label.split('-')[0]
    headers = folder / 'freestanding'
    headers.mkdir(exist_ok=True)
    for name, content in HEADERS.items():
        (headers / name).write_text(content, encoding='ascii')
    copy_inputs(read, folder, ['tests/native.c'])
    exe = folder / ('user-' + label)
    run(
        folder,
        compiler,
        '--target=' + target + '-linux-gnu',
        *FLAGS[target],
        *CFLAGS,
        *FREESTANDING,
        '-fno-pie',
        '-fuse-ld=lld',
        '-nostdlib',
        '-static',
        '-I',
        headers,
        '-I',
        folder / 'artifacts' / target,
        'tests/native.c',
        ROOT / 'verification/cross.c',
        *objects(folder, label),
        '-o',
        exe,
    )
    closed(exe.read_bytes())
    cpus = PROFILES[CROSS[label]]
    for cpu in cpus:
        run(folder, 'qemu-' + target, '-cpu', cpu, exe, timeout=360)
    return list(cpus)


def web(read, folder, expected):
    copy_inputs(
        read,
        folder,
        [
            'tests/cast.js',
            'tests/ui.js',
            'tests/cli.py',
            'tests/frame.c',
            'tools/engine.js',
            'tools/lumen.js',
            'tools/wasm.py',
            'tools/build.py',
            'web/shell.html',
            'web/lumen.js',
            'web/scene.js',
            'web/app.js',
        ],
    )
    build = folder / 'build'
    build.mkdir()
    # The pinned packaging script with "html" only embeds our new modules.
    run(folder, sys.executable, '-E', '-s', '-S', '-B', 'tools/build.py', 'html')
    logs = run(folder, 'node', 'tests/cast.js')
    require(logs == read('reports/cast.txt', binary=True), 'changed compositor tests or privacy control')
    for name in ('sample.lmn', 'back.u32', 'top.u32', 'private.u32'):
        require((build / name).read_bytes() == read('examples/' + name, binary=True), 'changed ' + name)
    require(
        (build / 'traffic.json').read_bytes() == read('reports/traffic.json', binary=True),
        'traffic changed',
    )
    pixels = (build / 'public.xrgb').read_bytes()
    require(pixels == expected, 'public surface mismatch')
    dom = run(folder, 'node', 'tests/ui.js')
    require(b'PASS' in dom, 'simulated UI checks incomplete')
    cli = run(folder, sys.executable, '-I', '-S', '-B', 'tests/cli.py', '--native')
    require(b'PASS native' in cli and b'PASS CLI' in cli, 'native/Wasm image comparison incomplete')
    return dict(cast=digest(logs), public=digest(pixels), dom=digest(dom), cli=digest(cli))
