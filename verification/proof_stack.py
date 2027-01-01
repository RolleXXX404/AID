"""Run deep Rust integration tests in a Linux x86-64 debug build under QEMU user-mode."""

import argparse
import json
import os
from pathlib import Path
import re
import resource
import subprocess
from tempfile import TemporaryDirectory

from objectinfo import require
from verification.frontend import ROOT

BASE = 'ab25e9209451fb8e8784d0cd503469990e4d9fc9'
TARGET = 'x86_64-unknown-linux-musl'
REGRESSION = 'nested_signed_blocks_and_arithmetic_keep_both_depth_budgets'
BOUNDARY = 'proof_walk_keeps_the_full_block_and_expression_budgets_on_either_edge'


def frames(path):
    """Report maximum CFA offsets from rsp in two debug functions, not total stack use."""
    symbols = subprocess.check_output(['llvm-nm', '-C', '--defined-only', path], text=True, timeout=60)
    names = {
        int(addr, 16): name
        for addr, name in re.findall(
            r'^([0-9a-f]+) [tT] <aidc::post::Proof>::(walk|program_value)$', symbols, re.M
        )
    }
    unwind = subprocess.check_output(['readelf', '--debug-dump=frames-interp', path], text=True, timeout=60)
    active = None
    sizes = {}
    for line in unwind.splitlines():
        if m := re.search(r'FDE cie=.*?pc=([0-9a-f]+)', line):
            active = names.get(int(m[1], 16))
        elif active and (m := re.search(r'rsp\+(\d+)', line)):
            sizes[active] = max(int(m[1]), sizes.get(active, 0))
    require(len(names) == len(sizes) == 2, 'missing symbolic frame information')
    print('Maximum debug CFA offset from rsp, bytes', sizes, flush=True)


def build(root, out, env):
    args = [
        'cargo',
        'test',
        '--offline',
        '--locked',
        '--all-features',
        '--test',
        'frontend',
        '--target',
        TARGET,
        '--target-dir',
        out,
        '--no-run',
        '--message-format=json',
    ]
    p = subprocess.run(args, cwd=root, env=env, capture_output=True, text=True, timeout=480)
    if p.returncode:
        raise ValueError(f'cross build failed {p.stderr[-512:]} {p.stdout[-512:]}')
    rows = (json.loads(line) for line in p.stdout.splitlines())
    (binary,) = [
        row['executable']
        for row in rows
        if row['reason'] == 'compiler-artifact'
        and row['target']['name'] == 'frontend'
        and row['executable']
    ]
    return binary


def run(root, out, env, measure, *, control=False):
    binary = build(root, out, env)
    if measure:
        frames(binary)
    names = (
        [REGRESSION]
        if control
        else ['nested_', 'depth_budgets', 'floating_profile_and_deep_arithmetic', BOUNDARY]
    )
    p = subprocess.run(
        ['qemu-x86_64', '-cpu', 'max', binary, '--test-threads=1', '--nocapture', *names],
        cwd=out,
        env=env,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=240,
    )
    if control:
        require(
            p.returncode and REGRESSION in p.stdout and 'has overflowed its stack' in p.stdout,
            'the pinned build did not reproduce the expected stack overflow',
        )
        print('CONTROL', BASE, REGRESSION, 'stack overflow, return code', p.returncode, flush=True)
    else:
        print(p.stdout.strip(), flush=True)
        for expected in [
            REGRESSION,
            BOUNDARY,
            'nested_boolean_conditions_share_both_depth_budgets',
            'nested_slice_failures_and_expressions_keep_both_depth_budgets',
        ]:
            require(f'test {expected} ... ok' in p.stdout, 'missing required regression')
        require(p.returncode == 0 and 'test result: ok.' in p.stdout, 'depth tests failed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        '--control', action='store_true', help='also reproduce the old failure with rustc 1.100.1'
    )
    parser.add_argument(
        '--measure', action='store_true', help='inspect the two functions with llvm-nm and readelf'
    )
    args = parser.parse_args()
    version = subprocess.check_output(['rustc', '-Vv'], text=True, timeout=30)
    host = re.search('^host: (.+)$', version, re.M)[1]
    lib = Path(subprocess.check_output(['rustc', '--print', 'sysroot'], text=True, timeout=30).strip())
    linker = lib / 'lib/rustlib' / host / 'bin/rust-lld'
    require(linker.is_file(), 'rust-lld missing')
    env = dict(
        os.environ,
        CARGO_INCREMENTAL='0',
        CARGO_TARGET_X86_64_UNKNOWN_LINUX_MUSL_LINKER=str(linker),
        GIT_ALLOW_PROTOCOL='file',
        GIT_NO_LAZY_FETCH='1',
    )
    env.pop('RUST_MIN_STACK', None)
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    print(version.splitlines()[0], host, '->', TARGET, 'debug, default thread stack', flush=True)
    with TemporaryDirectory() as work:
        d = Path(work)
        if args.control:
            require('release: 1.100.1\n' in version, 'the historical control needs rustc 1.100.1')
            base = d / 'before'
            base.mkdir()
            raw = subprocess.check_output(
                ['git', '--no-replace-objects', 'archive', BASE], cwd=ROOT, env=env, timeout=90
            )
            subprocess.run(['tar', '-x', '-f', '-'], cwd=base, input=raw, check=True, timeout=90)
            run(base, d / 'old', env, args.measure, control=True)
        run(ROOT, d / 'new', env, args.measure)


if __name__ == '__main__':
    main()
