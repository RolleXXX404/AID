"""Exercise the guide in unrelated directories, with an empty tool search path."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from aidguide import catalog, render
from check import compile_with_proofs
from objectinfo import require
from verification.frontend import OUT, ROOT


def flags_from_stdin(binary, work):
    """The range of the highlighted token is part of the editor interface."""
    entry = [sys.executable, '-B', ROOT / 'aid']
    raw = render(['bool', '--example']).encode()
    outputs = []
    for cli in (entry, [binary]):
        outputs.append(subprocess.check_output([*cli, 'raw', '-'], input=raw, cwd=work, timeout=30))
    require(outputs[0] == outputs[1] and b'ret i1' in outputs[0], 'bool stdin mismatch')
    labels = ', '.join(map(str, range(126)))
    examples = [
        ('E10', 'proc f()->bool uses[]{return 1;}'),
        ('E12', 'proc f(x:bool)->u32 uses[]{return x;}'),
        ('E12', 'proc f(x:u32)->bool uses[]{return x;}'),
        ('E55', 'proc f(x:i64)->bool uses[]{return x;}'),
        ('E92', 'proc f(x:bool)->u32 uses[]{return when(x){false->3;};}'),
        ('E90', 'proc f(x:u32)->u32 uses[]{return when (x) {' + labels + ' -> 1; else -> 2;};}'),
    ]
    for code, text in examples:
        rows = []
        for cli in (entry, [binary]):
            p = subprocess.run(
                [*cli, 'check', '-', '--diagnostic-format=json'],
                input=text.encode(),
                cwd=work,
                capture_output=True,
                timeout=30,
            )
            require(p.returncode == 1 and not p.stdout, f'expected {code} at stdin')
            diag = json.loads(p.stderr)
            require(diag['code'] == code, f'wrong diagnostic for {text[:50]}')
            rows.append(tuple(diag[k] for k in ('line', 'column', 'end_column', 'message', 'help')))
        require(rows[0] == rows[1], f'different {code} span or explanation: {rows}')
    print(
        'PASS', binary.name, 'bool stdin and', len(examples), 'exact diagnostic spans and hints', flush=True
    )


def compare(binary, work):
    topics, hints = catalog()
    calls = 0

    def ask(*args, bad=False):
        nonlocal calls
        calls += 1
        p = subprocess.run(
            [binary, 'guide', *args],
            cwd=work,
            capture_output=True,
            timeout=10,
            env=dict(os.environ, PATH=str(work / 'empty')),
        )
        if bad:
            require(p.returncode == 2 and not p.stdout and p.stderr, 'invalid topic produced output')
        else:
            require(p.returncode == 0 and not p.stderr, f'guide failed {args} {p.stderr[:100]!r}')
            if '--json' in args:
                require(json.loads(p.stdout) == json.loads(render(args)), f'JSON mismatch {args}')
            else:
                require(p.stdout == render(args).encode(), f'text mismatch {args}')
        return p.stdout

    for args in [
        [],
        ['--json'],
        ['--list'],
        ['--help'],
        ['-h'],
        ['--search', 'ПАМЯТЬ'],
        ['--search', 'loop', '--json'],
        ['--search', 'NaN', 'fp'],
        ['--search', 'E72'],
        ['--search', '--require-sumsq'],
    ]:
        ask(*args)
    for code in hints:
        ask(code.lower(), '--json')
        ask(code)
    conditions = 0
    for topic in topics:
        ask(topic.name)
        for key in topic.aliases:
            ask(key)
        source = ask('--example', topic.name)
        args = ['--require-sumsq', 'power'] if topic.name == 'sumsq' else []
        check = subprocess.run(
            [binary, 'raw', '-', *args], input=source, cwd=work, capture_output=True, timeout=60
        )
        m, ps = compile_with_proofs(source.decode())
        require(
            check.returncode == 0 and not check.stderr and check.stdout == m.ir.encode(), f'IR {topic.name}'
        )
        conditions += sum(p.conditions for p in ps)
    for args in [
        ['bad'],
        ['--search'],
        ['--search', 'zzzzz_84027'],
        ['--json', '--example', 'calls'],
        ['E00'],
        ['--example'],
        ['../README.md'],
        ['--list', '--list'],
    ]:
        ask(*args, bad=True)
    require(not list((work / 'empty').iterdir()), 'unexpected artifacts')
    print(
        'PASS',
        binary.name,
        calls,
        'CLI comparisons',
        len(hints),
        'diagnostics',
        len(topics),
        'identical examples',
        conditions,
        'claims, embedded help with empty PATH',
        flush=True,
    )


def main():
    version = subprocess.check_output(
        [sys.executable, '-B', ROOT / 'aid', '--version'], cwd=ROOT, timeout=30
    )
    require(version.startswith(b'aid '), 'unexpected AID version prefix')
    with TemporaryDirectory() as temp:
        folder = Path(temp)
        (folder / 'empty').mkdir()
        for mode in ('debug', 'release'):
            dest = folder / f'aid-{mode}'
            shutil.copyfile(OUT / mode / 'aidc-rs', dest)
            dest.chmod(0o700)
            for flag in ('-V', '--version'):
                actual = subprocess.check_output([dest, flag], cwd=folder, timeout=30)
                require(actual == b'aidc-rs ' + version[4:], 'different Python and Rust versions')
            print('PASS', mode, 'Python and Rust package version', version[4:].decode().strip(), flush=True)
            flags_from_stdin(dest, folder)
            compare(dest, folder)
        for file in ('aid', 'aidguide.py', 'guide.txt', 'diagnostic-help.txt'):
            shutil.copyfile(ROOT / file, folder / file)
        # Import no part of the Python frontend. Only the help data is present.
        p = subprocess.run(
            [sys.executable, '-B', folder / 'aid', 'guide', '--json'],
            cwd=folder,
            env={'PATH': str(folder / 'empty'), 'PYTHONIOENCODING': 'utf-8'},
            capture_output=True,
            timeout=10,
        )
        require(
            not p.stderr and p.returncode == 0 and json.loads(p.stdout) == json.loads(render(['--json'])),
            'Python guide needs additional files or tools',
        )
        print('PASS standalone Python guide, no compiler, external tools or additional files')


if __name__ == '__main__':
    main()
