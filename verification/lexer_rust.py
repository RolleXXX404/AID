"""Compare the two production lexers, including the first E01 and UTF-8 positions."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import islice, product, zip_longest
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from objectinfo import require
from syntax import normalize_source
from verification.frontend import ROOT
from verification.lexer_parity import current, samples


def corpus():
    yield from samples()
    # Ambiguities introduced by fractions, ranges, exponents, / and %.
    for parts in product(
        ('0', '1', '1_2', '1_', '0x', '0x1e', '0xA_f', '0123'),
        ('', '.', '..', '.0', '.1_2', '._1', '.1_', '..2'),
        ('', 'e', 'E+', 'E-2', 'e3_4', 'e_2', 'e+_2', 'e1e2'),
        ('', '/', '%', '-%', '// я\r@', '\r\n🚲', '..x', ' //x\n.'),
    ):
        yield 'numbers', ''.join(parts)


def compare(expected, received, group, offset, profile):
    if received == expected:
        return
    for left, right in zip_longest(expected.splitlines(keepends=True), received.splitlines(keepends=True)):
        if left != right:
            index = int((left or right).split()[0])
            category, program = group[index]
            raise ValueError(
                f'Rust {profile} stream {offset + index} ({category}) {program[:60]!r} '
                f'Python {left!r}, Rust {right!r}'
            )
    raise ValueError('inconsistent token stream')


def streams(sources):
    for category, source in sources:
        # Python normalizes when constructing the parser. Rust recognizes
        # CR, CRLF and LF directly, so it must also see the original bytes.
        yield category, source
        yield category, normalize_source(source)


def verify(binaries, programs, *, pinned=None):
    cases = iter(programs)
    counts = Counter()
    digest = sha256()
    offset = 0
    while group := list(islice(cases, 4096)):
        data = bytearray()
        expected = bytearray()
        for index, (category, text) in enumerate(group):
            encoded = text.encode('utf-8')
            data.extend(f'{len(encoded)}\n'.encode('ascii'))
            data.extend(encoded)
            counts[category] += 1
            for kind, token, line, col in current(normalize_source(text)):
                end = col if token == '<eof>' else col + len(token)
                if kind == 'token':
                    row = f'{index} T {line} {col} {end} {token}\n'
                else:
                    row = f'{index} {kind} {line} {col} {end}\n'
                expected.extend(row.encode('ascii'))
                if token == '<eof>' or kind == 'E01':
                    counts['success' if kind == 'token' else kind] += 1
        if pinned is not None:
            require(not offset and expected == pinned, 'Python diverged from the fixed token sequence')
        for binary in binaries:
            received = subprocess.check_output([binary], input=data, timeout=30)
            compare(expected, received, group, offset, binary.name)
        digest.update(expected)
        offset += len(group)
    require(offset and counts['success'] + counts['E01'] == offset, 'incomplete token streams')
    print('PASS Python vs Rust debug and release', offset, 'streams', dict(counts))
    print('PASS token text, start and end coordinates, EOF and first E01', digest.hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('files', nargs='*', type=Path, help='optional additional UTF-8 sources')
    args = parser.parse_args()
    # Build a test executable from unmodified library sources with a private
    # driver appended in memory. Nothing is installed or added to the crate.
    rust = ROOT / 'rust'
    source = (
        (rust / 'lib.rs').read_bytes() + b'\n' + Path(__file__).with_name('lexer_stream.rs').read_bytes()
    )
    with TemporaryDirectory() as work:
        binaries = []
        for profile, flags in [('debug', []), ('release', ['-O'])]:
            binary = Path(work) / profile
            subprocess.run(
                ['rustc', '--edition=2024', '-Funsafe-code', *flags, '-o', binary, '-'],
                cwd=rust,
                input=source,
                timeout=120,
                check=True,
            )
            binaries.append(binary)
        verify(
            binaries,
            [('range', '// 🚲\r\n12.0e-3..5\r@'), ('empty', '')],
            pinned=b'0 T 2 1 8 12.0e-3\n0 T 2 8 10 ..\n0 T 2 10 11 5\n0 E01 3 1 2\n1 T 1 1 1 <eof>\n',
        )
        verify(binaries, streams(corpus()))
        if args.files:
            inputs = (('external', file.read_bytes().decode('utf-8')) for file in args.files)
            verify(binaries, streams(inputs))


if __name__ == '__main__':
    main()
