"""Differential checks against the anchored lexer plus explicit language additions."""

from collections import Counter
from hashlib import sha256
from itertools import product
import random
import re

from objectinfo import require
from syntax import AidError, lex, normalize_source
from verification.frontend import ROOT
from verification.system_contracts import cases

# Keep the independent, positional pattern, including its exact whitespace
# alphabet. Matching invalid input must stop at the very first character.
PREVIOUS = re.compile(
    r'[ \t\r\n]+|//[^\n]*|[A-Za-z_][A-Za-z_0-9]*|0x[0-9a-fA-F](?:_?[0-9a-fA-F])*|'
    r'[0-9](?:_?[0-9])*|::|->|==|!=|<=|>=|<<|>>|\.\.|=>|&&|\|\||[+*-]%|[][{}(),;.:=<>+*&|^!-]'
)
ALPHABET = 'x0_a.>!%-:/ \r\t\n@\x00Ж'
CHUNKS = (
    ' ',
    '\n',
    '\r',
    '\r\n',
    '\t\t',
    '0x',
    '_1',
    '..',
    '0x0F',
    '!is',
    'A',
    'name',
    '// ignore ',
    '/*',
    '///',
    '===',
    '&&',
    '||',
    '+%',
    '0_2',
    '9_',
    '🚲',
    '\u0085',
    '\u00a0',
    '\u2028',
    '\v',
    '\f',
    '\0',
)


def previous(source):
    line = col = 1
    pos = 0
    while pos < len(source):
        m = PREVIOUS.match(source, pos)
        if not m:
            # The old scanner already consumed all // comments and wrapping
            # operators. A remaining / or % is now an operator on its own.
            if source[pos] in '/%':
                yield 'token', source[pos], line, col
                pos += 1
                col += 1
                continue
            yield 'E01', source[pos], line, col
            return
        text = m.group()
        end = m.end()
        if text[0].isdigit() and not text.startswith('0x'):
            # A range delimiter never starts a fractional part.
            for pattern in (r'\.[0-9](?:_?[0-9])*',r'[eE][+-]?[0-9](?:_?[0-9])*'):
                suffix = re.compile(pattern).match(source,end)
                if suffix:
                    text += suffix[0]
                    end = suffix.end()
        if not text.isspace() and not text.startswith('//'):
            yield 'token', text, line, col
        pos = end
        if '\n' in text:
            line, col = line + text.count('\n'), len(text) - text.rfind('\n')
        else:
            col += len(text)
    yield 'token', '<eof>', line, col


def current(source):
    try:
        for t in lex(source):
            yield 'token', t.s, t.line, t.col
    except AidError as ex:
        t = ex.token
        require(ex.message == f'unexpected character {t.s!r}', 'lexical message changed')
        yield ex.code, t.s, t.line, t.col


def samples():
    for name in ('examples', 'verification', 'library'):
        for file in sorted((ROOT / name).rglob('*.aid')):
            yield 'file', file.read_bytes().decode('utf-8')
    for src, _ in cases():
        yield 'system', src
    for length in range(5):
        for row in product(ALPHABET, repeat=length):
            yield 'short', ''.join(row)
    gen = random.Random(45261)
    for _ in range(8192):
        yield 'mixed', ''.join(gen.choices(CHUNKS, k=gen.randint(1, 40)))
    for prefix in ('', '\r\n', 'a\tb', ' //'):
        for block in (' ', '\t', '\n', '\r\n'):
            for suffix in ('', '\x00', '0x1_ff', '// text\n='):
                yield 'long', prefix + block * 65536 + suffix


def main():
    categories = Counter()
    outcomes = Counter()
    traces = sha256()
    for category, source in samples():
        categories[category] += 1
        for program in (source, normalize_source(source)):
            expected = list(previous(program))
            actual = list(current(program))
            require(expected == actual, f'{category} lexical drift at source {categories[category]}')
            require(actual and actual[-1][0] in ('token', 'E01'), 'stream has no terminal token')
            outcomes[actual[-1][0]] += 1
            traces.update(repr(actual).encode())
            traces.update(b'\n')
    print('PASS sources', dict(categories))
    print('PASS raw and normalized streams, token spellings, first E01 and all coordinates', dict(outcomes))
    print('PASS ordered stream digest', traces.hexdigest())


if __name__ == '__main__':
    main()
