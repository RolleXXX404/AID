"""Independent token mutations for the experimental matrix parsers."""

from collections import Counter
from hashlib import sha256
from pathlib import Path

from objectinfo import require
from syntax import AidError, lex

from .agreement import rust_spec
from .compiler import build
from .execute import execute, reshape
from .law import specialize
from .source import limit

ALTERNATE = {
    '*': '+',
    '+': '-',
    '-': '*',
    '<=': '>=',
    '>=': '<=',
    'min': 'max',
    'max': 'sum',
    'sum': 'min',
    'u32': 'u64',
    'u64': 'u32',
    'loan': 'edit',
    'edit': 'loan',
    'read': 'write',
    'write': 'read',
    '&&': '||',
}


def edits(source):
    starts = [0]
    for line in source.splitlines(keepends=True):
        starts.append(starts[-1] + len(line))

    def offset(token):
        return starts[token.line - 1] + token.col - 1

    words = list(lex(source))[:-1]
    for i, token in enumerate(words):
        text = token.s
        start = offset(token)
        end = start + len(text)
        require(source[start:end] == text, 'wrong token position')
        other = '1' if text == '0' else '0' if text[0].isdigit() else 'x'
        for part in ('', f' {text} {text} ', ALTERNATE.get(text, other)):
            yield source[:start] + part + source[end:]
        if i + 1 < len(words):
            b = words[i + 1]
            yield source[:start] + b.s + ' ' + text + source[offset(b) + len(b.s) :]


def verify(accepted):
    results = Counter()
    runs = 0
    for text in accepted.values():
        checked, _ = build(text, profile='neon', opt=3)
        if checked.rejected:
            require(
                checked.rejected['code'] == 'M11' and checked.selected is checked.baseline,
                'unexpected inconclusive or incorrect schedule',
            )
        results[checked.decision] += 1
        law = checked.spec.law
        for sample in range(6):
            data = {}
            for view in law.views.values():
                low, high = law.bounds.get(view.name, (0, limit(view.width)))
                values = [
                    (low, high, low + (i * 137 + 11) % (high - low + 1), 0, limit(view.width), i)[sample]
                    for i in range(view.size)
                ]
                data[view.name] = reshape(values, view.shape)
            execute(checked, data)
            runs += 1
    print('PASS admitted laws', dict(results), 'interpreter comparisons', runs)


def main():
    seen = set()
    accepted = {}
    totals = Counter()
    transcript = sha256()
    for path in sorted((Path(__file__).parent / 'cases').glob('*.aid')):
        text = path.read_text(encoding='ascii')
        count = Counter()
        for changed in edits(text):
            if changed in seen or changed == text:
                continue
            seen.add(changed)
            try:
                formula = specialize(changed).canonical()
                error = None
            except AidError as ex:
                error = ex.code, ex.token.line, ex.token.col
                formula = None
            actual, refusal = rust_spec(changed)
            require(
                (formula, error) == (actual, refusal),
                f'{path.name}: Python {error}, Rust {refusal}, {changed!r}',
            )
            if formula:
                accepted[formula] = changed
            count[error[0] if error else 'accepted'] += 1
            for field in (changed, formula or repr(error)):
                transcript.update(sha256(field.encode()).digest())
        totals.update(count)
        print(
            path.name,
            count.total(),
            'accepted',
            count['accepted'],
            'same codes and positions',
            count.total() - count['accepted'],
            flush=True,
        )
    require(totals['accepted'] > 0 and totals.total() == len(seen), 'empty or repeated results')
    print('PASS', len(seen), 'edited programs', dict(sorted(totals.items())))
    print('PASS', len(accepted), 'distinct accepted laws, corpus digest', transcript.hexdigest())
    verify(accepted)
    print('exit 0')


if __name__ == '__main__':
    main()
