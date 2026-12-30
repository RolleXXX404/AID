"""Offline help. No AID parsing, compiler services, network or subprocesses."""

from dataclasses import asdict, dataclass
import json
from pathlib import Path
import sys

USAGE = """aid guide [ТЕМА | E24 | --search СЛОВА] [--json | --example]
  aid guide bounds
  aid guide --search память
  aid guide retry --example | aid check -
"""
ROOT = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Topic:
    name: str
    title: str
    aliases: tuple[str, ...]
    doc: str
    codes: tuple[str, ...]
    text: str
    example: str

    def matches(self, words, hints):
        index = ' '.join(
            (
                self.name,
                self.title,
                *self.aliases,
                *self.codes,
                self.text,
                self.example,
                *(hints[c] for c in self.codes),
            )
        ).lower()
        return all(word in index for word in words)


def catalog():
    hints = dict(
        line.split(' ', 1) for line in (ROOT / 'diagnostic-help.txt').read_text('ascii').splitlines()
    )
    data = (ROOT / 'guide.txt').read_text('utf-8').strip()
    if not data.startswith('@'):
        raise ValueError('Некорректный заголовок справки')
    topics = []
    for record in data[1:].split('\n@'):
        head, body = record.split('\n', 1)
        name, title, labels, doc, codes = head.split('|')
        text, example = body.split('\n===\n')
        topics.append(
            Topic(name, title, tuple(labels.split()), doc, tuple(codes.split()), text, example + '\n')
        )
    return topics, hints


def render(args):
    opts = [word for word in args if word in ('--example', '--json')]
    args = [word for word in args if word not in opts]
    if len(opts) > 1:
        raise ValueError('Выберите один формат вывода')
    if args in (['--help'], ['-h']) and not opts:
        return USAGE
    topics, hints = catalog()
    detail = False
    code = None
    if not args or args == ['--list']:
        found = topics
    elif args[0] == '--search':
        words = ' '.join(args[1:]).lower().split()
        if not words:
            raise ValueError('Укажите слова для поиска')
        found = [t for t in topics if t.matches(words, hints)]
    elif len(args) == 1:
        key = args[0].lower()
        detail = True
        if key.upper() in hints:
            code = key.upper()
            found = [t for t in topics if code in t.codes]
        else:
            found = [t for t in topics if key == t.name or key in t.aliases]
    else:
        raise ValueError(USAGE.rstrip())
    if not found or (detail and len(found) != 1):
        raise ValueError('Тема не найдена. Список тем выводит aid guide')
    if opts == ['--json']:
        result = dict(format='aid.guide', version=1, topics=[asdict(t) for t in found])
        if code:
            result['diagnostic'] = dict(code=code, help=hints[code])
        return json.dumps(result, ensure_ascii=False, separators=(',', ':')) + '\n'
    if opts == ['--example']:
        if not detail:
            raise ValueError('Для --example укажите одну тему или код')
        return found[0].example
    if not detail:
        return USAGE + '\n' + ''.join(f'  {t.name:<16} {t.title}\n' for t in found)
    t = found[0]
    note = f'{code}  {hints[code]}\n\n' if code else ''
    codes = '  ' + ' '.join(t.codes) if t.codes else ''
    return f'{note}{t.title}  ·  {t.name}\n\n{t.text}\n\n{t.example}\n{t.doc}{codes}\n'


def main(args):
    try:
        sys.stdout.buffer.write(render(args).encode('utf-8'))
    except (ValueError, OSError) as exc:
        print(exc, file=sys.stderr)
        return 2
    return 0
