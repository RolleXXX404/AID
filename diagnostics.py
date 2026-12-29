"""One diagnostic, rendered either for a terminal or as a JSON object."""
from __future__ import annotations

import json
from pathlib import Path

from syntax import AidError, Token

HELP = dict(line.split(' ', 1) for line in
            Path(__file__).with_name('diagnostic-help.txt').read_text(encoding='ascii').splitlines())


def location(token: Token):
    length = 0 if token.s == '<eof>' else len(token.spelling or token.s)
    return dict(line=token.line, column=token.col, end_column=token.col + length)


def diagnostic(path, source: str, error: AidError, style='text', sources=None) -> str:
    if style == 'json':
        notes = [dict(**location(note.token), message=note.message) for note in error.notes]
        data = dict(file=str(path), **location(error.token), code=error.code,
                    message=error.message, notes=notes)
        if error.code in HELP:
            data['help'] = HELP[error.code]
        if error.replacement:
            data['replacement'] = error.replacement
        if hasattr(error, 'counterexample'):
            data['counterexample'] = error.counterexample.copy()
        if hasattr(error, 'proof'):
            data['proof'] = error.proof.copy()
        if sources:
            for entry in [data,*notes]:
                entry['file'],entry['line']=sources[entry['line']-1]
            model=data.get('counterexample',{})
            for name in ('exit','requirement'):
                key=name+'_line'
                if key in model:
                    model[name+'_file'],model[key]=sources[model[key]-1]
        return json.dumps(data, ensure_ascii=False)

    lines = source.split('\n')

    def at(token, message):
        line = lines[token.line - 1]
        prefix = line[:token.col - 1].expandtabs(4)
        width = max(1, location(token)['end_column'] - token.col)
        name,number=sources[token.line-1] if sources else (path,token.line)
        return (f'{name}:{number}:{token.col}: {message}\n'
                f'  {line.expandtabs(4)}\n  {" " * len(prefix)}{"^" * width}')

    parts = [at(error.token, f'{error.code}: {error.message}')]
    parts.extend(at(note.token, f'note: {note.message}') for note in error.notes)
    if error.replacement:
        parts.append(f'did you mean {error.replacement!r}?')
    if error.code in HELP:
        parts.append('help: ' + HELP[error.code])
    return '\n'.join(parts)
