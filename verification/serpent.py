"""Read the pinned Serpent case into local verification runs only."""

from hashlib import sha256
import json
from pathlib import Path

from objectinfo import require

MANIFEST = '02436381a7a3ef1b528f2d363fb9f3a7985051f2bc18dfd9cc5a8c2af477f9af'


def contents(source):
    source = source.resolve()
    raw = (source / 'SHA256SUMS').read_bytes()
    require(sha256(raw).hexdigest() == MANIFEST, 'expected Serpent snapshot ea58f1d')
    seen = set()
    for line in raw.decode().splitlines():
        digest, name = line.split('  ', 1)
        rel = Path(name)
        path = source / rel
        require(not rel.is_absolute() and '..' not in rel.parts and rel not in seen, 'unexpected path')
        require(path.resolve().is_relative_to(source) and not path.is_symlink(), 'unexpected case link')
        data = path.read_bytes()
        require(sha256(data).hexdigest() == digest, f'unexpected contents of {name}')
        seen.add(rel)
        yield rel, data
    require(len(seen) == 216, 'unexpected case inventory')


def application(source):
    data = {str(p): v for p, v in contents(source) if p.parts[0] in ('src', 'reports')}
    text = data['src/temple.aid'].decode()
    edits = {
        item['name']: item
        for item in json.loads(data['reports/controls.json'])
        if item['frontend'] == 'python' and item['require_sumsq']
    }
    require(len(edits) == 9 and all(text.count(e['before']) == 1 for e in edits.values()), 'wrong edits')
    return text, edits


def changed(text, edit):
    require(text.count(edit['before']) == 1, 'ambiguous edit')
    return text.replace(edit['before'], edit['after'])


def steering(text):
    """Two algebraic identities applied to different parts of a small helper."""
    start = text.index('fn steer(')
    brace = text.index('{', start)
    end = text.index('\n}', brace)
    head = text[start:brace]
    body = text[brace:end]
    require(
        head.count('result < 4') == 1 and body.count('previous & 3') == 1, 'unexpected steering function'
    )
    a = text[:brace] + body.replace('previous & 3', 'previous % 4') + text[end:]
    b = text[:start] + head.replace('result < 4', 'result <= 3') + text[brace:]
    return a, b
