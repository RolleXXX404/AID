"""Generate and check ordinary AID helpers for an explicitly partitioned record."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import subprocess
import sys

from check import compile_source
from floatmath import real
from syntax import IDENT, MAX_WALK
from tool_reports import verify_source


@dataclass(frozen=True)
class Frame:
    helpers: str
    round_trip: str
    copied: tuple[str, ...]
    kept: tuple[str, ...]


def _proc(name, parameters, uses, rules, statements, requires=None):
    rows = [f'{name}({parameters}) -> u32', f'    uses [{uses}]']
    if requires:
        rows.append(f'    requires [{requires}]')
    rows += ['    ensures [', '        ' + ',\n        '.join(rules), '    ] {']
    rows.extend('    ' + s for s in statements)
    return '\n'.join([*rows, '}']) + '\n'


def generate(
    schema: str,
    *,
    state: str,
    frame: str,
    pages: int,
    keep: tuple[str, ...],
    save='save_page',
    restore='load_page',
    rust=False,
) -> Frame:
    """Return checked AID text. The generated pair has no hidden snapshot storage.

    The frame record defines the copied fields. Every other state field
    must have an explicit policy to keep the value held before restoration.
    """
    for key in (state, frame, save, restore):
        if type(key) is not str or not IDENT.fullmatch(key):
            raise ValueError('expected an unqualified AID identifier')
    if type(pages) is not int or not 1 <= pages <= MAX_WALK:
        raise ValueError(f'expected 1..{MAX_WALK} pages for the bounded all contract')
    if (
        type(keep) not in (tuple, list)
        or not all(type(k) is str for k in keep)
        or len(keep) != len(set(keep))
    ):
        raise ValueError('expected distinct retained field names')
    marker = 'frame_schema_probe'
    parsed = compile_source(schema + f'\nproc {marker}()->u32 uses[]{{return 0;}}')
    if list(parsed.procs) != [marker]:
        raise ValueError('supply the declarations separately from the executable code')
    if state not in parsed.records or frame not in parsed.records:
        raise ValueError('state and frame must name declared records')
    fields = {m.name.s: m for m in parsed.records[state].fields}
    copied = tuple(m.name.s for m in parsed.records[frame].fields)
    for member in parsed.records[frame].fields:
        key = member.name.s
        source = fields.get(key)
        if source is None or (source.width, source.domain) != (member.width, member.domain):
            raise ValueError(f'{key}: missing state field or different nominal type')
    retained = set(keep)
    if both := retained.intersection(copied):
        raise ValueError('fields in both lists: ' + ', '.join(sorted(both)))
    if extra := retained - fields.keys():
        raise ValueError('unknown retained fields: ' + ', '.join(sorted(extra)))
    if missing := fields.keys() - retained - set(copied):
        raise ValueError('fields without a policy: ' + ', '.join(sorted(missing)))
    kept = tuple(k for k in fields if k in retained)
    effect = 'fp, ' if any(real(m.domain) for m in fields.values()) else ''

    def equal(key, left, right):
        if real(fields[key].domain):
            return f'equal_or_both_nan({left}, {right})'
        return f'{left} == {right}'

    def stable(key):
        return equal(key, 's.' + key, f'old(s.{key})')

    page = f'buffer<{frame},{pages}>'
    bound = f'page < {pages}'
    writes = []
    reads = []
    saved = ['result == 0']
    loaded = ['result == 0', *(stable(k) for k in kept)]
    for k in copied:
        x, y = f'frames[page].{k}', f's.{k}'
        saved.append(equal(k, x, y))
        loaded.append(equal(k, y, x))
        writes.append(f'{x} = {y};')
        reads.append(f'{y} = {x};')
    for k in copied:
        current = f'frames[other].{k}'
        rule = equal(k, current, f'old({current})')
        saved.append(f'all other in 0..{pages} limit {pages} {{ other != page => {rule} }}')

    put = _proc(
        f'internal proc {save}',
        f's: loan {state}, frames: edit {page}, page: u32',
        effect + 'read(s), read(frames), write(frames)',
        saved,
        [*writes, 'return 0;'],
        bound,
    )
    get = _proc(
        f'internal proc {restore}',
        f's: edit {state}, frames: loan {page}, page: u32',
        effect + 'read(s), write(s), read(frames)',
        loaded,
        [*reads, 'return 0;'],
        bound,
    )
    # Check composition by contract in a public proof client. This client
    # is not part of the output unless the user asks for the example.
    client = _proc(
        'proc frame_round_trip',
        f's: edit {state}, frames: edit {page}, page: u32',
        effect + 'read(s), write(s), read(frames), write(frames)',
        [
            f'{bound} => result == 0',
            f'page >= {pages} => result == 1 && unwritten(s) && unwritten(frames)',
            *(stable(k) for k in fields),
        ],
        [
            f'guard {bound} else return 1;',
            f'let stored = {save}(&s, &mut frames, page);',
            f'return {restore}(&mut s, &frames, page);',
        ],
    )
    result = Frame(put + '\n' + get, client, copied, kept)
    verify_source((schema + '\n' + result.helpers + '\n' + result.round_trip).encode(), rust)
    return result


def main(argv):
    parser = argparse.ArgumentParser(
        description=__doc__, prog='python3 -m library.frames', allow_abbrev=False
    )
    parser.add_argument('schema', type=Path)
    parser.add_argument('--state', required=True)
    parser.add_argument('--frame', required=True)
    parser.add_argument('--pages', required=True, type=int)
    parser.add_argument(
        '--keep', action='append', default=[], help='one explicitly retained field, repeatable'
    )
    parser.add_argument('--save', default='save_page')
    parser.add_argument('--restore', default='load_page')
    parser.add_argument('--rust', action='store_true', help='check matching LLVM IR in Rust')
    parser.add_argument('--example', action='store_true', help='include schema and round-trip client')
    parser.add_argument('-o', '--out', type=Path, help='new output file, default stdout')
    args = parser.parse_args(argv)
    try:
        schema = args.schema.read_text(encoding='utf-8')
        out = generate(
            schema,
            state=args.state,
            frame=args.frame,
            pages=args.pages,
            keep=args.keep,
            save=args.save,
            restore=args.restore,
            rust=args.rust,
        )
        text = schema + '\n' + out.helpers + '\n' + out.round_trip if args.example else out.helpers
        if args.out:
            with args.out.open('x', encoding='utf-8') as stream:
                stream.write(text)
        else:
            sys.stdout.write(text)
        return 0
    except (ValueError, OSError, RuntimeError, subprocess.SubprocessError) as exc:
        print(exc, file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
