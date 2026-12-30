"""Opt-in incremental contract checking for successive, complete AID sources.

Only the ordinary frontend creates goals. Never deserialize a proof, cache
entry or solver answer. Every request goes through the compiler again.
"""

import argparse
import json
from pathlib import Path
import sys

from aidllvm import TARGETS
from check import compile_with_proofs
from diagnostics import diagnostic
from postcheck import group_claims
from proof_profile import Session
from sumsq import require_sumsq
from syntax import AidError, normalize_source


class ProofSession:
    """One bounded, in-memory cache for a fixed choice of compilation options."""

    def __init__(self, target='aarch64', *, group_size=1, capacity=16 << 20, sums=()):
        if target not in TARGETS or type(group_size) is not int or not 1 <= group_size <= 8:
            raise ValueError('invalid proof target or group size')
        if not isinstance(sums, (tuple, list)) or not all(isinstance(s, str) and s for s in sums):
            raise ValueError('expected a sequence of function names')
        self._options = target, group_size, tuple(sums)
        self._proofs = Session(capacity=capacity)

    def clear(self):
        self._proofs.clear()

    def verify(self, source: str):
        """Return a fresh verified module and the per-procedure costs of this revision."""
        if type(source) is not str:
            raise ValueError('expected an AID source string')
        target, size, sums = self._options
        with self._proofs.revision() as session, group_claims(size):
            module, proofs = compile_with_proofs(source, target)
            laws = require_sumsq(module, sums)
            # The CFG verifier also checks the candidate after a guard
            # contraction. Count all passes, even if only one was reused.
            rows = {
                p.procedure: dict(
                    procedure=module.source_name(p.procedure),
                    conditions=p.conditions,
                    queries=0,
                    smt_bytes=0,
                    passes=0,
                    reused_queries=0,
                )
                for p in proofs
            }
            for record in session.records:
                row = rows.get(record['procedure'])
                if row is None or row['conditions'] != record['claims']:
                    raise ValueError('inconsistent proof session')
                row['passes'] += 1
                row['smt_bytes'] += record['query_bytes']
                row['queries'] += record['query_count']
                if record['reused']:
                    row['reused_queries'] += record['query_count']
            for row in rows.values():
                if row['passes'] == 0 or row['queries'] == 0:
                    raise ValueError('missing proof session pass')
                row['reused'] = row['reused_queries'] == row['queries']
            return module, dict(
                target=target,
                group_size=size,
                procedures=list(rows.values()),
                sumsq=list(laws),
                solver_queries=sum(r['queries'] - r['reused_queries'] for r in rows.values()),
                reused_queries=sum(r['reused_queries'] for r in rows.values()),
            )


def frames(stream):
    """Emit on NUL without waiting for EOF. A final unterminated source is accepted."""
    value = bytearray()
    read = getattr(stream, 'read1', stream.read)
    while chunk := read(65536):
        pieces = chunk.split(b'\0')
        value.extend(pieces[0])
        for piece in pieces[1:]:
            yield bytes(value)
            value = bytearray(piece)
    if value:
        yield bytes(value)


def request(session, path, modules, data):
    paths = [*modules, path]
    try:
        # Modules are dependencies, not separate revisions. Reread them even
        # on a repeated main program or after an earlier failed revision.
        texts = [normalize_source(p.read_bytes().decode('utf-8')) for p in modules]
        raw = path.read_bytes() if data is None else data
        texts.append(normalize_source(raw.decode('utf-8')))
        source = '\n'.join(texts)
        _, result = session.verify(source)
        return dict(ok=True, **result)
    except AidError as ex:
        locations = None
        if modules:
            locations = [
                (str(p), i + 1) for p, t in zip(paths, texts, strict=True) for i in range(t.count('\n') + 1)
            ]
        return dict(ok=False, error=json.loads(diagnostic(path, source, ex, 'json', locations)))
    except (OSError, ValueError, RuntimeError) as exc:
        return dict(ok=False, error=dict(message=str(exc)))


def main(argv):
    parser = argparse.ArgumentParser(prog='aid prove', description=__doc__, allow_abbrev=False)
    parser.add_argument('--incremental', action='store_true', required=True)
    parser.add_argument(
        'source', type=Path, nargs='+', help='ordered snapshots, or - for NUL-separated UTF-8'
    )
    parser.add_argument('--module', type=Path, action='append', default=[])
    parser.add_argument('--target', choices=TARGETS, default='aarch64')
    parser.add_argument('--group-claims', type=int, choices=range(1, 9), default=1)
    parser.add_argument('--require-sumsq', action='append', default=[])
    parser.add_argument(
        '--cache-bytes', type=int, default=16 << 20, help='key byte budget, 0 disables reuse'
    )
    args = parser.parse_intermixed_args(argv)
    if argv.count('--incremental') != 1:
        parser.error('specify --incremental once')
    stdin = Path('-')
    if (stdin in args.source and len(args.source) != 1) or stdin in args.module:
        parser.error('use - as the sole source and name each module explicitly')
    if args.cache_bytes < 0:
        parser.error('--cache-bytes must be nonnegative')
    if not all(args.require_sumsq):
        parser.error('expected a name after --require-sumsq')
    session = ProofSession(
        args.target, group_size=args.group_claims, capacity=args.cache_bytes, sums=args.require_sumsq
    )
    items = (
        ((stdin, value) for value in frames(sys.stdin.buffer))
        if args.source == [stdin]
        else ((p, None) for p in args.source)
    )
    failed = False
    n = 0
    try:
        for n, (path, raw) in enumerate(items, 1):
            result = request(session, path, args.module, raw)
            failed |= not result['ok']
            row = dict(format='aid.incremental', version=1, request=n, **result)
            print(json.dumps(row, separators=(',', ':'), allow_nan=False), flush=True)
    except OSError as exc:
        print(exc, file=sys.stderr)
        return 1
    if not n:
        print('empty revision stream', file=sys.stderr)
        return 1
    return int(failed)
