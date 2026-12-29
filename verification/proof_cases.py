"""Inputs and independent QF_BV replays for the optional external cases."""

from __future__ import annotations

from hashlib import sha256
import subprocess
from time import perf_counter_ns

from check import compile_with_proofs
from objectinfo import require
from syntax import AidError
from verification.frontend import RUST
from verification.system_contracts import replay

TARGET = 'x86_64'


def reader(root, expected_digest):
    manifest = (root / 'SHA256SUMS').read_bytes()
    require(sha256(manifest).hexdigest() == expected_digest, 'unexpected case manifest')
    hashes = {path: h for h, path in (line.split('  ', 1) for line in manifest.decode().splitlines())}

    def read(name, *, binary=False):
        data = (root / name).read_bytes()
        require(sha256(data).hexdigest() == hashes[name], f'modified input: {name}')
        return data if binary else data.decode('utf-8')

    return read


def reject(corpus, text, expected, target=TARGET):
    try:
        corpus.record(text, target)
    except AidError as ex:
        require(ex.code == expected, f'{ex.code} instead of {expected}')
        if expected == 'E72':
            require(ex.counterexample is not None, 'missing witness')
            return ex.counterexample
        return None
    raise ValueError(f'expected {expected}')


def prove(solver, text):
    _, proofs = compile_with_proofs(text, TARGET)
    result = {}
    for p in proofs:
        rust = subprocess.check_output(
            [RUST, 'prove', '-', '--target', TARGET, '--proc', p.procedure, '--format', 'smt2'],
            input=text.encode(),
            timeout=180,
        )
        queries = {'python': p.query.encode('ascii'), 'rust': rust}
        for data in queries.values():
            require(b'(set-logic QF_BV)' in data and b'(set-option :timeout 5000)' in data, 'wrong profile')
            replay(solver, data.decode('ascii'), p.conditions, bool(p.entry_requirements))
        result[p.procedure] = queries
    return result


def split_query(text):
    push = b'(push 1)\n'
    header, *checks = text.split(push)
    require(checks and b'(check-sat' not in header, 'unexpected feasibility query')
    for index, chunk in enumerate(checks):
        require(chunk.startswith(f'(assert (not claim{index}))\n'.encode()), 'claim order')
    return header, [push + part for part in checks]


def timed_replay(lib, header, checks):
    config = lib.Z3_mk_config()
    ctx = lib.Z3_mk_context(config)
    lib.Z3_del_config(config)
    try:
        require(lib.Z3_eval_smtlib2_string(ctx, header) == b'', 'unexpected reply on definitions')
        times = []
        for i, check in enumerate(checks, 1):
            start = perf_counter_ns()
            reply = lib.Z3_eval_smtlib2_string(ctx, check)
            times.append(perf_counter_ns() - start)
            require(reply and reply.strip() == b'unsat', f'claim {i}: {reply!r}')
        return times
    finally:
        lib.Z3_del_context(ctx)
