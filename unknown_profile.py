"""Offline profiling of the last failed query of an AID UNKNOWN transcript.

Neither an additional check nor a timing result is an authorization to build.
The ordinary verifier never imports this module.
"""

import argparse
from hashlib import sha256
import json
from math import ceil
import os
from pathlib import Path
import re
from statistics import median
import subprocess
import sys
from time import perf_counter_ns

import solver_bridge as solver

HEADER = '; AID UNKNOWN diagnostic only. This file authorizes no build.'
WHERE = re.compile(
    r'; procedure ([A-Za-z_][A-Za-z0-9_:]*) phase (entry|call|coverage|ensures|ensures_group|invariant_base|invariant_step) '
    r'query ([1-9][0-9]*) timeout_ms ([0-9]+)'
)
FORM = re.compile(r'\((declare-const|define-fun|assert) [A-Za-z0-9_#() .><=!+*/?-]+\)')
CLAIM = re.compile(r'\(define-fun claim(0|[1-9][0-9]*) \(\) Bool .+\)')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def formula(line):
    """The compiler emits one simple top-level form per line, without strings."""
    require(FORM.fullmatch(line), 'expected an AID declaration or assertion')
    depth = 0
    for ch in line[:-1]:
        depth += (ch == '(') - (ch == ')')
        require(depth > 0, 'unexpected continuation of a formula')
    require(depth == 1, 'unbalanced formula')


def context(raw):
    lines = raw.decode('ascii').splitlines()
    require(len(lines) >= 5 and lines[0] == HEADER, 'expected an AID --dump-unknown file')
    where = WHERE.fullmatch(lines[1])
    require(where, 'invalid UNKNOWN location')
    proc, phase, n, budget = where.groups()
    require(
        int(budget) == solver.TIMEOUT_MS and lines[3] == f'(set-option :timeout {solver.TIMEOUT_MS})',
        'changed solver budget',
    )
    require(lines[2] in ('(set-logic QF_BV)', '(set-logic QF_FPBV)'), 'unsupported logic')
    program = lines[2:4]
    entry = None
    claims = set()
    i = 4
    while i < len(lines) and lines[i] != '(push 1)':
        line = lines[i]
        if line in ('(check-sat)', solver.PRODUCT_CHECK):
            require(entry is None and not claims, 'unexpected entry query')
            entry = ('\n'.join(program) + '\n', line)
        elif line.startswith('; aid: '):
            require(line.isprintable(), 'invalid compiler marker')
            program.append(line)
        else:
            formula(line)
            if m := CLAIM.fullmatch(line):
                index = int(m[1])
                require(index not in claims, 'duplicate claim definition')
                claims.add(index)
            program.append(line)
        i += 1
    base = '\n'.join(program) + '\n'
    queries = int(entry is not None)
    if phase == 'entry':
        require(entry is not None and i == len(lines) and int(n) == 1, 'invalid entry prefix')
        base, command = entry
        members = []
    else:
        require(i < len(lines), 'missing failed claim')
        basic = solver.check_command(base)
        allowed = {basic, solver.plan_command(base, 8), '(check-sat)', solver.PRODUCT_CHECK}
        if basic == solver.FLAT_CHECK:
            # Dense scalar joins formerly used contextual simplification.
            allowed.add(solver.CONTEXT_CHECK)
        if base.startswith('(set-logic QF_FPBV)'):
            # Archived failures keep the command used to obtain UNKNOWN.
            allowed.add(solver.FP_CHECK)
            allowed.add(solver.LEGACY_POINT_CHECK)
        shared = solver.shared_premises(base, len(claims))
        command = None
        last = None
        while i < len(lines):
            require(
                i + 4 <= len(lines) and lines[i] == '(push 1)' and lines[i + 3] == '(pop 1)',
                'expected an isolated AID query',
            )
            selection = lines[i + 1]
            ids = [int(k) for k in re.findall(r'claim(\d+)', selection)]
            require(1 <= len(ids) <= 8 and all(k in claims for k in ids), 'unknown or invalid claim group')
            start = ids[0]
            stop = start + len(ids)
            accepted = {'(assert (not ' + solver.selector(start, stop) + '))'}
            if lines[i + 2] == solver.FP_MEMBER_CHECK:
                accepted = {
                    '(assert ' + solver.refutation(start, stop, solver.FP_MEMBER_CHECK, shared) + ')'
                }
            elif shared:
                accepted.add('(assert (not ' + solver.selector(start, stop, shared=True) + '))')
            require(selection in accepted, 'noncanonical claim group')
            require(last is None or start == last, 'discontinuous query prefix')
            last = stop
            require(
                lines[i + 2] in allowed and (command is None or command == lines[i + 2]),
                'unexpected solver command',
            )
            command = lines[i + 2]
            members = ids
            queries += 1
            i += 4
        require(queries == int(n), 'wrong number of original queries')
        require((len(members) > 1) == (phase == 'ensures_group'), 'group disagrees with location')
    location = dict(
        procedure=proc, phase=phase, query=int(n), timeout_ms=int(budget), claims=[x + 1 for x in members]
    )
    return location, base, command, members


def measure(script, repeats):
    raw = script.encode('ascii')
    outcomes = []
    elapsed = []
    for _ in range(repeats):
        start = perf_counter_ns()
        try:
            p = subprocess.run(['z3', '-in', '-smt2'], input=raw, capture_output=True, timeout=12)
        except subprocess.TimeoutExpired:
            outcome = 'process_timeout'
        else:
            require(
                p.returncode == 0 and not p.stderr and p.stdout.strip() in (b'sat', b'unsat', b'unknown'),
                'inconclusive or malformed solver process response',
            )
            outcome = p.stdout.strip().decode('ascii')
        elapsed.append(perf_counter_ns() - start)
        outcomes.append(outcome)
    return dict(
        bytes=len(raw),
        sha256=sha256(raw).hexdigest(),
        responses=outcomes,
        elapsed_ns=elapsed,
        median_ns=median(elapsed),
        p95_ns=sorted(elapsed)[ceil(0.95 * repeats) - 1],
    )


def profile(raw, repeats=1):
    require(type(repeats) is int and 1 <= repeats <= 100, 'expected 1..100 samples')
    location, base, command, members = context(raw)
    reports = []
    if not members:
        reports.append(dict(kind='entry', claims=[], **measure(base + command + '\n', repeats)))
    else:
        selections = ([members] if len(members) > 1 else []) + [[k] for k in members]
        for ids in selections:
            # context() has already validated every line of the transcript.
            # Replay the exact group, including an archived selector.
            assertion = (
                raw.decode('ascii').splitlines()[-3]
                if len(ids) > 1
                else ('(assert (not ' + solver.selector(ids[0], ids[-1] + 1) + '))')
            )
            script = base + f'(push 1)\n{assertion}\n{command}\n(pop 1)\n'
            reports.append(
                dict(
                    kind='group' if len(ids) > 1 else 'claim',
                    claims=[k + 1 for k in ids],
                    **measure(script, repeats),
                )
            )
    return dict(
        format='aid.unknown-profile',
        version=1,
        code='E74',
        status='unknown',
        diagnostic_only=True,
        authorizes_build=False,
        original=location,
        original_bytes=len(raw),
        original_sha256=sha256(raw).hexdigest(),
        solver=subprocess.check_output(['z3', '-version'], text=True, timeout=10).strip(),
        command=command,
        isolated=reports,
    )


def main(argv):
    parser = argparse.ArgumentParser(prog='aidc.py diagnose-unknown', description=__doc__)
    parser.add_argument('dump', type=Path)
    parser.add_argument('--samples', type=int, default=1, help='fresh Z3 processes per isolated check')
    parser.add_argument('-o', '--out', type=Path, help='new JSON file, default stdout')
    args = parser.parse_args(argv)
    try:
        if args.out and (args.out.exists() or args.out.is_symlink()):
            raise ValueError('output already exists')
        data = json.dumps(profile(args.dump.read_bytes(), args.samples), indent=2, allow_nan=False) + '\n'
        if args.out:
            with open(
                args.out, 'x', encoding='ascii', opener=lambda path, flags: os.open(path, flags, 0o600)
            ) as f:
                f.write(data)
        else:
            sys.stdout.write(data)
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        parser.error(str(exc))
    print('E74: original result remains UNKNOWN. Diagnostic only, no build authorized.', file=sys.stderr)
    return 1
