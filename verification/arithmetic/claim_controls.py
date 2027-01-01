"""Replay counterexamples for one body mutation in each pinned timing fixture."""

from argparse import ArgumentParser
import json
from pathlib import Path
import subprocess

from check import compile_source
from mutation_model import replay_rejection
from mutation_sites import Body
from objectinfo import require
from postcheck import group_claims
from syntax import AidError
from verification.arithmetic.claim_cost import sources
from verification.frontend import RUST

EDITS = {
    'catalogue': ('store h[9] = sums[5];', 'store h[9] = sums[4];'),
    'str_advance': ('row.moves = moves;', 'row.moves = row.moves;'),
    'str_reserve': ('return Permit.DispatchFull;', 'return Permit.DispatchFault;'),
    'prepare': ('triplet[0] = u32(Pixel.red(v));', 'triplet[0] = u32(Pixel.green(v));'),
}


def rejection(source, frontend):
    if frontend == 'Python':
        try:
            compile_source(source)
        except AidError as ex:
            require(ex.code == 'E72', f'unexpected {ex.code}')
            return (ex.token.line, ex.token.col), ex.counterexample
        raise ValueError('accepted changed procedure')
    result = subprocess.run(
        [RUST, 'check', '-', '--group-claims', '8', '--diagnostic-format=json'],
        input=source.encode(),
        capture_output=True,
        timeout=180,
    )
    require(result.returncode == 1 and not result.stdout, 'unexpected Rust status')
    error = json.loads(result.stderr)
    require(error['code'] == 'E72', f'unexpected Rust diagnostic {error["code"]}')
    return (error['line'], error['column']), error['counterexample']


def replay_source(text, name):
    if name != 'prepare':
        return text
    # The proof uses the complete, unchanged module boundary. For concrete
    # replay only, expose the internal procedure with its two dependencies.
    prefix, _, _ = text.partition('internal proc commit(')
    require(prefix != text and prefix.count('internal proc prepare(') == 1, 'wrong internal boundary')
    return prefix.replace('internal proc prepare(', 'proc prepare(')


def verify(folder):
    locations = {}
    with group_claims(8):
        for data, case in sources(folder):
            if case['group'] != 8:
                continue
            text = data.decode()
            name, label = case['procedure'], case['frontend']
            old, new = EDITS[name]
            require(text.count(old) == 1, 'ambiguous edit')
            position, witness = rejection(text.replace(old, new), label)
            where = position, witness['condition'], witness['cause']
            require(locations.setdefault(case['source'], where) == where, 'different failure location')
            require(witness['cause'] == 'false', 'expected a false condition')
            source = replay_source(text, name)
            original = compile_source(source)
            body = Body(source, original, name)
            require(source[body.start : body.end].count(old) == 1, 'edit outside procedure body')
            mutant = compile_source(body.interpreted_source(source.replace(old, new)))
            trace = replay_rejection(original, mutant, name, witness)
            require(trace['changed'], 'no behavior change at reported input')
            print(
                f'PASS {case["source"]} {label} E72 condition {witness["condition"]}, '
                f'line {position[0]} column {position[1]}, replayed {trace["changed"]}',
                flush=True,
            )


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    verify(parser.parse_args().folder)
