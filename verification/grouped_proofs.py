#!/usr/bin/env python3
"""Compare grouped proof schedules, failure localization and UNKNOWN transcripts."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]

from aidllvm import emit_bundle
from check import compile_with_proofs
from objectinfo import require
from postcheck import group_claims
import solver_bridge
from syntax import AidError
from test_claim_strategy import EVENT, chain, failures, leading_call, plans, replay_failure, spread
from test_proof_groups import assertions, family, helper, negative_cases
from test_symbolic_witness import AMBIGUOUS
from test_nan_contract import MOVE
import unknown_profile
from verification.frontend import OUT

ORDER = """proc watch(a:signal<u32>,b:signal<u32>)->u32 uses[acquire(a),acquire(b)] ensures [
    all i in 0..8 { reads(a)==1 && reads(b)==1 && i<8 },
    before(a,0,b,0),
    all i in 1..8 { reads(a)<=i || observed(a,i)==0 }
] { let x=acquire(a); let y=acquire(b); return x^y; }"""


def rust(binary, source, *args, action='raw', code=0, environment=None, width=8):
    result = subprocess.run(
        [binary, action, '-', '--diagnostic-format=json', '--group-claims', str(width), *args],
        input=source.encode(),
        capture_output=True,
        env=environment,
        timeout=60,
    )
    require(result.returncode == code, f'wrong status {result.returncode}: {result.stderr[:240]!r}')
    if code:
        require(not result.stdout, 'output on failure')
        return json.loads(result.stderr)
    require(not result.stderr, 'unexpected Rust stderr')
    return result.stdout


def rejected(binary, src, env):
    with group_claims(8):
        try:
            compile_with_proofs(src)
        except AidError as ex:
            code = ex.code
            where = ex.token.line, ex.token.col
            example = getattr(ex, 'counterexample', None)
        else:
            raise ValueError('invalid program accepted')
    other = rust(binary, src, code=1, environment=env)
    require((other['code'], other['line'], other['column']) == (code, *where), 'inconsistent diagnostic')
    if code in ('E72', 'E76'):
        observed = other['counterexample']
        for field in ('condition', 'family', 'cause', 'callee', 'arguments', 'acquire_order'):
            require(observed.get(field) == example.get(field), f'different first failure in {field}')
        return observed
    require(code == 'E75', 'unexpected diagnostic')
    return None


def parity(binary, env):
    for text, number, undefined in negative_cases():
        c = rejected(binary, text, env)
        require(
            c['condition'] == number and c['family'] == dict(index=number + 3, binder='i'),
            'wrong failed member',
        )
        x = int(c['inputs']['x'])
        require(
            c['cause'] == ('undefined' if undefined else 'false')
            and int(c['result']) == x
            and (not undefined or x == 2**32 - 1),
            'invalid witness words',
        )
    c = rejected(binary, helper(7), env)
    require(c['condition'] == 2 and c['arguments'] == {'x': '6'}, 'lost call requirement')
    rejected(binary, helper(6).replace('x!=6', 'x>9'), env)
    c = rejected(
        binary,
        ORDER.replace('let x=acquire(a); let y=acquire(b);', 'let y=acquire(b); let x=acquire(a);'),
        env,
    )
    require(c['condition'] == 9 and c['acquire_order'] == ['b', 'a'], 'lost acquisition order')
    absent = ORDER.replace('reads(a)<=i || observed', 'reads(a)<i || observed')
    c = rejected(binary, absent, env)
    require(
        c['condition'] == 10 and c['cause'] == 'undefined' and c['family']['index'] == 1,
        'missing history accepted',
    )
    source = family()
    wanted = rust(binary, source, action='prove', environment=env)
    meta = json.loads(wanted)[0]
    require(
        (meta['conditions'], meta['group_size'], meta['solver_queries']) == (17, 8, 3), 'wrong proof shape'
    )
    with group_claims(8):
        _, (p,) = compile_with_proofs(source)
    raw = rust(binary, source, '--format', 'smt2', action='prove', environment=env).decode()
    require(assertions(raw) == assertions(p.query), 'different grouped selectors')
    trial = subprocess.run(
        ['z3', '-in', '-smt2'], input=raw.encode(), capture_output=True, timeout=60, check=True
    )
    require(trial.stdout.split() == [b'unsat'] * 3 and not trial.stderr, 'exported proof did not replay')
    for w in (32, 64):
        copy = f'use f{w} as Real;\n' + MOVE
        with group_claims(8):
            _, (_, proof) = compile_with_proofs(copy)
        raw = rust(binary, copy, '--proc', 'apply', '--format', 'smt2', action='prove', environment=env)
        expected = '(assert (or ' + ' '.join(f'(not claim{i})' for i in range(8)) + '))'
        require(
            proof.query.splitlines()[-3] == raw.decode().splitlines()[-3] == expected, 'wrong member group'
        )
        require(proof.query.splitlines()[-2] == raw.decode().splitlines()[-2], 'different member strategy')
        for data in (proof.query.encode(), raw):
            result = subprocess.run(
                ['z3', '-in', '-smt2'], input=data, capture_output=True, timeout=30, check=True
            )
            require(result.stdout.split() == [b'unsat'] and not result.stderr, 'inconclusive FP family')
        for i in (0, 3, 7):
            broken = copy.replace(
                'return move_plane(&a,&mut b);', f'let ok=move_plane(&a,&mut b);b[{i}]=3.0;return ok;'
            )
            c = rejected(binary, broken, env)
            require(c['condition'] == i + 1 and c['family']['index'] == i, 'wrong FP position')
    print(
        f'PASS {binary.parent.name} {"embedded" if env else "native"}: two FP prefix groups, six rejected stores'
    )
    print(
        f'PASS {binary.parent.name} {"embedded" if env else "native"}: 18 exact failures, E76, history and ordered selectors',
        flush=True,
    )


def strategies(binary, env):
    results = {}
    for width in (1, 5, 6, 8):
        with group_claims(width):
            for source, count, command in plans(width):
                _, (proof,) = compile_with_proofs(source)
                raw = rust(
                    binary,
                    source,
                    '--proc',
                    'f',
                    '--format',
                    'smt2',
                    action='prove',
                    environment=env,
                    width=width,
                ).decode('ascii')
                prefix = raw.partition('(push 1)')[0]
                require(results.setdefault(source, prefix) == prefix, 'different Rust definitions')
                require(assertions(raw) == assertions(proof.query), 'different selectors')
                for script in (raw, proof.query):
                    commands = [s for s in script.splitlines() if s.startswith('(check-sat')]
                    require(commands == [command] * ((count + width - 1) // width), 'unexpected plan')
                    require('(set-option :timeout 5000)' in script, 'different request budget')
            for src, number, cause in failures():
                error = rust(binary, src, code=1, environment=env, width=width)
                witness = error.get('counterexample', {})
                require(
                    error['code'] == 'E72'
                    and witness.get('condition') == number
                    and witness.get('cause') == cause,
                    'wrong failing member',
                )
                replay_failure(src, witness)
    print(
        f'PASS {binary.parent.name} {"adapter" if env else "CLI"}: 16 plans and 20 exact failures',
        flush=True,
    )


def symbolic_witnesses(binary, env):
    examples = []
    for width in range(1, 9):
        error = rust(binary, AMBIGUOUS, environment=env, code=1, width=width)
        require(error['code'] == 'E72', 'symbolic violation disappeared')
        witness = error['counterexample']
        require(
            witness['condition'] == 3
            and witness['cause'] == 'false'
            and witness['family']['binder'] == 'j'
            and 1 <= witness['family']['index'] < 8,
            'incorrect symbolic member',
        )
        examples.append(witness)
    require(all(row == examples[0] for row in examples), 'grouping changed the isolated witness')
    print(
        f'PASS {binary.parent.name} {"adapter" if env else "CLI"}: symbolic member stable at widths 1..8',
        flush=True,
    )


def unconfirmed_member(binary, folder):
    # Forward every request except the isolated model lookup to the real adapter.
    runner = folder / 'python3'
    attempts = folder / 'model-attempts'
    runner.write_text(f"""#!{sys.executable}
import os,subprocess,sys
data=sys.stdin.buffer.read()
task=data.splitlines()[0]
with open({str(attempts)!r},'ab') as log: log.write(task+b'\\n')
if task==b'replay 2':
 print(os.environ['AID_TEST_MODEL'])
else:
 sys.exit(subprocess.run([{sys.executable!r}, *sys.argv[1:]],input=data).returncode)
""")
    runner.chmod(0o700)
    for mode in ('unknown 2 timeout', 'unsat', 'infeasible', 'sat 2'):
        dump = folder / f'{binary.parent.name}-{mode}.smt2'
        out = folder / 'unexpected.ll'
        attempts.write_text('')
        env = dict(os.environ, PATH=str(folder), AID_TEST_MODEL=mode)
        error = rust(binary, AMBIGUOUS, '--dump-unknown', dump, '-o', out, code=1, environment=env)
        require(
            error['code'] == 'E74' and 'counterexample' not in error and not out.exists(),
            'unconfirmed symbolic member used as proof or counterexample',
        )
        require(
            attempts.read_text().splitlines() == ['group 8 0 3', '3', 'replay 2'],
            'unexpected solver attempts during member diagnosis',
        )
        if mode.startswith('unknown'):
            info = error['proof']
            require(
                info['refinement'] and info['query'] == 1 and info['condition'] == 3,
                'wrong symbolic witness diagnostic',
            )
            _, _, _, members = unknown_profile.context(dump.read_bytes())
            require(members == [2], 'exported the wrong symbolic witness request')
        else:
            require(not dump.exists(), 'spurious UNKNOWN dump')
    print(f'PASS {binary.parent.name}: unconfirmed symbolic members stop with E74', flush=True)


def unknown(binary, folder):
    # This local test double changes only the requested status. Real Z3
    # supplies the SAT response for the failing group.
    exe = folder / 'z3'
    entry = shutil.which('z3')
    require(entry, 'z3 required')
    source = f"""#!{sys.executable}
import os,subprocess,sys
data=sys.stdin.buffer.read()
with open({str(folder / 'attempts')!r},"ab") as out:out.write(b"attempt\\n")
mode=os.environ['AID_TEST_RESULT']
if mode=="leading":
 if b"(define-fun claim7 " in data:print("unknown")
 else:sys.exit(subprocess.run([{entry!r},"-in","-smt2"],input=data).returncode)
elif mode=="group":
 print("unsat unknown")
elif b"(and claim" in data:
 sys.exit(subprocess.run([{entry!r},"-in","-smt2"],input=data).returncode)
elif mode=="refine":
 print("unsat unknown")
elif mode=="contradiction":
 print(" ".join(["unsat"]*8))
else:sys.exit(1)
"""
    exe.write_text(source)
    exe.chmod(0o700)
    for mode in ('group', 'refine', 'contradiction'):
        log = folder / 'attempts'
        log.write_text('')
        dump = folder / f'{binary.parent.name}-{mode}.smt2'
        out = folder / 'bad.ll'
        env = dict(os.environ, PATH=str(folder), AID_TEST_RESULT=mode)
        text = family(bad=(11,))
        error = rust(binary, text, '--dump-unknown', dump, '-o', out, code=1, environment=env)
        require(
            error['code'] == 'E74' and 'counterexample' not in error and not out.exists(),
            'inconclusive group yielded a witness or artifact',
        )
        if mode == 'contradiction':
            require(
                not dump.exists() and 'not confirmed' in error['message'],
                'spurious proof after disagreement',
            )
            continue
        require('proof' in error, f'{mode}: no position for UNKNOWN {error["message"]}')
        detail = error['proof']
        report = dump.read_text('ascii')
        require(
            detail['query'] == 2
            and report.count('(check-sat') == 2
            and '(get-value' not in report
            and '(set-option :timeout 5000)' in report
            and not dump.stat().st_mode & 0o077,
            'wrong diagnostic prefix',
        )
        if mode == 'group':
            require(len(log.read_text().splitlines()) == 1, 'unknown was retried')
            require(
                detail['phase'] == 'ensures_group'
                and detail['first_condition'] == 9
                and detail['last_condition'] == 16
                and 'condition' not in detail,
                'incorrect group position',
            )
            require(
                assertions(report)[1]
                == '(assert (not (and claim8 claim9 claim10 claim11 claim12 claim13 claim14 claim15)))',
                'unknown dumped a singleton',
            )
        else:
            require(len(log.read_text().splitlines()) == 2, 'requested a group model or retried UNKNOWN')
            require(
                detail['refinement'] and detail['condition'] == 10 and detail['family']['index'] == 13,
                'wrong refinement position',
            )
            require(
                assertions(report) == ['(assert (not claim8))', '(assert (not claim9))'],
                'wrong refinement context',
            )
    for mode, text, command, phase, claim in (
        ('group', chain(True), solver_bridge.SPLIT_CHECK, 'ensures_group', 9),
        ('refine', chain(True), solver_bridge.CHAIN_CHECK, 'ensures', 10),
        ('leading', leading_call(), solver_bridge.SPLIT_CHECK, 'call', 1),
    ):
        log.write_text('')
        dump = folder / f'{binary.parent.name}-plan-{mode}.smt2'
        env = dict(os.environ, PATH=str(folder), AID_TEST_RESULT=mode)
        err = rust(binary, text, '--dump-unknown', dump, '-o', out, code=1, environment=env)
        require(err['code'] == 'E74' and not out.exists() and 'counterexample' not in err, 'unsafe UNKNOWN')
        info = err['proof']
        require(
            (info['phase'], info['strategy'], info['claim']) == (phase, command, claim),
            'wrong plan position',
        )
        _, _, saved, _ = unknown_profile.context(dump.read_bytes())
        require(
            saved == command and dump.read_text().count(command) == info['query'], 'different plan in dump'
        )
        require(
            len(log.read_text().splitlines()) == (1 if mode == 'group' else 2),
            'unexpected solver invocation',
        )
    print(
        f'PASS {binary.parent.name}: terminal group UNKNOWN, refinement UNKNOWN, contradictory responses',
        flush=True,
    )


def objects():
    pairs = 0
    for target in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
        for src in (
            family(),
            helper(6),
            spread(),
            spread(False),
            chain(),
            *([ORDER, EVENT] if target != 'wasm32' else []),
        ):
            with group_claims(8):
                selected, proofs = compile_with_proofs(src, target)
                after = selected.ir
            old, reference = compile_with_proofs(src, target)
            before = old.ir
            require(before == after, 'grouping affected Python IR')
            for size in (1, 8):
                raw = rust(OUT / 'release/aidc-rs', src, '--target', target, width=size).decode()
                require(raw == after, 'different Rust lowering')
            for a, b in zip(proofs, reference, strict=True):
                require(
                    a.conditions == b.conditions
                    and a.query.split('(push 1)')[0] == b.query.split('(push 1)')[0],
                    'changed obligations',
                )
            for opt in range(4):
                require(
                    emit_bundle(before, target, opt) == emit_bundle(after, target, opt),
                    'changed machine code',
                )
                pairs += 1
    print(f'PASS {pairs} identical O0-O3 IR, assembly and object triples', flush=True)


def full_corpus():
    from verification.rust_frontend import Corpus
    from verification.system_contracts import cases

    baseline, grouped = Corpus(), Corpus()
    errors = 0
    for number, (source, expected) in enumerate(cases(), 1):
        failures = []
        for size, corpus in ((1, baseline), (8, grouped)):
            with group_claims(size):
                try:
                    corpus.record(source)
                except AidError as ex:
                    require(ex.code == expected, f'expected {expected}, got {ex}')
                    c = getattr(ex, 'counterexample', None)
                    if c is not None:
                        failures.append((c['condition'], c.get('family')))
                else:
                    require(expected == 'OK', f'missing {expected}')
        require(baseline.cases[-1] == grouped.cases[-1], 'grouping changed IR or a source location')
        if failures:
            require(
                len(failures) == 2 and failures[0] == failures[1],
                f'case {number}: first failure changed {failures}',
            )
            errors += 1
    print(
        f'PASS Python separate vs grouped: {len(grouped.cases)} cases, {errors} unchanged violation locations',
        flush=True,
    )
    for profile in ('release', 'debug'):
        grouped.compare(OUT / profile / 'examples/check_corpus', group_size=8, batch_size=256)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', action='store_true', help='also compare the complete system corpus')
    args = parser.parse_args()
    with TemporaryDirectory() as work:
        root = Path(work)
        fallback = root / 'fallback'
        fallback.mkdir()
        (fallback / 'python3').symlink_to(sys.executable)
        for profile in ('release', 'debug'):
            binary = OUT / profile / 'aidc-rs'
            parity(binary, None)
            parity(binary, dict(os.environ, PATH=str(fallback)))
            strategies(binary, None)
            strategies(binary, dict(os.environ, PATH=str(fallback)))
            symbolic_witnesses(binary, None)
            symbolic_witnesses(binary, dict(os.environ, PATH=str(fallback)))
            with TemporaryDirectory() as isolated:
                unconfirmed_member(binary, Path(isolated))
            unknown(binary, root)
        objects()
    if args.corpus:
        full_corpus()


if __name__ == '__main__':
    main()
