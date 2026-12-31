"""Opt-in semantic mutation analysis. Never used by a normal check or build."""

from __future__ import annotations

import argparse
from collections import Counter
from copy import deepcopy
from dataclasses import dataclass
from itertools import islice
import json
from math import ceil
from pathlib import Path
from statistics import median
import subprocess
import sys
import time

from aidllvm import TARGETS
from check import compile_source, compile_with_proofs
from diagnostics import diagnostic
from mutation_model import Inconclusive, arguments, compare, confirm_violation, paired, replay_rejection
from mutation_sites import Body, Candidate, EXTRA_OPERATORS, OPERATORS, digest
import solver_bridge
from syntax import AidError
from tool_reports import parse, same

ROOT = Path(__file__).resolve().parent
RUST = ROOT / 'target/release/aidc-rs'
CLASSES = ('static_rejected', 'contract_rejected', 'different', 'equivalent', 'UNKNOWN')
MAX_SITES = 4096


@dataclass
class Job:
    label: str
    change: Candidate
    args: list | None = None


def jobs(body, plan, operators):
    generated = list(islice(body.generate(operators), MAX_SITES + 1))
    overflow = len(generated) > MAX_SITES
    if plan is None:
        return [Job(f'M{i:04}', change) for i, change in enumerate(generated[:MAX_SITES], 1)], overflow
    if overflow:
        raise Inconclusive('too many generated mutations to resolve a plan')
    if plan.get('format') != 'aid.mutation-plan' or plan.get('version') != 1:
        raise ValueError('unsupported mutation plan')
    selected = []
    names = set()
    for spec in plan['cases']:
        label = spec['id']
        if not isinstance(label, str) or not label or label in names:
            raise ValueError('missing or duplicate mutation id')
        names.add(label)
        before, after = spec['change']
        text = body.text[body.start : body.end]
        if not before or text.count(before) != spec.get('occurrences', 1):
            raise ValueError(f'{label}: expected body occurrence count changed')
        wanted = body.text[: body.start] + text.replace(before, after) + body.text[body.end :]
        matches = [
            change
            for change in generated
            if change.operator == spec['operator'] and body.apply(change) == wanted
        ]
        if len(matches) != 1:
            raise ValueError(f'{label}: plan must select exactly one generated body change')
        args = deepcopy(spec.get('args', plan.get('args')))
        for key, words in spec.get('reads', {}).items():
            if args is None or key not in body.signals:
                raise ValueError(f'{label}: expected an argument list and a signal')
            index = list(body.params).index(key)
            index -= sum(len(g.layout.fields) - 1 for g in body.proc.workspaces if g.first < index)
            args[index] = {'reads': words}
        selected.append(Job(label, matches[0], args))
    return selected, False


def rust_result(src, target):
    r = subprocess.run(
        [RUST, 'raw', '-', '--target', target, '--diagnostic-format=json'],
        input=src.encode(),
        capture_output=True,
        timeout=60,
    )
    if r.returncode == 0 and not r.stderr:
        return {'status': 'accepted', 'ir_sha256': digest(r.stdout.decode())}
    if r.returncode == 1 and not r.stdout:
        d = json.loads(r.stderr)
        return {
            'status': 'rejected',
            **{k: d[k] for k in ('code', 'line', 'column', 'message')},
            **({'counterexample': d['counterexample']} if 'counterexample' in d else {}),
        }
    raise Inconclusive(f'Rust CLI failed with exit {r.returncode}')


def checked(source, target, rust):
    module = err = None
    try:
        module, proofs = compile_with_proofs(source, target)
    except AidError as ex:
        err = ex
        d = json.loads(diagnostic(Path('source.aid'), source, ex, 'json'))
        data = {'status': 'rejected', **{k: d[k] for k in ('code', 'line', 'column', 'message')}}
        if 'counterexample' in d:
            data['counterexample'] = d['counterexample']
    else:
        data = dict(
            status='accepted',
            proof_bytes=sum(len(p.query.encode('ascii')) for p in proofs),
            queries=sum(p.query.count('(check-sat') for p in proofs),
        )
        if rust:
            data['ir_sha256'] = digest(module.ir)
    compilers = {'python': data}
    if rust:
        other = rust_result(source, target)
        compilers['rust'] = other
        if any(data.get(k) != other.get(k) for k in ('status', 'code', 'line', 'column', 'ir_sha256')):
            raise Inconclusive(
                f'front ends disagree: Python {data["status"]} {data.get("code")}, Rust {other["status"]} {other.get("code")}'
            )
    return module, err, compilers


def rejected_fixture(body, changed, error):
    # No rejected module is returned or emitted. The interpreter receives
    # only an independently rechecked, contract-free test fixture.
    if error.code == 'E72':
        return compile_source(body.interpreted_source(changed), body.module.target)
    return None


def rejection(body, changed, name, error, compilers, right, *, recorded=None):
    left = body.module
    code = error.code
    # A failed invariant may use an abstract head that a concrete execution
    # cannot reach. Do not count it as a static error or a reproduced trace.
    if code in ('E74', 'E88', 'E90'):
        return dict(classification='UNKNOWN', reason=error.message)
    if code not in ('E72', 'E76'):
        return dict(classification='static_rejected')
    evidence = {}
    current = {}
    for lang, info in compilers.items():
        ex = AidError(error.token, error.code, error.message, error.notes)
        ex.counterexample = info['counterexample']
        if code == 'E72':
            pair = replay_rejection(left, right, name, ex.counterexample)
            args = pair['input']
        else:
            c = ex.counterexample
            args = arguments(left.exports[name], c['inputs'], c.get('observations', {}))
            pair = dict(
                input=args,
                failed_call=c['callee'],
                arguments=c['arguments'],
                acquire_order=c.get('acquire_order', []),
            )
        prior = recorded[lang]['recheck'] if recorded is not None else None
        stamp = confirm_violation(changed, left, name, ex, args, archived=prior)
        if prior is not None and prior != stamp:
            current[lang] = stamp
        pair['recheck'] = prior if prior is not None else stamp
        evidence[lang] = pair
    result = dict(classification='contract_rejected', counterexamples=evidence)
    if current:
        result['current_rechecks'] = current
    return result


def describe_job(body, job, changed):
    item = dict(
        id=job.label,
        operator=job.change.operator,
        edits=body.describe(job.change),
        mutant_sha256=digest(changed),
    )
    if job.change.site is not None:
        item['site'] = job.change.site
    return item


def evaluate(body, job, name, *, rust, timeout):
    changed = body.apply(job.change)
    item = describe_job(body, job, changed)
    start = time.monotonic_ns()
    try:
        mutant, error, tools = checked(changed, body.module.target, rust)
        item['frontends'] = tools
        if error is not None:
            right = rejected_fixture(body, changed, error)
            item.update(rejection(body, changed, name, error, tools, right))
        else:
            baseline = body.module
            right = mutant
            result, pair, proof = compare(baseline, mutant, name, timeout)
            item.update(classification=result, relation=proof)
            if job.args is not None:
                seed = paired(baseline, mutant, name, job.args)
                if seed['changed']:
                    if result == 'equivalent':
                        raise Inconclusive('the concrete test contradicts the relational query')
                    if result == 'different':
                        pair = seed
                if seed is not pair:
                    item['example'] = seed
            if pair is not None:
                item['witness'] = pair
            if result == 'UNKNOWN':
                item['reason'] = proof['reason']
        if job.change.operator == 'priority' and right is not None and item['classification'] != 'UNKNOWN':
            from mutation_priority import conflicts

            rows = conflicts(body.module, right, name, job.change.site, timeout)
            item['conflicts'] = rows
            for row in rows:
                if row['status'] != 'reachable':
                    continue
                example = row['witness']
                if example['changed'] and item['classification'] == 'equivalent':
                    raise Inconclusive('priority witness contradicts the relational query')
                if item['classification'] == 'different' and 'result' in example['changed']:
                    if job.args is None:
                        item['witness'] = example
                    break
    except (
        ValueError,
        RuntimeError,
        AssertionError,
        solver_bridge.SolverError,
        subprocess.TimeoutExpired,
        RecursionError,
    ) as ex:
        item.update(classification='UNKNOWN', reason=str(ex))
    item['elapsed_ns'] = time.monotonic_ns() - start
    return item


def analyze(
    source,
    *,
    proc=None,
    plan=None,
    operators=OPERATORS,
    target='aarch64',
    rust=False,
    max_mutants=128,
    budget_ms=120000,
    timeout=5000,
):
    if not 0 <= max_mutants <= MAX_SITES or not 1 <= timeout <= 5000 or budget_ms < 0:
        raise ValueError('invalid mutation count or time budget')
    if plan is not None and not isinstance(plan, dict):
        raise ValueError('a mutation plan must be a JSON object')
    if rust and not RUST.is_file():
        raise ValueError(
            'build target/release/aidc-rs with cargo build --offline --locked --release --bin aidc-rs'
        )
    module, err, frontends = checked(source, target, rust)
    if err is not None:
        if err.code in ('E74', 'E90'):
            raise Inconclusive(f'UNKNOWN on original source: {err}')
        raise err
    if plan is not None:
        if proc and proc != plan['procedure']:
            raise ValueError('plan is for a different procedure')
        proc = plan['procedure']
    if proc is None:
        if len(module.exports) != 1:
            raise ValueError('select one exported procedure with --proc')
        name = next(iter(module.exports))
    else:
        name = module.resolve(proc)
    if name not in module.exports:
        raise ValueError('only exported procedures can be mutated')
    body = Body(source, module, name)
    started = time.monotonic_ns()
    deadline = started + budget_ms * 1_000_000
    selection, truncated = jobs(body, plan, operators)
    results = []
    for i, job in enumerate(selection):
        if i >= max_mutants or time.monotonic_ns() >= deadline:
            results.append(
                dict(
                    **describe_job(body, job, body.apply(job.change)),
                    classification='UNKNOWN',
                    reason='mutation count budget' if i >= max_mutants else 'analysis time budget',
                )
            )
            continue
        item = evaluate(body, job, name, rust=rust, timeout=timeout)
        if time.monotonic_ns() >= deadline:
            item.update(classification='UNKNOWN', reason='analysis time budget')
        results.append(item)
    counts = Counter(r['classification'] for r in results)
    complete = bool(results) and not truncated and not counts['UNKNOWN']
    timings = sorted(r['elapsed_ns'] for r in results if 'elapsed_ns' in r)
    sample = dict(measured=len(timings))
    if timings:
        sample.update(median_ms=median(timings) / 1e6, p95_ms=timings[ceil(0.95 * len(timings)) - 1] / 1e6)
    return dict(
        format='aid.mutations',
        version=1,
        source=source,
        source_sha256=digest(source),
        procedure=module.source_name(name),
        model='shared input words and per-signal histories, ordered memory events, final cells and dispositions',
        header_sha256=digest(source[: body.start]),
        target=target,
        frontends=frontends,
        options=dict(
            operators=list(operators),
            max_mutants=max_mutants,
            budget_ms=budget_ms,
            comparison_timeout_ms=timeout,
        ),
        truncated=truncated,
        status='complete' if complete else 'UNKNOWN',
        reason=(
            'no selected mutations'
            if not selection
            else 'generation limit'
            if truncated
            else 'unresolved mutations'
            if not complete
            else None
        ),
        timings=sample,
        counts={name: counts[name] for name in CLASSES},
        elapsed_ns=time.monotonic_ns() - started,
        mutations=results,
    )


def replay(report, case, rust=False, *, shrink_budget=None):
    if (
        type(report) is not dict
        or report.get('format') != 'aid.mutations'
        or type(report.get('version')) is not int
        or report['version'] != 1
    ):
        raise ValueError('invalid mutation report')
    src = report['source']
    if digest(src) != report['source_sha256']:
        raise ValueError('source checksum mismatch')
    matches = [m for m in report['mutations'] if m['id'] == case]
    if len(matches) != 1:
        raise ValueError('expected one matching mutation id')
    item = matches[0]
    if item['classification'] == 'UNKNOWN':
        raise Inconclusive('UNKNOWN has no verified conclusion to replay')
    left, original_error, _ = checked(src, report['target'], rust)
    if original_error is not None:
        raise ValueError('the original source no longer passes verification')
    name = left.resolve(report['procedure'])
    body = Body(src, left, name)
    if digest(src[: body.start]) != report['header_sha256']:
        raise ValueError('procedure header checksum mismatch')
    candidates = [
        c
        for c in islice(body.generate(report['options']['operators']), MAX_SITES)
        if c.operator == item['operator'] and body.describe(c) == item['edits']
    ]
    if len(candidates) != 1:
        raise ValueError('mutation outside the regenerated candidate set')
    candidate = candidates[0]
    if json.dumps(candidate.site, sort_keys=True) != json.dumps(item.get('site'), sort_keys=True):
        raise ValueError('mutation site changed')
    changed = body.apply(candidate)
    if digest(changed) != item['mutant_sha256']:
        raise ValueError('mutant checksum mismatch')
    result = {'case': case, 'classification': item['classification']}
    if candidate.site is not None:
        result['site'] = candidate.site
    mutant, error, tools = checked(changed, report['target'], rust)
    right = mutant
    if error is not None:
        if (error.code, error.token.line, error.token.col) != tuple(
            item['frontends']['python'][k] for k in ('code', 'line', 'column')
        ):
            raise ValueError('diagnostic changed')
        # Recheck the recorded words, even if a fresh solver picked a
        # different witness among several valid counterexamples.
        if error.code in ('E72', 'E76'):
            if not item['frontends'].get('python'):
                raise ValueError('missing primary diagnostic')
            for entry in item['frontends'].values():
                if entry['counterexample']['condition'] != error.counterexample['condition']:
                    raise ValueError('failed condition changed')
        right = rejected_fixture(body, changed, error)
        evidence = rejection(
            body, changed, name, error, item['frontends'], right, recorded=item.get('counterexamples')
        )
        if evidence['classification'] != item['classification'] or not same(
            evidence.get('counterexamples'), item.get('counterexamples')
        ):
            raise ValueError('rejection did not replay')
        result.update(evidence)
    elif item['classification'] == 'different':
        pair = paired(left, mutant, name, item['witness']['input'])
        if not same(pair, item['witness']) or not pair['changed']:
            raise ValueError('behavioral witness changed')
        result['witness'] = pair
    elif item['classification'] == 'equivalent':
        decision, _, meta = compare(left, mutant, name, report['options']['comparison_timeout_ms'])
        if decision != 'equivalent' or meta != item['relation']:
            raise Inconclusive('equivalence did not replay')
        result['relation'] = meta
    else:
        raise ValueError('incompatible original and replay outcome')
    if 'example' in item and not same(
        paired(left, mutant, name, item['example']['input']), item['example']
    ):
        raise ValueError('additional example changed')
    if candidate.operator == 'priority' and right is not None:
        from mutation_priority import conflicts

        if not isinstance(item.get('conflicts'), list):
            raise ValueError('missing priority conflicts')
        result['conflicts'] = conflicts(
            left,
            right,
            name,
            candidate.site,
            report['options']['comparison_timeout_ms'],
            recorded=item['conflicts'],
        )
    elif 'conflicts' in item:
        raise ValueError('unexpected priority evidence')
    result['verified'] = True
    result['checked_frontends'] = list(tools)
    if shrink_budget is not None:
        from case_replay import reduce_mutation

        reduced = reduce_mutation(item, left, right, name, changed, error, shrink_budget)
        result['reduction'] = reduced
        if reduced['search']['status'] == 'unknown':
            result['status'] = 'UNKNOWN'
    return result


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__, prog=f'aidc.py {argv[0]}')
    parser.add_argument('source', type=Path)
    parser.add_argument(
        '--rust', action='store_true', help='check all variants with the independent Rust CLI too'
    )
    parser.add_argument('-o', '--out', type=Path, help='write a new JSON file instead of stdout')
    if argv[0] == 'verify':
        parser.add_argument('--mutate', action='store_true', required=True)
        parser.add_argument(
            '--summary', action='store_true', help='also print a brief summary when saving -o FILE'
        )
        parser.add_argument('--module', type=Path, action='append', default=[])
        parser.add_argument('--target', choices=TARGETS, default='aarch64')
        parser.add_argument('--proc')
        parser.add_argument('--plan', type=Path)
        parser.add_argument(
            '--operator',
            choices=OPERATORS + EXTRA_OPERATORS,
            action='append',
            help='select one or more operators, priority and store_bit are opt-in',
        )
        parser.add_argument('--max-mutants', type=int, default=128)
        parser.add_argument('--budget-ms', type=int, default=120000)
        parser.add_argument(
            '--timeout-ms', type=int, default=5000, help='QF_BV relation check timeout, 1..5000'
        )
    else:
        parser.add_argument('--case', required=True)
        parser.add_argument(
            '--shrink',
            type=int,
            metavar='N',
            help='reduce a reproduced difference or E72/E76 witness in at most N trials',
        )
    args = parser.parse_args(argv[1:])
    if getattr(args, 'summary', False) and not args.out:
        parser.error('--summary requires -o FILE to keep the complete witnesses')
    try:
        if args.out and (args.out.exists() or args.out.is_symlink()):
            raise ValueError('choose a new report file')
        if argv[0] == 'verify':
            paths = [*args.module, args.source]
            parts = [path.read_text(encoding='utf-8') for path in paths]
            source = '\n'.join(parts)
            plan = json.loads(args.plan.read_text(encoding='utf-8')) if args.plan else None
            report = analyze(
                source,
                proc=args.proc,
                plan=plan,
                operators=args.operator or OPERATORS,
                target=args.target,
                rust=args.rust,
                max_mutants=args.max_mutants,
                budget_ms=args.budget_ms,
                timeout=args.timeout_ms,
            )
            report['files'] = []
            line = 1
            for path, part in zip(paths, parts, strict=True):
                last = line + part.count('\n')
                report['files'].append(
                    dict(name=path.name, first_line=line, last_line=last, sha256=digest(part))
                )
                line = last + 1
        else:
            report = replay(
                parse(args.source.read_bytes()), args.case, args.rust, shrink_budget=args.shrink
            )
        data = json.dumps(report, indent=2, ensure_ascii=False) + '\n'
        if args.out:
            with args.out.open('x', encoding='utf-8') as out:
                out.write(data)
            if getattr(args, 'summary', False):
                counts = ' '.join(f'{key}={value}' for key, value in report['counts'].items())
                print(f'{report["procedure"]} {report["status"]} {counts}')
                for item in report['mutations']:
                    if item['classification'] in ('different', 'UNKNOWN'):
                        start = item['edits'][0]['start']
                        detail = ''
                        if item['operator'] == 'store_bit':
                            site = item['site']
                            start = site['store']
                            path = ','.join(f'{t["binder"]}={t["value"]}' for t in site['iterations'])
                            detail = f' {path} {site["resource"]}[{site["index"]}] bit={site["bit"]}'
                        elif item['operator'] == 'priority':
                            site = item['site']
                            detail = ' order=' + ','.join(map(str, site['order']))
                            if 'witness' in item:
                                w = item['witness']
                                detail += f' result={w["original"]["result"]}->{w["mutant"]["result"]}'
                        print(
                            f'{item["id"]} {item["classification"]} {item["operator"]} '
                            f'{start["line"]}:{start["column"]}{detail}'
                        )
        else:
            sys.stdout.write(data)
        return 2 if report.get('status') == 'UNKNOWN' else 0
    except (
        ValueError,
        RuntimeError,
        OSError,
        KeyError,
        IndexError,
        AssertionError,
        TypeError,
        subprocess.TimeoutExpired,
        solver_bridge.SolverError,
    ) as ex:
        print(f'{args.source}: {ex}', file=sys.stderr)
        return (
            2 if isinstance(ex, (Inconclusive, solver_bridge.SolverError, subprocess.TimeoutExpired)) else 1
        )
