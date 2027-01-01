"""Generate typed input cases or find, reduce and replay a concrete difference."""

from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import re
import subprocess
import sys

from case_domain import Admission
from flow import Compute
from library.cases import Word, normalize, require, samples, shape, shrink, words
from mutation_model import observable, trace
from tool_reports import parse, public_procedure, publish, same, verify_source


def _domain(d):
    if d is not None:
        return (d.name.s, d.kind, d.width, d.member, d.low, d.high, tuple((t.s, k) for t, k in d.variants))


def _record(record):
    if record:
        return (
            record.name.s,
            record.size,
            record.alignment,
            record.fixed,
            tuple((m.name.s, m.width, m.offset, _domain(m.domain)) for m in record.fields),
        )


def signature(proc):
    return (
        tuple(
            (
                t.s,
                ty.kind,
                ty.mode,
                ty.size,
                ty.width,
                ty.block,
                ty.buffer,
                _domain(ty.domain),
                _record(ty.record),
            )
            for t, ty in proc.params
        ),
        tuple(
            (
                g.name.s,
                g.layout.name.s,
                g.mode,
                g.first,
                g.layout.size,
                g.layout.alignment,
                tuple((f.name.s, f.offset) for f in g.layout.fields),
            )
            for g in proc.workspaces
        ),
        proc.result,
        _domain(proc.returns),
    )


def _entry(module, name):
    return public_procedure(module, name).name.s


def _sites(module, key):
    return Counter(
        op.resource
        for block in module.graphs[key].blocks
        for op in block.instructions
        if isinstance(op, Compute) and op.op == 'acquire'
    )


def _range(value):
    m = re.fullmatch(
        r'([A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*)=(-?[0-9]+)\.\.(-?[0-9]+)', value
    )
    if not m:
        raise argparse.ArgumentTypeError('expected NAME=START..STOP')
    return m[1], (int(m[2]), int(m[3]))


def _leaf(value):
    if type(value) is float:
        if value == 0:
            return value.hex()
        return 'positive' if value > 0 else 'negative'
    if type(value) is int:
        return 'positive' if value > 0 else 'negative' if value < 0 else 'zero'
    if type(value) in (str, bool):
        return value
    return type(value).__name__


def _first(a, b, path):
    if type(a) is dict and type(b) is dict:
        for key in sorted(a.keys() | b.keys()):
            if key not in a or key not in b:
                return dict(path=[*path, key], kind='missing', side='right' if key in a else 'left')
            item = _first(a[key], b[key], [*path, key])
            if item:
                return item
        return None
    if type(a) is list and type(b) is list:
        for i, (x, y) in enumerate(zip(a, b)):
            item = _first(x, y, [*path, i])
            if item:
                return item
        if len(a) != len(b):
            return dict(path=path, kind='length', shorter='left' if len(a) < len(b) else 'right')
        return None
    if type(a) is type(b) and a == b and (type(a) is not float or a.hex() == b.hex()):
        return None
    why = dict(path=path, kind='value', left=_leaf(a), right=_leaf(b))
    if type(a) in (int, float) and type(b) in (int, float):
        why['order'] = 'less' if a < b else 'greater' if a > b else 'same number'
    return why


def difference(left, right, mode):
    keys = ['result']
    if mode != 'result':
        keys.extend(('actions', 'cursors', 'slots', 'receipts', 'objects', 'acquire_order', 'observations'))
    if mode == 'trace':
        keys.append('events')
        left, right = observable(left), observable(right)
    for k in keys:
        item = _first(left.get(k), right.get(k), [k])
        if item:
            if k != 'result':
                item['results'] = [left['result'], right['result']]
            return item
    return None


def _size(obj):
    if type(obj) is dict:
        return sum(_size(v) for v in obj.values())
    if type(obj) is list:
        return sum(_size(v) for v in obj)
    return 1


def evaluate(
    raw,
    proc,
    *,
    reference=None,
    against=None,
    observe='effects',
    seed=0,
    count=None,
    truth_table=False,
    ranges=None,
    args=None,
    max_words=1 << 20,
    max_shrinks=256,
    where=(),
    max_draws=None,
    model=None,
    enabled_only=False,
    trace_report=None,
    session=None,
    session_format=None,
    initial=None,
    watch=(),
    rust=False,
    sums=(),
):
    require(observe in ('result', 'effects', 'trace'), 'unknown observation policy')
    require(type(seed) is int and 0 <= seed < 2**64, 'expected an unsigned 64-bit seed')
    require(count is None or type(count) is int and count > 0, 'expected a positive count')
    require(type(max_words) is int and max_words > 0, 'expected a positive input budget')
    require(type(max_shrinks) is int and max_shrinks >= 0, 'expected a nonnegative reduction budget')
    require(type(enabled_only) is bool, 'expected a boolean enabled_only flag')
    require(type(truth_table) is bool, 'expected a boolean truth_table flag')
    if truth_table:
        require(
            args is None and model is None and session is None and trace_report is None,
            '--truth-table cannot be combined with an explicit input, model, trace or session',
        )
        require(
            seed == 0 and count is None and max_draws is None and not ranges,
            '--truth-table uses a fixed order and size without random draws or ranges',
        )
    require(not enabled_only or model is not None, '--enabled-only requires --model')
    require(type(watch) in (tuple, list), 'expected watch bindings')
    if session is not None:
        require(
            model is not None and args is None and trace_report is None,
            '--from-session requires --model without --args or --from-trace',
        )
        require(count is None, 'the session specifies the number of inputs')
    else:
        require(
            session_format is None and initial is None and not watch,
            '--session-format, --initial and --watch require --from-session',
        )
    require(
        trace_report is None or model is not None and args is None,
        '--from-trace requires --model without --args',
    )
    if model is not None:
        require(
            seed == 0 and max_draws is None,
            'model inputs use deterministic graph order without random draws',
        )
    if args is not None or trace_report is not None:
        require(count in (None, 1), 'one explicit input requires count 1')
        count = 1
    elif model is None and count is None and not truth_table:
        count = 16
    require(isinstance(proc, str) and proc, 'expected a procedure name')
    ranges = dict(ranges or {})
    left = verify_source(raw, rust, sums)
    a = _entry(left, proc)
    admission = Admission(left, left.exports[a], where)
    if max_draws is not None:
        require(type(max_draws) is int and max_draws > 0, 'expected a positive draw limit')
        require(admission.checks and args is None, '--max-draws needs --where and generated inputs')
    lengths = _sites(left, a)
    peer = None
    if against is not None or reference is not None:
        if against is None:
            against = proc
        require(isinstance(against, str) and against, 'expected a reference name')
        if reference is None:
            reference = raw
        right = left if reference == raw else verify_source(reference, rust, sums)
        b = _entry(right, against)
        require(
            signature(left.exports[a]) == signature(right.exports[b]),
            'expected identical argument names, types, ownership, layouts and return type',
        )
        lengths |= _sites(right, b)
        peer = dict(procedure=against, sha256=sha256(reference).hexdigest())
    if trace_report is not None:
        from case_reachable import from_trace

        require(peer is not None, '--from-trace needs --against or --reference')
        args = from_trace(right, reference, model, trace_report, against, rust)
    spec = shape(left.exports[a], lengths, ranges)
    report = dict(
        format='aid.cases',
        version=1,
        procedure=proc,
        sha256=sha256(raw).hexdigest(),
        reference=peer,
        seed=seed,
        requested=count,
        ranges=ranges,
        observe=observe,
        input='explicit' if args is not None else 'generated',
        max_words=max_words,
        max_shrinks=max_shrinks,
        sumsq=list(sums),
        checked_frontends=['Python', 'Rust'] if rust else ['Python'],
        interpreter='Python',
        checked=0,
        proves_equivalence=False,
    )
    cost = max(1, words(spec), _size(args) if args is not None else 0)
    reachable = None
    journal = None
    if admission.checks:
        report['where'] = admission.rows
    if truth_table:
        require(
            spec and all(isinstance(item, Word) and item.boolean for item in spec),
            '--truth-table requires one or more arguments, all bool',
        )
        names = [name.s for name, _ in left.exports[a].params]
        report.update(input='truth_table', drawn=0, truth_table=dict(parameters=names, complete=False))
        # Check the word budget before forming the product or a potentially
        # enormous decimal row count. The first parameter varies slowest.
        if len(spec) > max_words.bit_length():
            return dict(report, status='unknown', cutoff='input_words')
        count = 1 << len(spec)
        report['requested'] = count
        if cost * count > max_words:
            return dict(report, status='unknown', cutoff='input_words', required_words=cost * count)
        cases = (list(row) for row in product((False, True), repeat=len(spec)))
    elif model is not None:
        from case_reachable import Reachable

        if session is not None:
            from case_session import Journal

            sources = [('left', left, raw, proc)]
            if peer is not None:
                sources.append(('right', right, reference, against))
            journal = Journal.read(
                session,
                model,
                sources,
                rust=rust,
                initial=initial,
                watch=watch,
                session_format=session_format,
            )
            report.update(
                input='model_session',
                session=journal.report,
                requested=journal.report['requested'],
                drawn=0,
            )
            if journal.report['status'] == 'unknown':
                return dict(report, status='unknown', cutoff='session_' + journal.report['cutoff'])
        elif trace_report is not None:
            report.update(input='model_trace', trace_sha256=sha256(trace_report).hexdigest())
        elif args is None:
            report['input'] = 'model'
        reachable = Reachable(left, proc, model, enabled_only)
        report.update(model=reachable.report, drawn=0)
        if reachable.graph is None:
            return dict(report, status='unknown', cutoff='model_' + reachable.report['status'])
        if journal is not None:
            cases = journal.inputs(spec)
        else:
            cases = [normalize(spec, args)] if args is not None else reachable.inputs(spec)
    else:
        limit = count
        if admission.checks:
            limit = 1 if args is not None else (max_draws if max_draws is not None else count * 32)
            report.update(max_draws=limit, drawn=0)
        if cost * count > max_words:
            return dict(report, status='unknown', cutoff='input_words', required_words=cost * count)
        draws = min(max_words // cost, limit)
        cases = [normalize(spec, args)] if args is not None else samples(spec, seed, draws)

    def compare(data):
        x = trace(left, a, data, store_values=True)
        if peer is None:
            return None, dict(args=data, output=x)
        y = trace(right, b, data, store_values=True)
        fault = difference(x, y, observe)
        if fault and fault['path'] == ['result'] and left.exports[a].returns is not None:
            # Preserve the exact pair of nominal result codes.
            if left.exports[a].returns.kind in ('error', 'enum'):
                fault['results'] = [x['result'], y['result']]
        return fault, dict(args=data, left=x, right=y)

    generated = []
    for number, data in enumerate(cases, 1):
        if truth_table:
            # Independently check the row number before filtering. The count
            # alone would not reveal a duplicate row replacing a missing one.
            if len(data) != len(spec) or any(
                type(bit) is not bool or bit != bool((number - 1) & (1 << k))
                for k, bit in enumerate(reversed(data))
            ):
                return dict(report, status='unknown', cutoff='incomplete_truth_table')
        if reachable is not None:
            if (report['drawn'] + 1) * cost > max_words:
                return dict(report, status='unknown', cutoff='input_words')
            if journal is not None and reachable.state(data) not in reachable.ids:
                return dict(report, status='unknown', cutoff='session_unreachable_state', at=number)
            reachable.accepts(data, explicit=True)
        if admission.checks or reachable is not None or truth_table:
            report['drawn'] += 1
        if admission.checks and not admission.accepts(
            data, explicit=args is not None or journal is not None
        ):
            continue
        try:
            failure, original = compare(data)
        except ValueError as exc:
            if args is None and str(exc).endswith('missing an acquire observation'):
                return dict(report, status='unknown', cutoff='observation_capacity')
            raise
        report['checked'] += 1
        if journal is not None:
            journal.record(number, original, left.exports[a].params[0][0].s)
        if peer is None:
            if reachable is not None:
                original['position'] = reachable.position(data)
            generated.append(original)
        if failure is None:
            if report['checked'] == count:
                break
            continue

        depth = None
        route = None
        if reachable is not None:
            if journal is not None:
                route = journal.common_route(number, reachable)
            original['prefix'] = reachable.prefix(data, right, b, via=route)
            depth = original['prefix']['depth']
            report['model']['rejected_shrinks'] = 0
            report['model']['divergent_prefixes'] = 0

        def prefix(candidate):
            path = reachable.prefix(candidate, right, b)
            if not path['same_states'] and route is not None and candidate[0] == data[0]:
                return reachable.prefix(candidate, right, b, via=route)
            return path

        def keep(candidate):
            if reachable is not None and not reachable.accepts(candidate, max_depth=depth):
                report['model']['rejected_shrinks'] += 1
                return False
            if admission.checks and not admission.accepts(candidate, reduction=True):
                return False
            try:
                reason, _ = compare(candidate)
            except ValueError as exc:
                if str(exc).endswith('missing an acquire observation'):
                    return False
                raise
            if not same(reason, failure):
                return False
            if reachable is not None and original['prefix']['same_states']:
                # Do not lose a common run while replacing the last input.
                if not prefix(candidate)['same_states']:
                    report['model']['divergent_prefixes'] += 1
                    return False
            return True

        reduced, stats = shrink(spec, data, keep, max_shrinks)
        if reachable is not None:
            require(
                reachable.accepts(reduced, max_depth=depth), 'reduced input not reachable at required depth'
            )
        if admission.checks:
            require(admission.accepts(reduced), 'reduced input failed the admission predicates')
        final, example = compare(reduced)
        require(same(failure, final), 'reduction changed the reported difference')
        if reachable is not None:
            example['prefix'] = prefix(reduced)
            require(
                not original['prefix']['same_states'] or example['prefix']['same_states'],
                'lost the common prefix during reduction',
            )
        if truth_table:
            report['truth_table']['complete'] = report['drawn'] == count
        return dict(
            report,
            status='difference',
            difference=failure,
            original=original,
            reduced=example,
            shrink=stats,
        )
    if truth_table:
        if report['drawn'] != count:
            return dict(report, status='unknown', cutoff='incomplete_truth_table')
        if not report['checked']:
            return dict(report, status='unknown', cutoff='empty_domain')
        report['truth_table']['complete'] = True
    elif reachable is not None:
        if report['checked'] == 0:
            return dict(report, status='unknown', cutoff='empty_domain')
        if peer is None:
            report['model']['index'] = reachable.index(generated)
    elif report['checked'] < count:
        return dict(report, status='unknown', cutoff='input_words' if draws < limit else 'draws')
    if peer is None:
        return dict(report, status='generated', cases=generated)
    return dict(report, status='sampled')


def main(argv):
    from finite_session import journal_options

    parser = argparse.ArgumentParser(prog='aid cases', description=__doc__, allow_abbrev=False)
    parser.add_argument('source', type=Path, help='AID source (- for stdin)')
    parser.add_argument('--proc', required=True)
    parser.add_argument(
        '--against', help='other public procedure, default is the same name with --reference'
    )
    parser.add_argument(
        '--reference', type=Path, help='other source, default is the same file with --against'
    )
    parser.add_argument('--seed', type=int, default=0)
    parser.add_argument(
        '--count', type=int, help='default 16 random inputs, one explicit input or the whole model'
    )
    explicit = parser.add_mutually_exclusive_group()
    explicit.add_argument(
        '--truth-table', action='store_true', help='enumerate all bool input combinations, false first'
    )
    explicit.add_argument('--args', help='test or reduce one AID input as a JSON argument array')
    explicit.add_argument(
        '--from-trace', type=Path, help='verify a failing model report and use the last command'
    )
    explicit.add_argument(
        '--from-session', type=Path, help='verify a complete command journal and test its inputs in order'
    )
    journal_options(parser)
    parser.add_argument(
        '--model', type=Path, metavar='SPEC', help='admit only reachable inputs of this finite model'
    )
    parser.add_argument(
        '--enabled-only', action='store_true', help='only commands enabled by the model step'
    )
    parser.add_argument(
        '--range', dest='ranges', type=_range, action='append', default=[], metavar='NAME=LO..HI'
    )
    parser.add_argument('--observe', choices=['effects', 'result', 'trace'], default='effects')
    parser.add_argument('--max-words', type=int, default=1 << 20)
    parser.add_argument('--max-shrinks', type=int, default=256)
    parser.add_argument(
        '--where',
        action='append',
        default=[],
        metavar='NAME[(ARGS)]',
        help='admit inputs when this AID predicate returns true (bool) or 0 (u32), repeatable',
    )
    parser.add_argument(
        '--max-draws', type=int, help='limit candidates before filtering, default 32 times count'
    )
    parser.add_argument(
        '--rust', action='store_true', help='require equal verified raw IR in both frontends'
    )
    parser.add_argument('--require-sumsq', action='append', default=[])
    dest = parser.add_mutually_exclusive_group()
    dest.add_argument('--replay', type=Path)
    dest.add_argument('-o', '--out', type=Path)
    opt = parser.parse_args(argv)
    try:
        require(len(dict(opt.ranges)) == len(opt.ranges), 'duplicate scalar range')
        data = None
        if opt.args is not None:
            data = parse(opt.args.encode())
            require(type(data) is list, 'expected an argument array')
        result = evaluate(
            sys.stdin.buffer.read() if opt.source == Path('-') else opt.source.read_bytes(),
            opt.proc,
            reference=opt.reference.read_bytes() if opt.reference else None,
            against=opt.against,
            seed=opt.seed,
            count=opt.count,
            truth_table=opt.truth_table,
            args=data,
            observe=opt.observe,
            max_words=opt.max_words,
            max_shrinks=opt.max_shrinks,
            where=opt.where,
            max_draws=opt.max_draws,
            model=opt.model.read_bytes() if opt.model is not None else None,
            enabled_only=opt.enabled_only,
            trace_report=opt.from_trace.read_bytes() if opt.from_trace is not None else None,
            session=opt.from_session.read_bytes() if opt.from_session is not None else None,
            session_format=opt.session_format,
            initial=opt.initial,
            watch=opt.watch,
            ranges=opt.ranges,
            rust=opt.rust,
            sums=opt.require_sumsq,
        )
        if opt.replay:
            require(same(result, parse(opt.replay.read_bytes())), 'report does not match the repeated run')
            result['reproduced'] = True
        publish(result, opt.out)
        return {'difference': 1, 'unknown': 3, 'generated': 0, 'sampled': 0}[result['status']]
    except (ValueError, OSError, RuntimeError, RecursionError, subprocess.SubprocessError) as exc:
        print(exc, file=sys.stderr)
        return 2
