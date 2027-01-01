"""Per-obligation timings and bounded reuse within one local build invocation.

The only way into the private table is the ordinary solver returning a
conclusive proof. Neither persisted artifacts nor user keys are accepted.
"""

from __future__ import annotations

from collections import OrderedDict
from contextlib import contextmanager
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from postcheck import _active_session
import solver_bridge


def location(query, number):
    proc = query.proc
    if number is None:
        token = proc.requires[0].t
        info = dict(phase='entry', requirements=len(proc.requires))
    elif number <= len(query.calls):
        token, callee, _, index, (call, _) = query.calls[number - 1]
        info = dict(phase='call', condition=index, callee=callee.name.s, call=call)
    elif number <= query.leading:
        check = query.invariants[number - 1 - len(query.calls)]
        token = check.token
        info = dict(phase=check.phase, condition=check.number)
    elif proc.ensures:
        n = number - query.leading
        token = proc.ensures[n - 1].t
        info = dict(phase='ensures', condition=n)
        if family := proc.families.get(n):
            info['family'] = dict(binder=family[0], index=family[1])
    else:
        token = proc.name
        info = dict(phase='coverage')
    return dict(line=token.line, column=token.col, **info)


class Session:
    def __init__(self, *, reuse=True, capacity=16 * 1024 * 1024):
        if type(capacity) is not int or capacity < 0:
            raise ValueError('invalid proof session capacity')
        self.reuse = reuse
        self.capacity = capacity
        self.__table = OrderedDict()
        self.__size = 0
        self.records = []
        self.target = None
        self._active = False

    def __enter__(self):
        if self._active:
            raise RuntimeError('proof session already active')
        self.records = []
        self._token = _active_session.set(self)
        self._active = True
        return self

    def __exit__(self, *_):
        self._active = False
        _active_session.reset(self._token)
        self.clear()

    def clear(self):
        if self._active:
            raise RuntimeError('cannot clear an active proof session')
        self.__table.clear()
        self.__size = 0

    @contextmanager
    def revision(self):
        """One editor request. Keep no history of input text or old telemetry.

        Immutable keys make a shallow checkpoint sufficient. A later
        rejection restores even the earlier LRU order and evicted entries.
        No caller gets a way to supply entries to the private table.
        """
        previous, size = self.__table.copy(), self.__size
        self.__enter__()
        try:
            yield self
        except BaseException:
            self.__table, self.__size = previous, size
            raise
        finally:
            self.records = []
            self._active = False
            _active_session.reset(self._token)
            del self._token

    def check(self, query, program, count, names):
        if not self._active or _active_session.get() is not self:
            raise solver_bridge.SolverError('inactive proof session')
        try:
            version = solver_bridge.version()
        except (AttributeError, OSError) as exc:
            raise solver_bridge.SolverError('cannot identify the solver in this session') from exc
        strategy = solver_bridge.plan_command(program, solver_bridge.widest(query.windows))
        if program != query.program():
            raise solver_bridge.SolverError('mismatched proof context')
        script = query.smt2()
        # Compare full strings, even if a digest or a procedure name matches.
        # The program contains entry assumptions, dependency summaries, all
        # active path guards, definedness, and the per-query timeout.
        key = (
            version,
            strategy,
            query.proc.name.s,
            script,
            count,
            tuple(names),
            query.group_size,
            query.leading,
        )
        row = dict(
            procedure=query.proc.name.s,
            z3=version,
            strategy=strategy,
            timeout_ms=solver_bridge.TIMEOUT_MS,
            definitions_bytes=len(program),
            claims=count,
            query_sha256=sha256(script.encode('ascii')).hexdigest(),
            query_bytes=len(script),
            query_count=script.count('(check-sat'),
        )
        if query.group_size > 1:
            row['group_size'] = query.group_size
        if self.target is not None:
            row['target'] = self.target
        if key in self.__table:
            self.__table.move_to_end(key)
            prior, _ = self.__table[key]
            self.records.append(dict(row, reused=True, from_pass=prior, checks=[], solver_ns=0))
            return None
        checks = []
        start = perf_counter_ns()
        failure = query.issue(program, names, timings=checks)
        elapsed = perf_counter_ns() - start
        if failure is not None:
            return failure
        physical = len(query.windows) if query.windows else count
        expected = int(bool(query.proc.requires)) + physical
        if (
            len(checks) != expected
            or [c['status'] for c in checks]
            != (['sat'] if query.proc.requires else []) + ['unsat'] * physical
            or any(c.get('command') != strategy for c in checks if 'claim' in c)
            or [c.get('claim') for c in checks]
            != ([None] if query.proc.requires else []) + list(range(1, physical + 1))
        ):
            raise solver_bridge.SolverError('incomplete proof transcript')
        for index, c in enumerate(checks, 1):
            if query.windows and 'claim' in c:
                start, stop = query.windows[c['claim'] - 1]
                c['claim'] = start + 1
                if stop > start + 1:
                    c.update(
                        query=index,
                        phase='ensures_group',
                        last_claim=stop,
                        members=[dict(claim=n, **location(query, n)) for n in range(start + 1, stop + 1)],
                    )
                    continue
            c.update(query=index, **location(query, c.get('claim')))
        self.records.append(dict(row, reused=False, checks=checks, solver_ns=elapsed))
        size = len(script) + len(query.proc.name.s) + sum(map(len, names)) + len(strategy) + len(version)
        if self.reuse and size <= self.capacity:
            while self.__table and (len(self.__table) >= 64 or self.__size + size > self.capacity):
                _, (_, previous) = self.__table.popitem(last=False)
                self.__size -= previous
            self.__table[key] = len(self.records), size
            self.__size += size
        return None

    def report(self, module, proofs, sources=None):
        keys = {p.procedure for p in proofs}
        rows = []
        for i, row in enumerate(self.records, 1):
            if row['procedure'] not in keys:
                continue
            entry = dict(row, pass_number=i, procedure=module.source_name(row['procedure']))
            rows.append(entry)
            entry['checks'] = [dict(c) for c in row['checks']]
            for check in entry['checks']:
                if 'members' in check:
                    check['members'] = [dict(m) for m in check['members']]
                    if sources:
                        for item in check['members']:
                            item['file'], item['line'] = sources[item['line'] - 1]
                    continue
                if 'callee' in check:
                    check['callee'] = module.source_name(check['callee'])
                if sources:
                    check['file'], check['line'] = sources[check['line'] - 1]
        return dict(
            format='aid.proof.profile',
            version=1,
            proofs=[
                dict(p.summary(), procedure=module.source_name(p.procedure), bytes=len(p.query))
                for p in proofs
            ],
            queries=sum(len(row['checks']) for row in rows),
            reused=sum(row['reused'] for row in rows),
            solver_ns=sum(row['solver_ns'] for row in rows),
            passes=rows,
        )


def build_many(source, original, args, requested_simd):
    """Assemble complete ordinary bundles in isolation. Publish all or none."""
    from bundle import build, link_notes
    from aidllvm import resolve_simd
    from check import compile_with_proofs

    targets = [args.target, *args.also_target]
    if len(set(targets)) != len(targets):
        raise ValueError('each build target must be unique')
    if 'wasm32' in targets and (args.closed or args.reviewed):
        raise ValueError('the selected ELF policy cannot be applied to wasm32')
    profiles = {target: resolve_simd(target, requested_simd) for target in targets}
    dest = args.out
    if dest.exists() or dest.is_symlink():
        raise ValueError('choose a new output directory')
    dest.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix='.aid-targets-', dir=dest.parent) as tmp, Session() as session:
        root = Path(tmp)
        rows = []
        for target in targets:
            start = perf_counter_ns()
            session.target = target
            module, proofs = compile_with_proofs(
                source, target, fuse_guards=args.fuse_guards, loops=args.loops
            )
            report = build(
                module,
                original,
                root / target,
                args.O,
                args.closed,
                reviewed=args.reviewed,
                simd=profiles[target],
                require_simd=args.require_simd,
                require_sumsq=args.require_sumsq,
                keep_scalar=args.keep_scalar,
                loops=args.loops,
                require_loop=args.require_loop,
                explain_simd=args.explain_simd,
                no_builtins=args.no_builtins,
                wasm_export=args.wasm_export if target == 'wasm32' else (),
            )
            if 'c_header_error' in report:
                print(f'warning: {report["c_header_error"]}', file=sys.stderr)
            for note in link_notes(report):
                print(f'note: {note}', file=sys.stderr)
            rows.append(
                dict(
                    target=target,
                    elapsed_ns=perf_counter_ns() - start,
                    report=f'{target}/report.json',
                    object_sha256=sha256((root / target / 'module.o').read_bytes()).hexdigest(),
                )
            )
        profile = session.report(module, proofs)
        data = dict(
            format='aid.targets',
            version=1,
            builds=rows,
            profile=profile,
            session_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
        )
        if args.no_builtins:
            data['no_builtins'] = True
        (root / 'report.json').write_text(
            json.dumps(data, sort_keys=True, indent=2) + '\n', encoding='utf-8'
        )
        entries = [
            f'{sha256(f.read_bytes()).hexdigest()}  {f.relative_to(root)}\n'
            for f in sorted(root.rglob('*'))
            if f.is_file()
        ]
        (root / 'SHA256SUMS').write_text(''.join(entries), encoding='ascii')
        root.rename(dest)
