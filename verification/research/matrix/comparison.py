"""Independent obligations for an explicitly supplied matrix reference.

Compare all representable inputs, including refusals. The source pair is the
only authority. Neither a prior solver script nor an existing report is read.
"""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from check import compile_source
from syntax import AidError
from verification.frontend import checked_ir

from .agreement import SPEC, Rejected, agree
from .execute import replay, reshape
from .law import Specification
from .proof import Obligations, Proof
from .schedule import lower


def fingerprint(text):
    return sha256(text.encode('utf-8')).hexdigest()


@dataclass(frozen=True)
class Reference:
    source: str
    spec: Specification
    python: Proof
    rust: Proof

    def summary(self, candidate):
        return dict(
            status='equivalent',
            name=self.spec.law.name,
            source_sha256=fingerprint(self.source),
            candidate_sha256=fingerprint(candidate),
            identical_source=self.source == candidate,
            law_sha256=fingerprint(self.spec.canonical()),
            python=self.python.summary(),
            rust=self.rust.summary(),
        )


def rust_comparison(candidate, reference, consumer=None):
    with TemporaryDirectory() as work:
        path = Path(work) / 'reference.aid'
        path.write_bytes(reference.encode())
        args = [SPEC, '--compare', '-', path]
        if consumer is not None:
            last = Path(work) / 'consumer.aid'
            last.write_bytes(consumer.encode())
            args = [SPEC, '--chain', '-', path, last]
        start = perf_counter_ns()
        try:
            proc = subprocess.run(args, input=candidate.encode(), capture_output=True, timeout=45)
        except subprocess.TimeoutExpired as ex:
            raise Rejected('M13', 'independent reference comparison timed out') from ex
        elapsed = perf_counter_ns() - start
    if proc.returncode == 0 and not proc.stderr:
        script = proc.stdout.decode('ascii')
        if (
            not script.startswith('(set-logic QF_BV)\n(set-option :timeout 5000)\n')
            or script.count('(check-sat') != 1
            or script.count('(define-fun claim0 () Bool ') != 1
            or script.count('(assert ') != 1
            or '\n(assert (not claim0))\n' not in script
            or not script.endswith('(pop 1)\n')
        ):
            raise Rejected('M10', 'malformed Rust reference check')
        return Proof(script, ('same status and every successful output',), elapsed), None
    if proc.returncode in (1, 2) and not proc.stdout:
        try:
            data = json.loads(proc.stderr)
        except ValueError as ex:
            raise Rejected('M13', 'invalid Rust comparison reply') from ex
        if data.get('code') == 'M15' and proc.returncode == 1 and isinstance(data.get('words'), dict):
            return None, data['words']
        if data.get('code') == 'M14' and proc.returncode == 1:
            raise Rejected('M14', 'incompatible matrix interfaces')
        if data.get('code') == 'M16' and proc.returncode == 1:
            raise Rejected('M16', 'Rust rejected the matrix chain')
        if data.get('code') == 'M13' or proc.returncode == 2:
            raise Rejected('M13', 'Rust reference comparison is inconclusive', reason=data.get('message'))
    raise Rejected('M10', 'unexpected answer from Rust comparison')


def python_comparison(candidate, reference):
    # Reuse the same store cardinality and equality obligations as the IR
    # checker, but populate them directly from the independently typed law.
    checks = Obligations(reference)
    ok, code = checks.status(candidate.law)
    checks.returns.append(('true', code))
    for c in candidate.cells:
        view = candidate.law.views[c.name]
        value = checks.value(c.value, view.width)
        checks.writes[c.name, c.index].append((ok, value))
    try:
        return checks.prove(), None
    except Rejected as ex:
        if ex.code != 'M12':
            raise
        witness = ex.detail['witness']
        return None, {key: witness[name] for key, name in checks.names.items()}


def concrete(left, right, words, modules):
    data = {}
    expected = set()
    for i, view in enumerate(left.law.views.values()):
        keys = [f'p{i}_{j}' for j in range(view.size)]
        expected.update(keys)
        if any(
            not isinstance(words.get(k), str)
            or not words[k].isascii()
            or not words[k].isdigit()
            or len(words[k]) > 20
            for k in keys
        ):
            raise Rejected('M13', 'incomplete or invalid words in comparison model')
        row = [int(words[k]) for k in keys]
        if max(row) >= 1 << view.width:
            raise Rejected('M13', 'comparison model word exceeds its declared width')
        data[view.name] = reshape(row, view.shape)
    if expected != words.keys():
        raise Rejected('M13', 'unexpected model field')
    a, b = [replay(spec, data, [module]) for spec, module in zip((left, right), modules, strict=True)]
    diff = []
    for field in ('result', 'stores'):
        if a[field] != b[field]:
            diff.append(dict(field=field, candidate=a[field], reference=b[field]))
    for key, output in a['outputs'].items():
        view = left.law.views[key]
        for j in range(view.size):
            loc = [j] if len(view.shape) == 1 else list(divmod(j, view.shape[1]))
            x, y = output, b['outputs'][key]
            for k in loc:
                x, y = x[k], y[k]
            if x != y:
                diff.append(dict(field=key, axes=view.axes, indices=loc, candidate=x, reference=y))
    if not diff:
        raise Rejected('M13', 'reference counterexample does not replay')
    return dict(input=data, candidate=a, reference=b, differences=diff)


def compare(candidate, reference):
    """Build fresh certificates in both compilers, or reject before scheduling."""
    return _compare(candidate, agree(candidate), reference)


def _compare(candidate, left, reference):
    try:
        right = agree(reference)
    except AidError as ex:
        raise Rejected(
            ex.code,
            ex.message,
            side='reference',
            line=ex.token.line,
            column=ex.token.col,
            end_column=ex.token.col + len(ex.token.s),
        ) from ex
    same = (
        left.law.axes == right.law.axes
        and left.law.status == right.law.status
        and tuple(left.law.views.values()) == tuple(right.law.views.values())
    )
    try:
        rs, rs_model = rust_comparison(candidate, reference)
    except Rejected as ex:
        if ex.code == 'M14' and same:
            raise Rejected('M10', 'frontends disagree about interface compatibility') from ex
        raise
    if not same:
        raise Rejected('M10', 'Rust accepted an incompatible reference interface')
    py, py_model = python_comparison(left, right)
    if py and rs:
        return Reference(reference, right, py, rs)
    if py or rs:
        raise Rejected('M10', 'encoders disagree on equivalence')
    # A model is not a counterexample until the mathematical reference and
    # the ordinary AID interpreter agree on both complete executions.
    modules = []
    try:
        for item in (left, right):
            text = lower(item.law, 'serial')
            module = compile_source(text)
            checked_ir(text, module, True)
            modules.append(module)
        models = {
            encoder: concrete(left, right, values, modules)
            for encoder, values in [('python', py_model), ('rust', rs_model)]
        }
    except (AidError, ValueError, RuntimeError, AssertionError, subprocess.TimeoutExpired) as ex:
        raise Rejected('M13', 'matrix model replay inconclusive', reason=str(ex)) from ex
    raise Rejected('M15', 'matrix differs from the declared reference', witnesses=models)
