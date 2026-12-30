"""Replay both pointwise FP proofs and reconstruct independent counterexamples."""

import argparse
from hashlib import sha256
import json
import subprocess

from check import compile_source, compile_with_proofs
import floatmath as fm
from model import run
from mutation_model import arguments
from objectinfo import require
from postcheck import group_claims
from solver_bridge import FP_POINT_CHECK
from syntax import AidError
from verification.composition import replay_cost
from verification.frontend import ROOT, RUST

PATH = ROOT / 'examples/arithmetic/accumulate.aid'
NAME = 'accumulate'
NAN = '|| (is_nan(y[j]) && is_nan(old(y[j]) + weight * x[j]))'


def source(width):
    return PATH.read_text('ascii').replace('f32', f'f{width}')


def erase(src):
    # Keep the same loop and arithmetic, with just its counter bound.
    body = src[src.index('guard count') :]
    plain = src[: src.index('ensures')] + '{\n    ' + body
    start = plain.index('invariant [')
    return plain[:start] + 'invariant [i <= count' + plain[plain.index('] {', start) :]


def mutations(text):
    lhs = 'y[i] = y[i] + weight * x[i];'
    yield 'add', text.replace('weight * x[i]', 'weight + x[i]')
    yield 'subtract', text.replace('weight * x[i]', 'weight - x[i]')
    yield 'index', text.replace('x[i];', 'x[0];')
    yield 'drop-weight', text.replace('weight * x[i]', 'x[i]')
    yield 'quiet', text.replace(lhs, 'if is_nan(weight) { y[i] = 0.0; } else { ' + lhs + ' }')
    yield 'no-nan-clause', text.replace(NAN, '')
    yield 'complement', text.replace('count > 192 =>', 'weight != 0.25, count > 192 =>')


def check_witness(w, kind, example, module):
    values = arguments(module.procs[NAME], example['inputs'], {})
    x, y, a, n = values
    result = run(module, NAME, values)
    require(example['cause'] == 'false', 'unexpected undefined claim')
    if kind == 'complement':
        require(example['condition'] == 1 and result['result'] == int(example['result']), 'wrong exit')
        require(fm.pack(a, w) == fm.pack(0.25, w), 'unexpected weight in the counterexample')
        return 'weight=0.25'
    i = int(example['iteration'])
    require(example['phase'] == 'invariant_step' and example['condition'] == 2, 'wrong induction claim')
    require(example['family'] == dict(binder='j', index=i) and i < n <= 192, 'wrong family member')
    require(result['result'] == 0, 'failed to execute the reported step')
    product = fm.evaluate('*', w, fm.pack(a, w), fm.pack(x[i], w))
    expected = fm.evaluate('+', w, fm.pack(y[i], w), product)
    actual = fm.pack(result['objects']['y'][i], w)
    both_nan = fm.evaluate('is_nan', w, actual) and fm.evaluate('is_nan', w, expected)
    require(both_nan == (kind == 'no-nan-clause'), 'wrong NaN control')
    require(fm.unpack(actual, w) != fm.unpack(expected, w), 'model does not violate the claimed equality')
    return f'i={i} of {n}, expected={expected:#x} actual={actual:#x}'


def controls(text, w):
    for kind, changed in mutations(text):
        require(changed != text, f'missing mutation {kind}')
        code = 'E72' if kind == 'complement' else 'E88'
        plain = compile_source(erase(changed))
        for group in (1, 8):
            with group_claims(group):
                try:
                    compile_source(changed)
                except AidError as ex:
                    require(ex.code == code, f'{kind} Python: {ex}')
                    witness = ex.counterexample
                else:
                    raise ValueError(f'Python accepted {kind}')
            reply = subprocess.run(
                [RUST, 'check', '-', '--diagnostic-format=json', f'--group-claims={group}'],
                input=changed.encode(),
                capture_output=True,
                timeout=60,
            )
            require(reply.returncode == 1 and not reply.stdout, f'Rust did not reject {kind}')
            error = json.loads(reply.stderr)
            require(error['code'] == code, f'{kind} Rust: {error}')
            for who, example in [('Python', witness), ('Rust', error['counterexample'])]:
                trace = check_witness(w, kind, example, plain)
                print('PASS', f'f{w}', who, kind, 'group', group, code, trace, flush=True)


def prove(text, w, samples):
    _, (proof,) = compile_with_proofs(text)
    rust = subprocess.check_output(
        [RUST, 'prove', '-', '--proc', NAME, '--format', 'smt2'], input=text.encode(), timeout=60
    )
    for who, data in [('Python', proof.query.encode()), ('Rust', rust)]:
        require(proof.conditions == 8 and data.count(FP_POINT_CHECK.encode()) == 8, 'proof plan changed')
        for op in ('add', 'mul'):
            require(data.count(f'(fp.{op} RNE '.encode()) == 2, 'missing exact arithmetic')
        require(data.count(b'(declare-const rounded') == 4, 'expected four distinct rounded terms')
        print(f'f{w}', who, len(data), 'bytes', sha256(data).hexdigest(), flush=True)
        if samples:
            replay_cost(f'accumulate-f{w}', who, data, proof, samples)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--samples', type=int, default=0, help='timed replays per encoding')
    args = parser.parse_args()
    if args.samples < 0:
        parser.error('negative replay count')
    print('source', sha256(PATH.read_bytes()).hexdigest(), flush=True)
    for w in (32, 64):
        text = source(w)
        prove(text, w, args.samples)
        controls(text, w)


if __name__ == '__main__':
    main()
