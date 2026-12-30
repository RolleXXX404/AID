"""Check unchanged local laws against solver mutations, then run separate numeric witnesses."""

from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import emit_bundle
from check import compile_source
from objectinfo import require
from postcheck import group_claims
from syntax import AidError
from verification.frontend import RUST
from verification.native import native_target
from verification.solver_machine import control, source
from verification.tomography_machine import checked


# Name, procedure, single edit to its executable body, required failure code.
CHANGES = (
    ('sign_r', 'trial_residual', 'r[i] + minus_alpha*q[i]', 'r[i] - minus_alpha*q[i]', 'E88'),
    ('upper_r', 'trial_residual', 'next[at] = value', 'next[i] = value', 'E88'),
    ('sign_x', 'trial_image', 'image[i] + alpha*p[i]', 'image[i] - alpha*p[i]', 'E88'),
    ('scale_p', 'trial_image', 'g[i] + beta*p[i]', 'g[i] + alpha*p[i]', 'E88'),
    ('plane_p', 'trial_image', 'next[other] = value', 'next[other] = x', 'E88'),
    ('copy_p', 'commit_image', 'p[i] = next[i+IMAGE_WORDS]', 'p[i] = next[i]', 'E88'),
    ('read_r', 'commit_residual', 'r[at] = candidate[at]', 'r[at] = candidate[i]', 'E88'),
    ('write_r', 'commit_residual', 'r[at] = candidate[at]', 'r[i] = candidate[at]', 'E88'),
    ('short_r', 'commit_residual', 'first * 512', 'first * 511', 'E72'),
    ('extra_r', 'commit_residual', 'views - 128', 'views - 127', 'E83'),
    (
        'turn_g',
        'back_project',
        'let at = IMAGE_WORDS + (j % 192) * 192 + j / 192',
        'let at = IMAGE_WORDS + j',
        'E88',
    ),
)


def part(src, proc):
    marker = 'internal proc ' + proc + '('
    require(src.count(marker) == 1, f'missing or ambiguous helper {proc}')
    start = src.index(marker)
    return src[start : src.index('\n}', start) + 2]


def edit(text, old, new):
    require(text.count(old) == 1, f'ambiguous edit {old}')
    return text.replace(old, new)


def reject(w, name, text, code, *, status=None):
    try:
        compile_source(text, loops='keep')
    except AidError as ex:
        require(ex.code == code, f'{name} Python returned {ex.code}: {ex}')
        line, column, witness = ex.token.line, ex.token.col, getattr(ex, 'counterexample', None)
    else:
        raise ValueError(f'Python accepted {name}')
    rust = subprocess.run(
        [RUST, 'check', '-', '--group-claims=8', '--diagnostic-format=json'],
        input=text.encode('ascii'),
        capture_output=True,
        timeout=90,
    )
    require(rust.returncode == 1 and not rust.stdout, f'unexpected Rust exit for {name}')
    error = json.loads(rust.stderr)
    require(
        (error['code'], error['line'], error['column']) == (code, line, column),
        f'{name} expected {code} at {line}:{column}, Rust returned {error}',
    )
    for label, example in [('Python', witness), ('Rust', error.get('counterexample'))]:
        if code == 'E83':
            require(example is None, 'expected a static bound failure')
        elif status is not None:
            clause, value = status
            require(
                example['result'] == str(value)
                and example['condition'] == clause
                and example['cause'] == 'false'
                and not example.get('modular'),
                'expected a reachable status error',
            )
            if name == 'early_done':
                require(example['inputs']['state.converged'] != '1', 'already stopped')
        else:
            require(example['modular'] and example['cause'] == 'false', f'{name} missing modular witness')
            require(example['condition'] == (3 if name == 'turn_g' else 2), f'{name} wrong claim')
            require('family' in example and example['inputs'], f'{name} missing input or index')
            if code == 'E88':
                require(
                    example['phase'] == 'invariant_step' and 'iteration' in example, 'wrong proof phase'
                )
        print(
            'PASS',
            f'f{w}',
            label,
            name,
            code,
            f'{line}:{column}',
            json.dumps(example, sort_keys=True, separators=(',', ':')),
            flush=True,
        )


def status_controls(w, original, header):
    """Short empty bodies demonstrate why success-only claims are insufficient."""
    for name, proc, code, number, value in [
        ('early_done', 'advance', 'Done', 1, 1),
        ('idle_step', 'advance', 'State', 3, 2),
        ('idle_start', 'start_solver', 'State', 2, 2),
        ('wrong_phase', 'start_solver', 'Alpha', 1, 4),
    ]:
        start = original.index('proc ' + proc + '(')
        end = original.index('\n    ] {', start) + len('\n    ] {')
        contract = header + original[start:end]
        body = (
            '\n    guard state.converged != 1 else return SolverCode.Done;' if name == 'idle_step' else ''
        )
        body += '\n    return SolverCode.' + code + ';\n}\n'
        # Remove just the four additional status/plan clauses for the
        # control. Keep the success formulas and non-writing guarantees.
        anchor = '    ensures [\n'
        pos = contract.index(anchor) + len(anchor)
        prior = contract.index('        result != SolverCode.Ok => unwritten(state)', pos)
        weak = contract[:pos] + contract[prior:] + body
        module = compile_source(weak, loops='keep')
        checked(weak, module, None)
        print(f'PASS f{w} {name} weak contract accepted by both compilers', flush=True)
        reject(w, name, contract + body, 'E72', status=(number, value))


def entry(text, proc, name):
    """Make a standalone entry with explicit bounds for the native control only."""
    row = edit(text, 'internal proc ' + proc + '(', 'proc ' + name + '(')
    if 'requires' in row:
        row = edit(
            row,
            'requires [views > 0 && views <= 256]\n     {',
            '{\n    guard views > 0 else return 1;\n    guard views <= 256 else return 1;',
        )
    return row


def execute(w, text, folder):
    arch = native_target()
    module = compile_source(text, arch, loops='keep')
    raw = checked(text, module, None)
    obj = emit_bundle(raw, arch, 2, no_builtins=True)['obj']
    header = interface(module, 'target-c')
    header += '\ntypedef float Real;\n' if w == 32 else '\ntypedef double Real;\n'
    (folder / 'numbers.h').write_text(header, encoding='ascii')
    (folder / 'controls.o').write_bytes(obj)
    exe = folder / 'controls'
    subprocess.run(
        [
            'cc',
            '-std=c11',
            '-O2',
            '-Wall',
            '-Wextra',
            '-Werror',
            '-ffp-contract=off',
            '-fno-fast-math',
            '-no-pie',
            '-I.',
            Path(__file__).with_suffix('.c'),
            'controls.o',
            '-o',
            exe,
        ],
        cwd=folder,
        check=True,
        timeout=60,
    )
    output = subprocess.check_output([exe], cwd=folder, timeout=90, text=True)
    require(
        [row.split()[0] for row in output.splitlines()]
        == [name for name, *_, code in CHANGES if code != 'E83'],
        'incomplete numerical controls',
    )
    print(f'PASS f{w} host {arch} paired controls, matching raw IR, object {sha256(obj).hexdigest()}')
    print(output, end='', flush=True)


def audit(w, folder):
    original = source(w)
    header = original[: original.index('// Return')]
    pared = control(original)
    entries = {}
    print(f'f{w} full source {sha256(original.encode()).hexdigest()}', flush=True)
    status_controls(w, original, header)
    for name, proc, old, new, code in CHANGES:
        # Keep the original declarations, contract, loop bounds and invariants.
        # Extract a leaf procedure so that other proofs cannot mask its failure.
        text = part(original, proc)
        body = part(pared, proc)
        require(old in body, f'{name} is not a body mutation')
        reject(w, name, header + edit(text, old, new), code)
        if code == 'E83':
            continue  # never execute the out-of-bounds case
        if proc not in entries:
            entries[proc] = entry(body, proc, proc)
        entries[name] = entry(edit(body, old, new), proc, name)
    # This independent fixture does not assume that an arbitrary induction
    # state is necessarily reachable in the concrete solver.
    execute(w, header + '\n\n'.join(entries.values()), folder)


if __name__ == '__main__':
    with TemporaryDirectory() as work, group_claims(8):
        for width in (32, 64):
            audit(width, Path(work))
