"""Pin the external Front example, test its multi-exit seed contract and a no-store version.

Only digest-checked AID sources are read. External drivers run separately.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from time import perf_counter_ns

from aidllvm import TARGETS, emit_bundle
from check import compile_source, compile_with_proofs
from model import run
from objectinfo import require
from postcheck import group_claims
from syntax import AidError
from verification.frontend import RUST, checked_ir

INPUTS = {
    'src/gas.aid': '2429c4c02da82bb67ada86222f37d024002b038f76c54f31ad92438b2cec380a',
    'build/f32.aid': '3640169d54f747b25eb6c1d0a0332e7bcd9c768587beec52d5140a5ed93f48f7',
    'src/clock.aid': 'bab6fc4f75ad2c67fc75024162eb78aac6bad8d03782b7cc303e8e53ad652967',
    'src/sod.aid': '4ed63544f05ff8e515f9ac98ee7a7830a88d2f6c3977e4ac13b986acd59a9670',
    'experiments/seed-early-double.aid': '0aace90b4aa2f427160cb6f0381c0c926956ccf1c265eab9dd374cc15b31a5ed',
    'experiments/seed-original-double.aid': '4a5c7d97229c2805d4c480fa56265edc78660dc1ead32203ad7b32254bc6a2e3',
}


def read(root, name):
    data = (root / name).read_bytes()
    require(sha256(data).hexdigest() == INPUTS[name], f'unknown Front source {name}')
    return data.decode('utf-8')


def no_write(text):
    prefix, tail = text.split('result != Seed.Ok =>', 1)
    return prefix + 'result != Seed.Ok => unwritten(dst)\n    ] {' + tail.split('] {', 1)[1]


def mutation(text):
    mark = 'else return Seed.BadMotion;'
    require(text.count(mark) == 2, 'seed shape changed')
    return text.replace(mark, 'else {dst.p=0.0; return Seed.BadMotion;}', 1)


def witness(text):
    head, tail = text.split('ensures', 1)
    bare = head + '{' + tail.split('] {', 1)[1]
    module = compile_source(bare)
    old = dict.fromkeys(('rho', 'u', 'v', 'p', 'ink', 'mx', 'my', 'energy', 'dye'), 1.0)
    result = run(module, 'seed', [1.0, 1001.0, 0.0, 1.0, 0.0, old])
    require(
        result['result'] == 2
        and result['objects']['dst']['p'] == 0.0
        and result['events'] == [['store', 'dst', 'p']],
        'early write did not reproduce',
    )
    print('PASS manual witness r=1 u=1001 v=0 p=1 q=0 BadMotion dst.p 1 -> 0', flush=True)


def check(src, group):
    start = perf_counter_ns()
    with group_claims(group):
        try:
            compile_source(src, 'wasm32')
        except AidError as ex:
            code = ex.code
            if code == 'E72':
                require(
                    ex.counterexample['cause'] == 'false' and 'postcondition 3' in ex.message,
                    'different Python failure',
                )
        else:
            code = 'OK'
    elapsed = (perf_counter_ns() - start) / 1e6
    start = perf_counter_ns()
    result = subprocess.run(
        [RUST, 'check', '-', '--diagnostic-format=json', '--target', 'wasm32', f'--group-claims={group}'],
        input=src.encode(),
        capture_output=True,
        timeout=60,
    )
    took = (perf_counter_ns() - start) / 1e6
    rs = 'OK'
    if result.returncode:
        d = json.loads(result.stderr)
        rs = d['code']
        if rs == 'E72':
            require(
                d['counterexample']['cause'] == 'false' and 'postcondition 3' in d['message'],
                'different Rust failure',
            )
    print(f'Python {code} {elapsed:.3f} ms Rust {rs} {took:.3f} ms', flush=True)
    return code, rs


def verify(root, cross):
    for name, file in (('f64', 'src/gas.aid'), ('f32', 'build/f32.aid')):
        original = read(root, file).split('// Quantize', 1)[0]
        bad = mutation(original)
        if name == 'f64':
            for key, expected in [('early', bad), ('original', original)]:
                require(
                    read(root, f'experiments/seed-{key}-double.aid').strip() == expected.strip(),
                    'different seed',
                )
        print(name, flush=True)
        witness(bad)
        for group in (1, 8):
            for variant, source in (('value', original), ('unwritten', no_write(original))):
                for label, text, expected in [
                    ('original', source, 'OK'),
                    ('early', mutation(source), 'E72'),
                ]:
                    print(f'{label} {name} group={group} {variant}', end=' ', flush=True)
                    require(
                        check(text, group) == (expected, expected), 'unproved or different seed outcome'
                    )
                with group_claims(group):
                    _, proofs = compile_with_proofs(source, 'wasm32')
                    p = next(x for x in proofs if x.procedure == 'seed')
                    print(
                        f'{name} group={group} {variant} Python {len(p.query)} bytes, '
                        f'{p.query.count("(check-sat")} queries',
                        flush=True,
                    )
        if cross:
            for target in TARGETS:
                with group_claims(8):
                    before = checked_ir(original, compile_source(original, target), True)
                    newer = no_write(original)
                    after = checked_ir(newer, compile_source(newer, target), True)
                require(before == after, 'changed executable instructions')
                for level in range(4):
                    require(
                        emit_bundle(before, target, level) == emit_bundle(after, target, level),
                        'changed objects',
                    )
                print(f'PASS {name} {target} same IR/assembly/object O0-O3', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('front', type=Path)
    parser.add_argument('--cross', action='store_true')
    args = parser.parse_args()
    verify(args.front, args.cross)


if __name__ == '__main__':
    main()
