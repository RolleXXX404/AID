"""Compose named output guarantees for the pinned arm -> bus -> quantize pipeline."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import emit_bundle, SIMD_FEATURES
from audit import closed
from check import compile_with_proofs
from model import run
from mutation_model import arguments
from mutation_sites import Body
from postcheck import render_clause
from syntax import Parser
from objectinfo import require
from semantic_verify import checked
from verification.frontend import checked_ir
from verification.lumen import output, digest
from verification.lumen.execution import run as invoke
from verification.native import native_target
from verification.onair import case
from verification.proof import z3_api
from verification.research.matrix.compiler import build
from verification.research.matrix.agreement import Rejected
from verification.vector.equivalence import Query, bv, run as prove

HERE = Path(__file__).parent
PLAN = 'arm.accepted_plan'
WIDE = 'bus.bounded_words'
BOUND = 16776960


def obligations():
    q = Query()
    sample = q.input('sample', 16)
    q.input('weight', 9)
    q.lines.append(f'(assert (bvule weight {bv(256, 9)}))')
    g = '((_ zero_extend 23) weight)'
    value = q.term(f'(bvmul ((_ zero_extend 16) {sample}) {g})', 32)
    q.failures.append(f'(bvugt {value} (bvmul {bv(65535, 32)} {g}))')
    q.failures.append(f'(bvugt (bvmul {bv(65535, 32)} {g}) {bv(BOUND, 32)})')
    yield 'weighted-word', q.query()
    # Apply this step three times. The accumulated left bound is at most
    # 3*BOUND, so neither the partial sum nor its upper bound can wrap.
    q = Query()
    for arg, capacity in [('a', 3 * BOUND), ('b', BOUND)]:
        q.input(arg, 32)
        q.input(arg + 'max', 32)
        q.lines.append(f'(assert (bvule {arg} {arg}max))')
        q.lines.append(f'(assert (bvule {arg}max {bv(capacity, 32)}))')
    q.failures.extend(
        ['(bvult (bvadd a b) a)', '(bvult (bvadd amax bmax) amax)', '(bvugt (bvadd a b) (bvadd amax bmax))']
    )
    yield 'accumulate', q.query()
    # The equal weighted sums are exact at these bounds. Test the modular
    # identity independently from the inequalities on the four words.
    q = Query()
    sums = [bv(0, 32), bv(0, 32)]
    for i in range(4):
        g = q.input(f'g{i}', 32)
        value = f'(bvmul {bv(65535, 32)} {g})'
        sums = [q.term(f'(bvadd {s} {v})', 32) for s, v in zip(sums, (g, value), strict=True)]
    q.equal(sums[1], f'(bvmul {bv(65535, 32)} {sums[0]})')
    yield (
        'distribute',
        q.query().replace(
            '(check-sat)',
            '(check-sat-using (then (using-params simplify :som true :bv-sort-ac true) qfbv))',
        ),
    )
    q = Query()
    total = q.input('total', 32)
    products = q.input('products', 32)
    q.lines.append(f'(assert (bvule {total} {bv(256, 32)}))')
    q.lines.append(f'(assert (bvule {products} (bvmul {bv(65535, 32)} {total})))')
    pad = q.term(f'(bvmul (bvsub {bv(256, 32)} {total}) {bv(32768, 32)})', 32)
    q.failures.append(f'(bvugt {pad} {bv(8388608, 32)})')
    q.failures.append(f'(bvugt (bvadd {products} {pad}) {bv(BOUND, 32)})')
    yield WIDE, q.query()
    q = Query()
    q.input('x', 32)
    q.lines.append(f'(assert (bvule x {bv(BOUND, 32)}))')
    adjusted = q.term(f'(bvadd x {bv(128, 32)})', 32)
    q.failures.extend([f'(bvult {adjusted} x)', f'(bvugt (bvlshr {adjusted} {bv(8, 32)}) {bv(65535, 32)})'])
    yield 'quantize.output', q.query()


def add_contracts(source, name, items, target, *, existing=False):
    mod, original = compile_with_proofs(source, target)
    at = Body(source, mod, name).opening
    extended = source[:at] + ' ensures [\n' + ',\n'.join(items) + '\n] ' + source[at:]
    if existing:
        # A link must identify the exact assertions already proved by the
        # producer. Compare parsed clauses, without trusting source line numbers.
        original_fn = mod.exports[name]
        verified = [render_clause(c, original_fn) for c in original_fn.ensures]
        wanted = Parser(extended).module()[0]
        matches = []
        for expr in wanted.ensures[-len(items) :]:
            canonical = render_clause(expr, wanted)
            require(verified.count(canonical) == 1, 'missing or ambiguous producer guarantee')
            matches.append(verified.index(canonical) + 1)
        checked_ir(source, mod, True)
        return mod, matches, original[0]
    other, verified = compile_with_proofs(extended, target)
    require(
        checked_ir(extended, other, True) == checked_ir(source, mod, True), 'extra checks affected code'
    )
    require(verified[0].conditions == original[0].conditions + len(items), 'wrong added checks')
    return mod, [verified[0].conditions], verified[0]


def compose(read, target):
    policy = read('aid/policy.aid')
    required = [f'result == 0 => dst[{k}] == g[{k}] && dst[{k}] <= 256' for k in range(16)]
    required.append('result == 0 => dst[15] == 0')
    for j in range(4):
        total = ' + '.join(f'g[{4 * i + j}]' for i in range(4))
        required.append(f'result == 0 => ({total}) <= 256 && dst[{16 + j}] == (256 - ({total})) * 32768')
    arm, links, proof = add_contracts(policy, 'arm', required, target, existing=True)
    result = run(arm, 'arm', [[0] * 20, [0] * 16, 0])
    require(
        result['result'] == 0 and result['objects']['dst'][16:] == [8388608] * 4, 'empty plan not reachable'
    )
    source = read('aid/pcm.aid')
    domain = ' && '.join(f'x[{k}] <= {BOUND}' for k in range(16))
    quant, qlinks, qproof = add_contracts(source, 'quantize', [domain + ' => result == 0'], target)
    # This candidate still meets the signature and the usual word widths.
    for j in range(16, 20):
        wrong = policy.replace('return 0;', f'dst[{j}]=0; return 0;')
        _, err, diagnostics = checked(wrong, target, True)
        require(err and err.code == 'E72', 'missing altered padding')
        for evidence in diagnostics.values():
            model = evidence['counterexample']
            args = arguments(arm.procs['arm'], model['inputs'], {})
            correct = run(arm, 'arm', args)
            require(
                correct['result'] == 0 and correct['objects']['dst'][j] != 0, 'irrelevant counterexample'
            )
    print(
        f'PASS {PLAN}: {proof.conditions} claims, quantize: {qproof.conditions} claims, 4 padding edits and 8 replays',
        flush=True,
    )
    return (
        arm,
        quant,
        dict(
            plan=dict(name=PLAN, proof=digest(proof.query.encode()), words=20, claims=links),
            wide=dict(name=WIDE, requires=PLAN, words=16, maximum=BOUND),
            quantize=dict(requires=WIDE, proof=digest(qproof.query.encode()), claims=qlinks),
        ),
    )


def bus_law(checked):
    law = checked.spec.law
    require(law.axes == dict(Tick=4, Src=4, Dst=4) and law.status == 32, 'wrong mixer shape')
    expected = [
        ('pcm', 'loan', ('Tick', 'Src')),
        ('gain', 'loan', ('Src', 'Dst')),
        ('pad', 'loan', ('Dst',)),
        ('wide', 'edit', ('Tick', 'Dst')),
    ]
    require(
        [(v.name, v.mode, v.axes) for v in law.views.values()] == expected
        and all(v.width == 32 for v in law.views.values()),
        'wrong mixer interface',
    )
    require(
        [(g.checks, g.code) for g in law.guards]
        == [((('pcm', '<=', 65535),), 1), ((('gain', '<=', 256),), 2), ((('pad', '<=', 8388608),), 3)],
        'admission changed',
    )
    require(len(checked.spec.cells) == 16, 'missing mixer output')
    for i, c in enumerate(checked.spec.cells):
        tick, column = divmod(i, 4)
        terms = ' '.join(f'pcm@{tick * 4 + s} gain@{s * 4 + column} *' for s in range(4))
        require(
            (c.name, c.index, c.value.postfix()) == ('wide', i, terms + f' sum:4 pad@{column} +'),
            'the bound belongs to a different formula',
        )
        require(c.value.high < 2**32, 'intermediate sum overflow')


def clients(work):
    prefix = 'mod plan;fn main(){let mut p=plan::arm(&[[0;4];4],0).unwrap();'
    edit = 'let mut x=[[0;4];4];let token=p.mix(&[[0;4];4],&mut x).unwrap();x[0][0]=42;token.quantize(&mut [[0;4];4]).unwrap();'
    for body, code in [('p.pad[0]=1;', 'E0616'), ('p.gain[3][3]=7;', 'E0616'), (edit, 'E0506')]:
        (work / 'negative.rs').write_text(prefix + body + '}')
        out = subprocess.run(
            ['rustc', '--edition=2024', '--emit=metadata', '--error-format=json', 'negative.rs'],
            cwd=work,
            capture_output=True,
            timeout=60,
        )
        errors = [json.loads(line) for line in out.stderr.splitlines()]
        require(
            out.returncode != 0
            and [e['code']['code'] for e in errors if e.get('level') == 'error' and e.get('code')]
            == [code],
            f'bad client control for {code}',
        )
    print('PASS 3 compile-time controls: pad, gain, scratch before quantization', flush=True)


def profile(read):
    src = read('aid/bus.matrix')
    features = {}
    for name, (target, _) in SIMD_FEATURES.items():
        check, files = build(src, target=target, profile=name, opt=3, schedule='tile', strict=True)
        bus_law(check)
        flags = features[name] = json.loads(files['matrix.json'])['vectorization']
        packed = flags['object_status'] == 'packed'
        active = flags['math_ir_operations'] > 0
        require(flags['math_and_object'] == (packed and active), 'different SIMD indicators')
        if packed and not active:
            try:
                build(src, target=target, profile=name, opt=3, schedule='tile', require_simd=True)
            except Rejected as ex:
                require(ex.code == 'M11', 'wrong SIMD refusal')
            else:
                raise ValueError('vectorized guards authorized packed mathematics')
        print(
            f'PASS {target} {name} Math={flags["math_ir_operations"]} object={flags["object_status"]}',
            flush=True,
        )
    return features


def verify(work, read):
    lib = z3_api()
    lemmas = {}
    for key, query in obligations():
        lemmas[key] = dict(bytes=len(query), sha256=digest(query.encode()), ns=prove(lib, query))
    print(
        'PASS 5 QF_BV links: weighted sample, accumulation, distributivity, budget and rounding', flush=True
    )
    target = native_target()
    arm, quant, links = compose(read, target)
    features = profile(read)
    for name, module in [('arm', arm), ('quantize', quant)]:
        (work / f'{name}.rs').write_text(interface(module, 'rust'))
    for name in ('plan.rs', 'plan_cases.rs'):
        (work / name).write_bytes((HERE / name).read_bytes())
    for level in range(4):
        matrix, files = build(
            read('aid/bus.matrix'), target=target, opt=level, schedule='tile', strict=True
        )
        bus_law(matrix)
        (work / 'bus.rs').write_bytes(files['binding.rs'])
        if level == 0:
            clients(work)
        objects = []
        for key, data in [
            ('arm', emit_bundle(arm.ir, target, level)['obj']),
            ('quantize', emit_bundle(quant.ir, target, level)['obj']),
            ('bus', files['module.o']),
        ]:
            closed(data, target=target, opt=level)
            (work / f'{key}.o').write_bytes(data)
            objects += ['-C', f'link-arg={key}.o']
        invoke(
            work, 'rustc', '--edition=2024', '-D', 'warnings', '-O', 'plan_cases.rs', *objects, '-o', 'plan'
        )
        answer = invoke(work, work / 'plan').decode().strip()
        require(answer.startswith('PASS 4096 full mixes'), 'incomplete driver')
        print(f'O{level}', answer, flush=True)
    return dict(host=target, links=links, lemmas=lemmas, simd=features)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('onair', type=Path)
    parser.add_argument('--json', type=Path, required=True)
    args = parser.parse_args()
    output(args.json, args.onair)
    with TemporaryDirectory() as name:
        report = verify(Path(name), case(args.onair))
    with args.json.open('x') as out:
        json.dump(report, out, sort_keys=True, indent=2)
        out.write('\n')


if __name__ == '__main__':
    main()
