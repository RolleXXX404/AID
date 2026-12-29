"""Build the opt-in Rust typestate adapter only for the pinned, verified stream ledger."""

import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import emit_bundle
from audit import closed
from check import compile_with_proofs
from model import run
from mutation_model import arguments
from mutation_sites import Body
from objectinfo import require
from semantic_verify import checked
from verification.frontend import checked_ir
from verification.lumen import case, digest, output
from verification.lumen.execution import run as invoke
from verification.native import native_target

HERE = Path(__file__).resolve().parent
RESUME = 'old(s.phase) == 3 && old(s.waiting) == 0'
STEP = 'epoch == old(s.epoch) && old(s.phase) == 3 && old(s.waiting) == 1'
# Sufficient conditions for progress, not inferred from the implementation.
REQUIRED = {
    'connect_stream': [
        'epoch > old(s.epoch) && (old(s.phase) == 0 || old(s.phase) == 4) => result == 1',
        'result == 0 => s.frame == old(s.frame) && s.waiting == old(s.waiting) && s.left == old(s.left) && s.sent == old(s.sent)',
    ],
    'begin_frame': [
        '(old(s.phase) == 2 || (old(s.phase) == 1 && coverage == 300)) && id > old(s.last) && commands > 0 && commands <= coverage && coverage <= 300 => result == 1',
        'result == 1 => s.left <= 300 && s.frame > s.last',
    ],
    'request_next': [
        's.epoch == old(s.epoch) && s.frame == old(s.frame) && s.phase == old(s.phase)',
        f'{RESUME} && old(s.left) > 0 => result == 1',
        f'{RESUME} && old(s.left) == 0 && old(s.sent) > 0 => result == 2',
        'result == 0 => s.waiting == old(s.waiting)',
    ],
    'answer': [
        f'{STEP} && old(s.left) > 0 && old(s.sent) < 300 && status == 1 => result == Answer.Continue',
        'result == Answer.Shown => s.sent == old(s.sent) && s.left == 0',
        'result == Answer.Broken => s.last == old(s.last)',
        'epoch != old(s.epoch) => result == Answer.Ignored && s.left == old(s.left) && s.sent == old(s.sent) && s.waiting == old(s.waiting)',
    ],
}


def strengthen(source, module):
    additions = []
    require(set(module.exports) == set(REQUIRED), 'unexpected stream interface')
    for proc, clauses in REQUIRED.items():
        opening = Body(source, module, proc).opening
        additions.append((opening, ' ensures [\n' + ',\n'.join(clauses) + '\n] '))
    for index, block in sorted(additions, reverse=True):
        source = source[:index] + block + source[index:]
    return source


def ledger(source, target):
    mod, initial = compile_with_proofs(source, target)
    raw = checked_ir(source, mod, True)
    stronger = strengthen(source, mod)
    checked_module, augmented = compile_with_proofs(stronger, target)
    require(raw == checked_ir(stronger, checked_module, True), 'observer changed the ABI or executable IR')
    old = sum(p.conditions for p in initial)
    new = sum(p.conditions for p in augmented)
    require(new == old + sum(map(len, REQUIRED.values())), 'missing transition clauses')
    # The original contract does not cover the identity of the waiting frame.
    for field in ('epoch', 'frame', 'phase'):
        place = 's.waiting = 1;'
        edit = f's.{field} = 0; ' + place
        require(source.count(place) == 1, 'unexpected request state update')
        mutant, err, _ = checked(source.replace(place, edit), target, True)
        require(err is None, 'control is already covered by the original postconditions')
        _, err, frontends = checked(stronger.replace(place, edit), target, True)
        require(err and err.code == 'E72', 'missing transition validation')
        for answer in frontends.values():
            witness = answer['counterexample']
            require(witness['cause'] == 'false' and witness['condition'] == 7, 'wrong transition clause')
            args = arguments(mutant.exports['request_next'], witness['inputs'], {})
            observed = run(mutant, 'request_next', args)
            require(
                observed['result'] == 1 and observed['objects']['s'][field] != args[0][field],
                'transition identity mutation failed replay',
            )
    print(
        f'PASS both frontends: {old} original, {new} strengthened, same IR, 3 identity mutations now rejected',
        flush=True,
    )
    return (
        raw,
        mod,
        dict(
            original=old,
            strengthened=new,
            source_sha256=digest(source.encode()),
            contract_sha256=digest(stronger.encode()),
            raw_sha256=digest(raw.encode()),
        ),
    )


def raw_control(module):
    state = dict(epoch=7, phase=3, last=8, frame=9, left=2, waiting=0, sent=0)

    def step(proc, *args):
        nonlocal state
        answer = run(module, proc, [state, *args])
        state = answer['objects']['s']
        return answer['result']

    require(step('request_next') == 1 and step('answer', 7, 1) == 1 and state['left'] == 1, 'first command')
    require(
        step('request_next') == 1 and step('answer', 7, 1) == 1 and state['left'] == 0,
        'duplicate became distinguishable',
    )
    print(
        'CONTROL raw ABI cannot distinguish a duplicate unnumbered success within the same epoch',
        flush=True,
    )


def invalid_clients(folder):
    pending = (
        'let sending=first.begin_full(1,1,300).ok().unwrap();let (p,t)=sending.request_next().unwrap();'
    )
    broken = pending + 'let b=p.lost().unwrap();'
    tests = [
        ('second request', pending + 'let _=p.request_next();', 'E0599'),
        ('moved sender', pending + 'let _=sending.request_next();', 'E0382'),
        ('early answer', pending + 'let _=sending.answer(t,1);', 'E0599'),
        ('delta after loss', broken + 'let _=b.begin_delta(2,1,1);', 'E0599'),
        ('delta before full', 'let _=first.begin_delta(1,1,1);', 'E0599'),
        ('moved reply', pending + 'let _=p.answer(t,1);let _=p.answer(t,1);', 'E0382'),
        (
            'other connection',
            pending
            + 'let _=with_stream(1,|first|{'
            + pending.replace('(p,t)', '(q,u)')
            + 'let _=q.answer(t,1);});',
            'E0521',
        ),
        ('raw state', 'let _=first.state;', 'E0616'),
    ]
    for name, body, code in tests:
        src = 'mod session; use session::*; fn main(){let _=with_stream(1,|first|{' + body + '});}'
        (folder / 'reject.rs').write_text(src)
        result = subprocess.run(
            ['rustc', '--edition=2024', '--emit=metadata', '--error-format=json', 'reject.rs'],
            cwd=folder,
            capture_output=True,
            timeout=60,
        )
        diagnostics = [json.loads(line) for line in result.stderr.splitlines()]
        errors = [x['code']['code'] for x in diagnostics if x.get('level') == 'error' and x.get('code')]
        require(
            result.returncode != 0 and errors and set(errors) == {code},
            f'unexpected Rust status for {name}: {errors}',
        )
    print(
        f'PASS {len(tests)} invalid Rust clients rejected with expected type, ownership and privacy diagnostics',
        flush=True,
    )


def check_binding(work, adapter):
    # Neither a frame number nor a command index is part of the one-byte
    # answer. Dropping either comparison must break the stale-ticket tests.
    for field in ('frame', 'sent'):
        subject = f'self.state.{field},'
        before, pending = adapter.split("impl<'id> Session<'id, Waiting> {")
        require(pending.count(subject) == 1, 'ambiguous ticket comparison')
        replacement = 'ticket.' + ('frame' if field == 'frame' else 'position') + ','
        (work / 'session.rs').write_text(
            before + "impl<'id> Session<'id, Waiting> {" + pending.replace(subject, replacement)
        )
        invoke(
            work,
            'rustc',
            '--edition=2024',
            '-O',
            'session_cases.rs',
            '-C',
            'link-arg=stream.o',
            '-o',
            'weak',
        )
        result = subprocess.run([work / 'weak'], cwd=work, capture_output=True, timeout=60)
        require(
            result.returncode != 0 and b'stale answer changed phase' in result.stderr,
            'false negative in stale answer test',
        )
    (work / 'session.rs').write_text(adapter)
    print(
        'PASS 2 negative Rust controls: missing frame or position check breaks the host replay', flush=True
    )


def generate(root, dest):
    output(dest, root)
    target = native_target()
    raw, mod, details = ledger(case(root)('aid/stream.aid'), target)
    raw_control(mod)
    files = {
        'stream.rs': interface(mod, 'rust').encode(),
        'session.rs': (HERE / 'session.rs').read_bytes(),
        'session_cases.rs': (HERE / 'session_cases.rs').read_bytes(),
    }
    with TemporaryDirectory() as name:
        work = Path(name)
        for key, data in files.items():
            (work / key).write_bytes(data)
        invalid_clients(work)
        for level in range(4):
            obj = emit_bundle(raw, target, level)['obj']
            closed(obj, target=target, opt=level)
            (work / 'stream.o').write_bytes(obj)
            invoke(
                work,
                'rustc',
                '--edition=2024',
                '-D',
                'warnings',
                '-O',
                'session_cases.rs',
                '-C',
                'link-arg=stream.o',
                '-o',
                'client',
            )
            result = invoke(work, work / 'client').decode().strip()
            require(
                result.startswith('PASS 300 full and delta pairs, 1312 losses or errors'),
                'missing scenarios',
            )
            print(f'O{level} {result}', flush=True)
            if level == 2:
                files['stream.o'] = obj
                check_binding(work, files['session.rs'].decode())
    if dest is not None:
        files['report.json'] = (
            json.dumps(dict(**details, target=target, level=2), indent=2) + '\n'
        ).encode()
        files['SHA256SUMS'] = ''.join(
            f'{digest(data)}  {key}\n' for key, data in sorted(files.items())
        ).encode()
        dest.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=dest.parent, prefix='.lumen-') as name:
            folder = Path(name)
            for key, data in files.items():
                (folder / key).write_bytes(data)
            folder.rename(dest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lumen', type=Path)
    parser.add_argument(
        '-o', '--out', type=Path, help='optional new directory for the tested O2 adapter and example'
    )
    args = parser.parse_args()
    generate(args.lumen, args.out)


if __name__ == '__main__':
    main()
