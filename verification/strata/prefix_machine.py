"""Negative controls on the accumulator and target C calls with two physical banks."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from abi import interface
from abi_peer import compare
from aidllvm import emit_bundle
from audit import closed
from check import compile_source
from mutation_model import confirm_violation, replay_rejection
from mutation_sites import Body
from objectinfo import inspect_wasm, require
from semantic_verify import checked
from verification.frontend import checked_ir
from verification.native import native_target
from verification.strata import TARGETS
from verification.strata.c_bindings import exercise
from verification.strata.prefix import SOURCE


def negative(source, original):
    for proc, old, new in (
        ('append_row', 'guard (state[band] & bit)==0 else return 3;', ''),
        ('append_row', 'row[5]!=0 { state', 'row[5]==0 { state'),
        ('append_row', 'state[j] |= bit', 'state[j] = bit'),
        ('seal_set', 'guard state[25]==total else return 1;', ''),
        ('seal_set', 'guard state[24]==declared else return 1;', ''),
        ('seal_set', 'choice[0]=active^1;', 'choice[0]=active;'),
    ):
        require(source.count(old) == 1, 'mutation anchor changed')
        changed = source.replace(old, new)
        body = Body(source, original, proc)
        _, err, frontends = checked(changed, original.target, True)
        require(err is not None and err.code == 'E72', 'broken stage accepted')
        m = compile_source(body.interpreted_source(changed), original.target)
        for tool, diagnostic in frontends.items():
            c = diagnostic['counterexample']
            pair = replay_rejection(original, m, proc, c)
            require(pair['changed'] and c['cause'] == 'false', f'{tool}: unchanged or undefined')
            err.counterexample = c
            confirm_violation(changed, original, proc, err, pair['input'])
        print(
            f'PASS {proc} E72 condition {err.counterexample["condition"]}, two concrete replays', flush=True
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cross', action='store_true')
    args = parser.parse_args()
    source = SOURCE.read_text(encoding='ascii')
    original = compile_source(source)
    negative(source, original)
    baseline = interface(original)
    with TemporaryDirectory() as work:
        for target in TARGETS:
            module = compile_source(source, target)
            compare(module, baseline)
            raw = checked_ir(source, module, True)
            folder = Path(work) / target
            folder.mkdir()
            (folder / 'prefix.h').write_text(interface(module, 'target-c'), encoding='ascii')
            obj = folder / 'prefix.o'
            for opt in range(4):
                normal = emit_bundle(raw, target, opt)
                selected = emit_bundle(raw, target, opt, no_builtins=True)
                blob = selected['obj']
                require(
                    b'"no-builtins"' in selected['ir'] and b'memset' not in selected['ir'],
                    'unexpected runtime dependency in target IR',
                )
                if target != 'wasm32':
                    closed(blob, target=target, opt=opt)
                else:
                    require(
                        [i['name'] for i in inspect_wasm(blob)['imports']] == ['__linear_memory'],
                        'unexpected guest dependency',
                    )
                obj.write_bytes(blob)
                print(
                    f'{target} O{opt} default {len(normal["obj"])} bytes, no-builtins {len(blob)} bytes',
                    flush=True,
                )
                exercise(
                    folder,
                    target,
                    [obj],
                    args.cross,
                    native_target(),
                    driver=SOURCE.with_name('prefix_driver.c'),
                )
    print(
        'PASS 384 sizes, every early seal, 47 boundary duplicates, wrong count, invalid final cell and next valid bank'
    )


if __name__ == '__main__':
    main()
