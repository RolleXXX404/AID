"""Verify the caller and the fold independently, then exercise the complete grid."""

from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import TARGETS, emit_bundle
from check import compile_source
from objectinfo import require
from proof_profile import Session
from sumsq import require_sumsq
from verification.c11 import exercise
from verification.frontend import ROOT, OUT, checked_ir
from verification.native import native_target

sys.path.insert(0, str(ROOT / 'tests'))
from test_components import BAD_FOLD, SOURCE, changes


def parity():
    commands = [
        [sys.executable, '-B', ROOT / 'aidc.py'],
        [OUT / 'debug/aidc-rs'],
        [OUT / 'release/aidc-rs'],
    ]
    baseline = {}
    for cmd in commands:
        for group in (1, 8):

            def invoke(source):
                return subprocess.run(
                    [
                        *cmd,
                        'prove',
                        '-',
                        '--group-claims',
                        str(group),
                        '--diagnostic-format=json',
                        '--require-sumsq',
                        'norm2',
                    ],
                    capture_output=True,
                    input=source.encode(),
                    timeout=90,
                )

            original = invoke(SOURCE)
            require(original.returncode == 0 and not original.stderr, str(original.stderr[:200]))
            rows = json.loads(original.stdout)
            proof = [{k: v for k, v in row.items() if k not in ('exits', 'query_sha256')} for row in rows]
            require(
                [v['procedure'] for v in rows] == ['norm2', 'displacement', 'distance_squared'],
                'wrong names',
            )
            require(
                rows[0]['sumsq']['elements'] == 2 and rows[0]['sumsq']['order'] == 'ascending',
                'missing fold',
            )
            require(rows[1]['entry_requirements'] == 2 and rows[1]['entry_sat'] is True, 'missing entry')
            require(rows[2]['call_checks'] == 2 and rows[2]['entry_sat'] is None, 'missing obligations')
            require(proof == baseline.setdefault(group, proof), 'mismatched proof metadata')
            for text, clause in [*changes(), (BAD_FOLD, None)]:
                result = invoke(text)
                require(result.returncode == 1 and not result.stdout, 'change reported as proved')
                err = json.loads(result.stderr)
                if clause is None:
                    require(err['code'] == 'E73', 'fold not rejected')
                else:
                    require(err['code'] == 'E76', f'{err["code"]} instead of E76')
                    witness = err['counterexample']
                    require(
                        (witness['cause'], witness['condition'], witness['callee'])
                        == ('false', clause, 'displacement'),
                        'wrong failed component',
                    )
            print(
                'PASS',
                'python' if len(cmd) > 1 else Path(cmd[0]).parent.name,
                'group',
                group,
                'input 2, call 2, fold 2, E76 x4 and E73',
                flush=True,
            )


def machine(folder):
    for target in TARGETS:
        m = compile_source(SOURCE, target)
        require_sumsq(m, ['norm2'])
        ir = checked_ir(SOURCE, m, True, require_sumsq=['norm2'])
        (folder / 'components.h').write_text(interface(m, 'target-c'), encoding='ascii')
        for level in range(4):
            obj = emit_bundle(ir, target, level, no_builtins=True)['obj']
            filename = folder / 'distance.o'
            filename.write_bytes(obj)
            exercise(
                folder,
                target,
                [filename],
                True,
                native_target(),
                driver=Path(__file__).with_suffix('.c'),
                fp=True,
            )
            print(
                'PASS',
                target,
                level,
                '1048576 ordered pairs and 12 invalid pairs',
                len(obj),
                sha256(obj).hexdigest(),
                flush=True,
            )


if __name__ == '__main__':
    parity()
    with Session(), TemporaryDirectory() as work:
        machine(Path(work))
