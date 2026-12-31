"""Reduce the existing FrameGate and modular-call archives only after normal replay."""

from copy import deepcopy
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from objectinfo import require
from semantic_verify import replay
from tool_reports import parse, same
from verification.frontend import ROOT

LOGS = Path(__file__).with_name('logs')
SAMPLES = {
    '2026-12-28-framegate': ('different', 7),
    '2026-12-28-framegate-history': ('contract_rejected', 7),
    '2026-12-29-module-e76': ('contract_rejected', 1),
    '2026-12-29-module-alias-e76': ('contract_rejected', 1),
}


def main():
    with TemporaryDirectory() as work:
        for name, (expected, count) in SAMPLES.items():
            src = LOGS / (name + '.json')
            raw = src.read_bytes()
            archive = parse(raw)
            original = deepcopy(archive)
            require(len(archive['mutations']) == count, 'missing mutation')
            for item in archive['mutations']:
                key = item['id']
                review = replay(archive, key, rust=True, shrink_budget=512)
                result = review['reduction']
                search = result['search']
                case = result['reduced']
                require(
                    review['verified'] and review['classification'] == expected, 'original decision lost'
                )
                require(search['status'] == 'local' and search['attempts'] <= 512, 'inconclusive reduction')
                require(archive == original and raw == src.read_bytes(), 'modified archive')
                if expected == 'different':
                    require(
                        case['changed'] == item['witness']['changed'] and case['difference'],
                        'lost difference',
                    )
                else:
                    before = item['counterexamples']['python']['recheck']
                    require(
                        all(case['recheck'][x] == before[x] for x in ('logic', 'condition', 'cause')),
                        'wrong pinned obligation',
                    )
                    if case['code'] == 'E76':
                        require(
                            'mutant' not in case and case['arguments'] == {'n': '4'},
                            'invalid call replayed',
                        )
                if key in ('M0001', 'buffer'):
                    output = Path(work) / (name + '.json')
                    cmd = [
                        ROOT / 'aid',
                        'replay',
                        src,
                        '--rust',
                        '--case',
                        key,
                        '--shrink',
                        '512',
                        '-o',
                        output,
                    ]
                    proc = subprocess.run(cmd, capture_output=True, timeout=240)
                    require(
                        proc.returncode == 0 and not proc.stderr and not proc.stdout, 'CLI reduction failed'
                    )
                    require(same(json.loads(output.read_bytes()), review), 'CLI replay changed evidence')
                print(
                    name,
                    key,
                    expected,
                    case.get('code', 'two accepted bodies'),
                    search['attempts'],
                    'trials',
                    search['accepted'],
                    'accepted',
                    flush=True,
                )
                print(json.dumps(result, separators=(',', ':')), flush=True)
    print('PASS 16 archived witnesses, 16 verified reductions and four independent CLI replays')


if __name__ == '__main__':
    main()
