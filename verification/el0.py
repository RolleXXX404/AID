"""Link the IPC probe into a disposable aid-init and check actual QEMU reports."""
from __future__ import annotations

import json
from pathlib import Path
import re
import shutil
import subprocess

from verification.ipc_elf import check_elf, extract_init

HERE = Path(__file__).resolve().parent
MATRIX = (1, 2, 4, 8, 12)
MARKER = 'AID Language IPC OK 262144'
HOOK = '''    t.check(
        "AID Language IPC",
        aid_language::compare() == Ok(aid_language::EXPECTED)
            && ok(write(log, "''' + MARKER + '''")),
    );
'''


def install_probe(core: Path, obj: Path):
    init = core / 'user/init'
    main = init / 'src/main.rs'
    code = main.read_text(encoding='utf-8')
    point = '    extended::test(&mut t, log, clock, proc_h, ctl_h, main_core);'
    if code.count(point) != 1 or code.count('mod extended;') != 1 or (init/'build.rs').exists():
        raise ValueError('unexpected aid-init layout')
    code = code.replace('mod extended;', 'mod aid_language;\nmod extended;')
    main.write_text(code.replace(point, HOOK + point), encoding='utf-8')
    shutil.copyfile(HERE / 'core/ipc.rs', init / 'src/aid_language.rs')
    shutil.copyfile(HERE / 'core/build.rs', init / 'build.rs')
    shutil.copyfile(obj, init / 'ipc.o')


def check_report(report: dict, smp: int) -> int:
    if report['command'] != 'run' or report['status'] != 'ok' or report['exit_code'] != 0:
        raise ValueError('aidctl did not report a successful run')
    data = report['data']
    if data['exit_code'] != 0 or data['timed_out'] or data['done']['status'] != 'ok':
        raise ValueError('guest failed or timed out')
    if data['image']['level'] != 'A0' or data['image']['profile'] != 'release':
        raise ValueError('unexpected guest profile')
    if int(data['hw']['cores']) != smp or len(data['cpus']) != smp:
        raise ValueError('unexpected vCPU count')
    log = data['log']
    required = [
        f'@aid:smp online={smp} cores={smp} failed=0 held=0',
        f'@aid:user name=init text="{MARKER}"',
        '@aid:init exit=0',
        '@aid:done status=ok',
    ]
    for line in required:
        if log.count(line) != 1:
            raise ValueError(f'expected exactly one guest event: {line}')
    indices = [log.index(line) for line in required]
    if indices != sorted(indices):
        raise ValueError('unexpected guest event order')
    counts = [match[1] for line in log if (match := re.match(
        r'^@aid:user name=init text="проверки: пройдено ([0-9]+), провалено 0;', line))]
    if len(counts) != 1 or int(counts[0]) == 0:
        raise ValueError('missing successful init summary')
    return int(counts[0])


def aidctl(core: Path, env: dict, *args: str) -> dict:
    report = core / 'target/aidctl/last-report.json'
    report.unlink(missing_ok=True)
    print('$ cargo aidctl', *args, flush=True)
    process = subprocess.run(['cargo', 'aidctl', *args], cwd=core, env=env, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=900)
    if process.returncode:
        raise RuntimeError(f'aidctl exited with {process.returncode}\n' +
                           '\n'.join(process.stdout.splitlines()[-36:]))
    return json.loads(report.read_text(encoding='utf-8'))


def run_matrix(core: Path, obj: Path, env: dict, cpus=MATRIX):
    instructions = check_elf(obj.read_bytes(), linked=False)
    install_probe(core, obj)
    aidctl(core, env, 'build', '--release', '--level', 'a0')
    package = core / 'target/aid/boot-release.pkg'
    init = extract_init(package.read_bytes())
    if check_elf(init, linked=True) != instructions:
        raise ValueError('linked IPC code differs from the checked object')
    print(f'PASS ipc_extra: {len(instructions)} reviewed bytes in ipc.o and packaged init',
          flush=True)
    for smp in cpus:
        report = aidctl(core, env, 'run', '--release', '--cpu', 'cortex-a53',
                        '--level', 'a0', '--smp', str(smp), '--timeout', '300')
        # aidctl run may rebuild the package. Check the actual init after every boot.
        if extract_init(package.read_bytes()) != init:
            raise ValueError('init changed between build and run')
        passed = check_report(report, smp)
        print(f'PASS EL0 {smp} vCPU: {MARKER}, init passed={passed}, exit=0, done=ok',
              flush=True)
