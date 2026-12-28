"""Link the IPC probe into a disposable aid-init and check actual QEMU reports."""
from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
import re
import shutil
import subprocess

from verification.ipc_elf import check_elf, extract_init

HERE = Path(__file__).resolve().parent
MATRIX = (1, 2, 4, 8, 12)


@dataclass(frozen=True)
class BootProfile:
    cpu: str
    level: str
    granule: str
    mode: str
    el: str
    acpi: bool = False


DIRECT = BootProfile('cortex-a53', 'A0', '4K', 'K', '1')
UEFI = BootProfile('neoverse-n2', 'A2', '16K', 'H', '2', acpi=True)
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


def check_report(report: dict, smp: int, profile: BootProfile = DIRECT) -> int:
    if report['command'] != 'run' or report['status'] != 'ok' or report['exit_code'] != 0:
        raise ValueError('aidctl did not report a successful run')
    data = report['data']
    if data['exit_code'] != 0 or data['timed_out'] or data['done']['status'] != 'ok':
        raise ValueError('guest failed or timed out')
    image, hw, boot = data['image'], data['hw'], data['boot']
    if (image['level'] != profile.level or image['profile'] != 'release'
            or boot['image'] != profile.level or hw['sys_level'] != profile.level):
        raise ValueError('unexpected guest profile')
    if (int(hw['cores']) != smp or int(hw['probed']) != smp or len(data['cpus']) != smp
            or {int(cpu['n']) for cpu in data['cpus']} != set(range(smp))):
        raise ValueError('unexpected vCPU count or numbering')
    if any(cpu['model'].lower().split()[0] != profile.cpu for cpu in data['cpus']):
        raise ValueError('unexpected CPU model')
    if boot['mode'] != profile.mode or boot['el'] != profile.el:
        raise ValueError('unexpected execution level')
    log = data['log']
    memory = [line.split() for line in log if line.startswith('@aid:mm ')]
    if (hw['granule'] != profile.granule or len(memory) != 1
            or 'mmu=on' not in memory[0] or f'granule={profile.granule}' not in memory[0]):
        raise ValueError('unexpected page granule or MMU state')
    handoff = [line for line in log if line.startswith('@aid:handoff ')]
    if profile.acpi:
        if (len(handoff) != 1 or 'kind=uefi' not in handoff[0].split()
                or 'dropped=0' not in handoff[0].split()
                or not data['platform']['model'].startswith('ACPI:')
                or 'aid-boot: AID UEFI loader' not in log):
            raise ValueError('incomplete UEFI/ACPI handoff')
    elif handoff:
        raise ValueError('expected direct boot')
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


def run_matrix(core: Path, obj: Path, env: dict, cpus=MATRIX, *, uefi=False):
    runs = [(DIRECT, n) for n in cpus]
    if uefi:
        runs.append((UEFI, 12))
    if not runs:
        raise ValueError('no QEMU configuration selected')
    instructions = check_elf(obj.read_bytes(), linked=False)
    install_probe(core, obj)
    aidctl(core, env, 'build', '--release', '--level', runs[0][0].level.lower())
    package = core / 'target/aid/boot-release.pkg'
    init = extract_init(package.read_bytes())
    if check_elf(init, linked=True) != instructions:
        raise ValueError('linked IPC code differs from the checked object')
    print(f'PASS ipc_extra: {len(instructions)} reviewed bytes in ipc.o and packaged init',
          flush=True)
    for profile, smp in runs:
        options = ['--acpi', '--append', 'aid.granule=16k'] if profile.acpi else []
        report = aidctl(core, env, 'run', '--release', '--cpu', profile.cpu,
                        '--level', profile.level.lower(), '--smp', str(smp),
                        '--timeout', '420' if profile.acpi else '300', *options)
        # aidctl run may rebuild the package. Check the actual init after every boot.
        current = package.read_bytes()
        if extract_init(current) != init:
            raise ValueError('init changed between build and run')
        if profile.acpi:
            esp = core / 'target/aidctl/esp/AID'
            if (esp / 'BOOT.PKG').read_bytes() != current:
                raise ValueError('UEFI boot package differs from the inspected package')
            if (esp / 'AID.IMG').read_bytes() != (core / 'target/aid/aid-a2-release.img').read_bytes():
                raise ValueError('UEFI kernel differs from the expected A2 image')
        passed = check_report(report, smp, profile)
        boot = 'UEFI/ACPI' if profile.acpi else 'direct'
        print(f'PASS EL0 {boot} {profile.level} {profile.granule} {smp} vCPU: '
              f'{MARKER}, init passed={passed}, exit=0, done=ok', flush=True)
