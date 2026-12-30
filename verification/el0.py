"""Link the IPC probe into a disposable aid-init and check actual QEMU reports."""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess

from verification.ipc_elf import check_elf, extract_init
from verification import live as rings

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


def install_probe(core: Path, obj: Path, live: rings.LiveObjects | None = None):
    if (core / '.git').exists():
        raise ValueError('install the test client only in a disposable git archive')
    init = core / 'user/init'
    main = init / 'src/main.rs'
    code = main.read_text(encoding='utf-8')
    point = '    extended::test(&mut t, log, clock, proc_h, ctl_h, main_core);'
    if code.count(point) != 1 or code.count('mod extended;') != 1 or (init/'build.rs').exists():
        raise ValueError('unexpected aid-init layout')
    code = code.replace('mod extended;', 'mod aid_language;\nmod extended;')
    hook = HOOK
    if live is not None:
        rings.install(init, live)
        code = code.replace('mod aid_language;', 'mod aid_language;\nmod aid_live;')
        hook += '    aid_live::test(&mut t, log, clock, proc_h, ctl_h, online);\n'
    main.write_text(code.replace(point, hook + point), encoding='utf-8')
    shutil.copyfile(HERE / 'core/ipc.rs', init / 'src/aid_language.rs')
    shutil.copyfile(HERE / 'core/build.rs', init / 'build.rs')
    shutil.copyfile(obj, init / 'ipc.o')


def source_stamp(core: Path) -> str:
    """Track code shared by the test and the pinned kernel, excluding the EL0 overlay."""
    digest = sha256()
    for folder in ('abi', 'boot', 'kernel', 'tools/aidctl', 'user/sys'):
        for path in sorted((core / folder).rglob('*')):
            if path.is_file():
                digest.update(path.relative_to(core).as_posix().encode() + b'\0')
                digest.update(sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def check_report(report: dict, smp: int, profile: BootProfile = DIRECT) -> int:
    return _check_boot(report, smp, profile, client=True)


def check_stock(report: dict, smp: int) -> int:
    """Negative control only. Never accept a client boot as the baseline."""
    return _check_boot(report, smp, DIRECT, client=False)


def _check_boot(report: dict, smp: int, profile: BootProfile, *, client: bool) -> int:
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
        '@aid:init exit=0',
        '@aid:done status=ok',
    ]
    if client:
        required.insert(1, f'@aid:user name=init text="{MARKER}"')
    elif any(MARKER in line or 'AID live ' in line for line in log):
        raise ValueError('language client present in stock control')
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


POLL_DETAIL = re.compile(r'@poll ok_bits=([0-9]{1,3}) sq_advanced=([0-9]{1,10})\b')


def poll_details(path: Path, output: list[str]) -> list[str]:
    """Keep the original init's seven condition flags even if aidctl truncates stdout."""
    messages = list(output)
    try:
        report = json.loads(path.read_text(encoding='utf-8'))
        log = report['data']['log']
        if isinstance(log, list):
            messages.extend(line for line in log if isinstance(line, str))
    except (OSError, ValueError, TypeError, KeyError, RecursionError):
        # A missing optional transcript cannot mask the process failure.
        pass
    names = ('first', 'popped', 'laps', 'seen', 'no_bad_link', 'feeder_done', 'poll_off')
    details = {}
    for line in messages:
        if match := POLL_DETAIL.search(line):
            flags = int(match[1])
            if flags < 128 and int(match[2]) < 1 << 32:
                missing = ','.join(key for i, key in enumerate(names) if not flags & (1 << i))
                details[f'{match[0]} missing={missing or "none"}'] = None
    return list(details)[-4:]


def aidctl(core: Path, env: dict, *args: str, expected_exit=0) -> dict:
    report = core / 'target/aidctl/last-report.json'
    report.unlink(missing_ok=True)
    print('$ cargo aidctl', *args, flush=True)
    process = subprocess.run(['cargo', 'aidctl', *args], cwd=core, env=env, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=900)
    if process.returncode != expected_exit:
        lines = process.stdout.splitlines()
        evidence = [s for s in lines[:-36] if 'AID live FAIL' in s or 'ПРОВАЛ:' in s]
        raise RuntimeError(f'aidctl exited with {process.returncode}, expected {expected_exit}\n' +
                           '\n'.join(evidence[-10:] + poll_details(report, lines) + lines[-36:]))
    return json.loads(report.read_text(encoding='utf-8'))


def run_matrix(core: Path, obj: Path, env: dict, cpus=MATRIX, *, uefi=False, live=None):
    runs = [(DIRECT, n) for n in cpus]
    if uefi:
        runs.append((UEFI, 12))
    if not runs:
        raise ValueError('no QEMU configuration selected')
    original = source_stamp(core)
    install_probe(core, obj, live)
    boot_installed(core, obj, env, runs, live)
    if source_stamp(core) != original:
        raise ValueError('unexpected changes outside the test client')
    print(f'PASS unchanged abi, boot, kernel, tools/aidctl and user/sys: {original}', flush=True)


def boot_installed(core: Path, obj: Path, env: dict, runs, live, *, rollover=False, extra_check=None):
    """Boot an already installed probe. Keep results with seeded cursors distinct."""
    if not runs or (rollover and not live):
        raise ValueError('missing QEMU profile or rollover client')
    instructions = check_elf(obj.read_bytes(), linked=False)
    aidctl(core, env, 'build', '--release', '--level', runs[0][0].level.lower())
    package = core / 'target/aid/boot-release.pkg'
    init = extract_init(package.read_bytes())
    if check_elf(init, linked=True, client=live.code if live else None) != instructions:
        raise ValueError('linked IPC code differs from the checked object')
    print(f'PASS ipc_extra: {len(instructions)} reviewed bytes in ipc.o and packaged init',
          flush=True)
    if live:
        print(f'PASS live client: {len(live.code)} functions, {sum(map(len, live.code.values()))} '
              'bytes match the packaged init', flush=True)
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
        if live:
            count, wakes, trace = rings.check_log(report['data']['log'], MARKER, rollover=rollover,
                                                  specialized=live.specialized, modular=live.modular)
            for line in trace:
                print(line, flush=True)
            kind = 'ROLLOVER' if rollover else 'LIVE'
            print(f'PASS {kind} {boot} {profile.level} {smp} vCPU: sq={count} cq={count} '
                  f'wake={wakes} rings=0 polls=0 user_leaked=0', flush=True)
        if extra_check is not None:
            extra_check(report, profile, smp)
        kind = 'SEEDED EL0' if rollover else 'EL0'
        print(f'PASS {kind} {boot} {profile.level} {profile.granule} {smp} vCPU: '
              f'{MARKER}, init passed={passed}, exit=0, done=ok', flush=True)
