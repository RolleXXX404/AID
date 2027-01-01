"""Record one verification run in a new Markdown file, including failed runs."""
from datetime import datetime, timezone
from pathlib import Path
import platform
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]


def output(*args):
    try:
        proc = subprocess.run(args, cwd=ROOT, timeout=15, capture_output=True, text=True)
    except (OSError, subprocess.TimeoutExpired):
        return None
    return proc.stdout.strip() if not proc.returncode else None


def metadata(args):
    from aidllvm import version

    revision = output('git', 'rev-parse', '--verify', 'HEAD')
    dirty = output('git', 'status', '--porcelain', '--untracked-files=normal')
    tools = {'Python': platform.python_version()}
    commands = []
    if not args.portable:
        try:
            tools['LLVM'] = version()
        except (RuntimeError, OSError):
            tools['LLVM'] = 'недоступна'
        commands += ['cc', 'nm', 'node']
        try:
            import solver_bridge
            tools['libz3'] = solver_bridge.version()
        except (AttributeError, OSError):
            tools['libz3'] = 'недоступна'
        if args.rust and shutil.which('z3'):
            commands.append('z3')
    if args.rust or args.aid_core:
        commands += ['rustc', 'cargo']
    if args.cross:
        commands += ['clang-19' if shutil.which('clang-19') else 'clang',
                     'ld.lld', 'wasm-ld', 'qemu-riscv64', 'qemu-x86_64', 'qemu-aarch64']
    if args.qemu or args.uefi or args.live:
        commands.append('qemu-system-aarch64')
    for command in commands:
        text = output(command, '--version')
        tools[command] = text.splitlines()[0] if text else 'недоступно'
    return revision, dirty, tools


def normalize(text, core, alias='../aid-core'):
    if core and core.resolve().parent != core.resolve():
        text = text.replace(str(core.resolve()), alias)
    text = text.replace(str(ROOT), '<project>')
    text = text.replace(str(Path.home()), '<home>')
    tmp = re.escape(tempfile.gettempdir())
    return re.sub(rf'{tmp}/(?:tmp|aid-)[^/\s)]+', '<temp>', text)


def frontend_rows(log):
    """Keep distinct corpora and build configurations identifiable in the summary."""
    suites = {
        'rust_frontend': 'Ядро языка и протоколы',
        'postconditions': 'Контракты',
        'system_contracts': 'Системные программы',
        'joins_native': 'Слияния CFG',
        'records': 'Типизированные записи',
        'arithmetic.logic': 'Короткое замыкание',
        'arithmetic.saved_flags': 'Сохранённые условия',
        'arithmetic.when_flags': 'Результаты when',
        'arithmetic.when_state': 'Изменения после when',
    }
    labels = {
        'PASS retry edges:': 'Факты на рёбрах повторов',
        'PASS retry bit masks:': 'Битовые маски',
        'PASS retry legacy fixture:': 'Исходный пример повтора',
        'PASS retry observations:': 'История acquire',
        'Contract token mutations:': 'Замены токенов в контрактах',
    }
    current = 'Отдельный прогон'
    suite = ''
    for line in log.splitlines():
        if m := re.match(r'^\$ python3 -B (?:verification/(\w+)\.py|-m verification\.([\w.]+))', line):
            suite = m[1] or m[2]
            current = suites.get(suite, suite)
        if suite == 'arithmetic.saved_flags' and (m := re.match(
            r'^(u32|u64|i32|i64|mixed|typed|captures): \d+ executions,', line
        )):
            part = {
                'mixed': 'смешанные типы',
                'typed': 'логические операнды',
                'captures': 'захват условия',
            }.get(m[1], m[1])
            current = f'{suites[suite]} · {part}'
        for marker, name in labels.items():
            if line.startswith(marker):
                current = name
        if m := re.match(r'^PASS (debug|release): (\d+) cases, (\d+) identical IR, '
                         r'(\d+) identical codes and positions', line):
            yield (current, *m.groups())


def render(log, args, start, duration, status, environment):
    revision, dirty, tools = environment
    result = 'успех' if status == 0 else 'ошибка'
    revision = f'`{revision}`' if revision else 'с неизвестной ревизией Git'
    if dirty:
        revision += ' с локальными изменениями'
    lines = [
        '# Прогон AID Language', '',
        f'**Результат — {result}, код {status}.**',
        '', f'- Начало {start:%Y-%m-%d %H:%M:%S} UTC. Длительность {duration:.1f} с.',
        f'- Исходники {revision}.',
        f'- Хост {platform.system()} {platform.machine()}.',
    ]
    match = re.search(r'^aid-core ([0-9a-f]{40}) \(Git archive\)$', log, re.M)
    if match:
        lines.append(f'- AID Core `{match[1]}`.')
    lines += ['', '## Как повторить', '', '```bash', 'python3 -B verify.py' +
              ((' ' + shlex.join(args)) if args else ''), '```', '']
    lines += ['## Окружение', '', '| Инструмент | Версия |', '|---|---|']
    for tool, version in tools.items():
        lines.append(f'| {tool} | {version.replace("|", "&#124;")} |')

    cases = re.findall(r'^Ran (\d+) tests? in ', log, re.M)
    cargo = sum(map(int, re.findall(r'^test result: ok\. (\d+) passed;', log, re.M)))
    frontends = list(frontend_rows(log))
    proofs = len(re.findall(r'^.*mismatch: UNSAT \(', log, re.M))
    proofs += sum(map(int, re.findall(r'^PASS all \d+ limits in u\d+: (\d+) UNSAT results, '
                                      r'both IR variants$', log, re.M)))
    controls = re.findall(r'^(?:PASS )?mutant .+: SAT ', log, re.M)
    boots = re.findall(r'^PASS EL0 (direct|UEFI/ACPI) (A\d) (\w+) (\d+) vCPU: '
                       r'AID Language IPC OK (\d+), init passed=(\d+), exit=0, done=ok$', log, re.M)
    lines += ['', '## Проверки', '']
    if cases:
        lines.append(f'- Запущено модульных тестов Python — {cases[0]}.')
    if cargo:
        lines.append(f'- Пройдено тестов Cargo — {cargo}.')
    contracts = re.search(r'^PASS contract corpus: (\d+) programs, (\d+) accepted, '
                          r'(\d+) clauses proved, (\d+) false, (\d+) undefined, (\d+) static errors$',
                          log, re.M)
    if contracts:
        total, accepted, proved, false, undefined, static = contracts.groups()
        lines.append(f'- В корпусе постусловий принято {accepted} из {total} программ. '
                     f'Доказано условий — {proved}. Найдено ложных условий — {false}, '
                     f'неопределённых выражений — {undefined}, статических ошибок — {static}.')
    history = re.search(r'^PASS observations: (\d+) claims replayed in (\d+) encodings', log, re.M)
    if history:
        lines.append(f'- Проверка истории acquire. Повторено условий — {history[1]}, '
                     f'независимых представлений SMT-LIB — {history[2]}.')
    objects = re.findall(r'^PASS observations (\w+): (\d+) interfaces unchanged, (\d+) identical IR, '
                         r'assembly and ELF pairs with and without ensures$', log, re.M)
    if objects:
        pairs = sum(int(n) for _, _, n in objects)
        lines.append(f'- В {pairs} парах с условиями и без них совпали ABI вызовов, IR, '
                     f'ассемблер и объекты ELF. Цели — {", ".join(row[0] for row in objects)}.')
    if proofs:
        lines.append(f'- Запросов о расхождении с результатом UNSAT — {proofs}. '
                     f'Обнаружено контрольных ошибок SAT — {len(controls)}.')
    if frontends:
        lines.extend(['', '## Сверка Rust с Python', '',
                      '| Набор | Rust | Программ | Совпало IR | Совпали отказы и координаты |',
                      '|---|---|---:|---:|---:|'])
        lines.extend('| ' + ' | '.join(row) + ' |' for row in frontends)
    if boots:
        lines.extend(['', '## Подтверждённые загрузки EL0', '',
                      '| Загрузка | Уровень | Гранула | vCPU | Сравнений IPC | Проверок init |',
                      '|---|---|---|---:|---:|---:|'])
        lines.extend('| ' + ' | '.join(row) + ' |' for row in boots)
    live = re.findall(r'^PASS LIVE (direct|UEFI/ACPI) (A\d) (\d+) vCPU: sq=(\d+) cq=(\d+) '
                      r'wake=(\d+) rings=0 polls=0 user_leaked=0$', log, re.M)
    if live:
        lines.extend(['', '## Живые кольца AID Core', '',
                      '| Загрузка | Уровень | vCPU | Заявки SQ | Ответы CQ | Пробуждения |',
                      '|---|---|---:|---:|---:|---:|'])
        lines.extend('| ' + ' | '.join(row) + ' |' for row in live)
        lines.extend(['', 'После каждого запуска ядро подтвердило `rings=0`, `polls=0` и `user_leaked=0`.'])
        fixed = re.findall(r'^@aid:user name=init text="AID fixed n=8 sq_checks=(\d+) cq_checks=(\d+)"$',
                           log, re.M)
        if '--specialized' in args and len(fixed) == len(live):
            sq_calls, cq_calls = (sum(map(int, column)) for column in zip(*fixed, strict=True))
            lines.extend(['', f'Для N = 8 зафиксировано {sq_calls} вызовов выбора строки SQ '
                          f'и {cq_calls} вызовов выбора строки CQ в специализированном режиме.'])
        probes = re.findall(r'^@aid:user name=init text="AID modular n=8 calls=(\d+) ready=(\d+) '
                            r'exhausted=(\d+)"$', log, re.M)
        if '--modular' in args and len(probes) == len(live):
            calls, ready, exhausted = (sum(map(int, column)) for column in zip(*probes, strict=True))
            lines.extend(['', f'При N = 8 выполнено {calls} вызовов `observe_cq`. '
                          f'Готовых ответов — {ready}, исчерпаний четырёх попыток — {exhausted}.'])
    if status:
        poll = re.findall(r'^@poll ok_bits=(\d+) sq_advanced=(\d+) missing=([a-z_,]+)$', log, re.M)
        for flags, distance, missing in dict.fromkeys(poll):
            lines += ['', f'Опрос SQ завершился ошибкой. Маска `ok_bits={flags}`, '
                      f'продвижение `sq_advanced={distance}`, невыполненные проверки `{missing}`.']
        steps = re.findall(r'^(?:\$ (.+)|Running tests/ .*?)$', log, re.M)
        if not steps and 'Checking LLVM library' in log:
            lines += ['', 'Последний этап — загрузка LLVM.']
        if steps:
            stage = steps[-1] or 'модульные тесты Python'
            lines += ['', f'Последний этап — `{stage}`.']
    fence = '`' * max(3, 1 + max(map(len, re.findall(r'`+', log)), default=0))
    lines += ['', '## Вывод', '', 'Пути проекта, клона ядра и временных каталогов сокращены.',
              '', fence + 'text', log.rstrip(), fence, '']
    return '\n'.join(lines)


def capture(args):
    """Run the same suite without --report, keeping the console output live."""
    from verification.core_revisions import PINS, REVISION, report_path

    flags = [f'--{key}' for key in ('portable', 'rust', 'cross', 'qemu', 'uefi', 'live', 'specialized', 'modular')
             if getattr(args, key, False)]
    portable = flags.copy()
    selection = getattr(args, 'aid_core_revision', None)
    alias = report_path(selection)
    if args.aid_core:
        flags += ['--aid-core', str(args.aid_core.resolve())]
        portable += ['--aid-core', alias]
        if selection:
            flags += ['--aid-core-revision', selection]
            portable += ['--aid-core-revision', selection]
    if args.report.exists() or args.report.is_symlink():
        raise FileExistsError(args.report)
    env = metadata(args)
    start = datetime.now(timezone.utc)
    clock = time.monotonic()
    args.report.parent.mkdir(parents=True, exist_ok=True)
    with args.report.open('x', encoding='utf-8') as file:
        lines = []
        cmd = [sys.executable, '-B', '-u', ROOT / 'verify.py', *flags]
        with subprocess.Popen(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, errors='replace') as proc:
            try:
                for line in proc.stdout:
                    lines.append(line)
                    print(line, end='', flush=True)
                status = proc.wait()
            except KeyboardInterrupt:
                proc.terminate()
                status = 130
                lines.append('Interrupted by user\n')
        text = normalize(''.join(lines), args.aid_core, alias)
        if args.aid_core and status == 0:
            expected = PINS[selection] if selection else REVISION
            actual = re.findall(r'^aid-core ([0-9a-f]{40}) \(Git archive\)$', text, re.M)
            if actual != [expected]:
                status = 1
                reason = f'STOP: expected one AID Core archive at {expected}, found {actual}'
                text += '\n' + reason + '\n'
                print(reason, flush=True)
        file.write(render(text, portable, start, time.monotonic() - clock, status, env))
    print(f'Report: {args.report}', flush=True)
    return status
