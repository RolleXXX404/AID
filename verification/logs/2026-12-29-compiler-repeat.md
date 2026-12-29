# Повторное измерение компилятора

База `e739e8d` и проверяемый компилятор `83dab7d` сравниваются на одном хосте. Нужна локальная история языка, обе версии извлекаются через `git archive`. При работе на другой машине выберите один доступный CPU вместо 6.

## Полная серия

[bench_verifier.py](../bench_verifier.py) проверяет совпадение исходного LLVM IR и соответствующих запросов SMT-LIB до замера. Время подготовки семи модулей, контрактов, вызовов и повтора измеряется на исходном тексте. Для анализа графов вход уже разобран. Rust запускается отдельным процессом на каждый элемент пары. Python использует по одному прогретому процессу для каждой версии. Для воспроизведения запустите в локальной копии `83dab7d`

```bash
export PATH="$PWD/build/host-tools/bin:$PATH"
out="$(mktemp -d)"
python3 -B verification/bench_verifier.py --rust --pairs 24 --cpu 6 --output "$out/compiler.json"
```

Сохраняются исходные пары, хеши, медианы, p95 и число пар с сокращением времени. Сравнение целесообразно вести в пределах одной серии. При сопоставлении разных запусков менялись другие процессы на машине.

## Проверка с четырьмя процессами

Этот контроль проверяет, насколько повторяемы малые нагрузки Python при другой расстановке процессов. У каждой ревизии по два независимых процесса, по четыре прогрева, затем 24 измерения на каждый процесс. Цикл из четырёх порядков ставит каждый процесс на каждую позицию одинаковое число раз. Хеши и объёмы формул в протоколе относятся к тем же текстам. Здесь выводятся медиана и p95 в миллисекундах для 48 значений каждой ревизии.

```bash
PYTHONPATH=tests taskset -c 6 python3 -B - <<'PY'
from contextlib import ExitStack
from math import ceil
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory
import json

from verification.bench_cli import extract
from verification.bench_verifier import BASE, session, workloads

owners = [0, 1, 1, 0]
orders = [[0, 1, 2, 3], [1, 3, 0, 2], [3, 2, 1, 0], [2, 0, 3, 1]]
revisions = (BASE, '83dab7d88fec2348ce2db9cfdc3296d2a7792cb5')
with TemporaryDirectory() as work, ExitStack() as stack:
    snapshots = [extract(Path(work), rev) for rev in revisions]
    workers = [stack.enter_context(session(snapshots[owner])) for owner in owners]
    for name, stage, sources in workloads():
        if name in ('clauses2048', 'diamonds256', 'retry256'):
            continue
        definitions = [worker(json.dumps([stage, sources]))[0] for worker in workers]
        assert all(item == definitions[0] for item in definitions)
        samples = []
        for i in range(-4, 24):
            ns = [0] * 4
            for slot in orders[i % 4]:
                ns[slot] = workers[slot]('time')
            if i >= 0:
                samples.append(ns)
        times = [[t[j] for t in samples for j, k in enumerate(owners) if k == rev]
                 for rev in (0, 1)]
        print(name, [median(x) / 1e6 for x in times],
              [sorted(x)[ceil(.95 * len(x)) - 1] / 1e6 for x in times])
PY
```

[Данные основной серии](2026-12-29-compiler-final.json) · [Первый контроль](2026-12-29-compiler-replicas.json) · [Контроль после завершения других тестов](2026-12-29-compiler-idle.json) · [Условия измерения](../../docs/performance.md#стоимость-усиления-верификатора)

## Порядок запуска и память процесса

[Порядок запуска](2026-12-29-compiler-order.json) проверялся без запуска Rust между наборами. В `start` первый номер относится к первому созданному процессу. В каждой паре `ns` этой серии первое время относится к `e739e8d`, второе к `83dab7d`. В [серии с одинаковыми ревизиями](2026-12-29-compiler-identical.json) оба процесса используют одну версию, времена записаны в порядке создания. Для всех полей номера ревизий начинаются с нуля.

В [опыте с таймерами](2026-12-29-compiler-phases.json) во временных копиях отдельно измерены создание и освобождение контекста и обращения к Z3 через C API. Выраженного разрыва в этой серии не было. В [отдельном опыте без правки исходников](2026-12-29-compiler-passive.json) родитель считывал `stat` и `schedstat` собственных дочерних процессов до и после каждого задания. При возникновении разрыва существенно различался `minflt`. Это число малых страничных ошибок, без загрузки страниц с диска. Показатель `majflt` оставался нулевым по медиане.

[Контроль распределения памяти](2026-12-29-compiler-allocator.json) использует только `83dab7d`. Сначала в каждом повторе создаётся контекст с одной тривиальной задачей. Затем независимо проверяются примеры `calls` и `retry` со всеми обычными обязательствами. Пороги задаются только в дочерних процессах на glibc. Порядок серий симметричный. Печатаются медиана и p95 в миллисекундах и медианы разностей `ru_minflt` и `ru_majflt`. Время подготовки временного каталога, сборки и запуска Python в эти значения не входит.

```bash
PYTHONPATH=. taskset -c 6 python3 -B - <<'PY'
import os
import subprocess
import sys

worker = r"""
from pathlib import Path
import resource
from statistics import median
from time import perf_counter_ns
from check import compile_with_proofs
from verification.proof import z3_api

z = z3_api()
inputs = [Path(f'examples/systems/{key}.aid').read_text() for key in ('calls', 'retry')]
def start():
    cfg = z.Z3_mk_config()
    ctx = z.Z3_mk_context(cfg)
    z.Z3_del_config(cfg)
    assert ctx
    return ctx

def sample(f, *args):
    a = resource.getrusage(resource.RUSAGE_SELF)
    t = perf_counter_ns()
    result = f(*args)
    dt = perf_counter_ns() - t
    b = resource.getrusage(resource.RUSAGE_SELF)
    return result, (dt, b.ru_minflt-a.ru_minflt, b.ru_majflt-a.ru_majflt)

def trial():
    ctx, create = sample(start)
    query = b'(set-logic QF_BV)\n(set-option :timeout 5000)\n(declare-const x (_ BitVec 64))\n(assert (distinct x x))\n(check-sat)\n'
    try:
        answer, solve = sample(z.Z3_eval_smtlib2_string, ctx, query)
        assert answer.strip() == b'unsat'
    finally:
        _, release = sample(z.Z3_del_context, ctx)
    costs = [create, solve, release]
    for src in inputs:
        (_, proofs), timing = sample(compile_with_proofs, src)
        assert sum(p.query.count('(check-sat') for p in proofs) == 9
        costs.append(timing)
    return costs

rows = [trial() for _ in range(28)][4:]
for key, block in zip(('create', 'query', 'release', 'calls', 'retry'), zip(*rows)):
    times, minor, major = zip(*block)
    print(key, median(times)/1e6, sorted(times)[22]/1e6, median(minor), median(major))
"""
for limit in (None, 131072, 67108864, 67108864, 131072, None):
    env = os.environ.copy()
    for name in ('MALLOC_MMAP_THRESHOLD_', 'MALLOC_TRIM_THRESHOLD_', 'GLIBC_TUNABLES'):
        env.pop(name, None)
    if limit:
        env.update(MALLOC_MMAP_THRESHOLD_=str(limit), MALLOC_TRIM_THRESHOLD_='134217728')
    print(limit, flush=True)
    subprocess.run([sys.executable, '-B', '-c', worker], check=True, env=env, timeout=60)
PY
```

Опыт показывает влияние распределения памяти в одном окружении. Изменение порогов может увеличить удерживаемую процессом память. В AID эти настройки не устанавливаются.
