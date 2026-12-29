# Одновременный выпуск циклов и отрицательные контроли измерений

Исходники компилятора `2136c25`, измерения `6c5eee2`, хост Linux AArch64. Повторять из корня репозитория после `cargo build --offline --locked --release --bin aidc-rs`.

## Разделение состояния

Пять рабочих потоков используют один проверенный модуль на профиль. В четырёх режимах проверяются 40 сочетаний политики, цели и уровня оптимизации. Выпуск с одновременным чтением одной разметки повторяется трижды в перемешанном порядке. Результат сравнивается с последовательным выпуском после завершения всех потоков. Проверяются совпадение обоих фронтендов, байты IR, ассемблера и объекта, а также число обратных рёбер LLVM. Это конкретный прогон без универсальной гарантии отсутствия гонок при любых расписаниях.

```bash
python3 -B - <<'PY'
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from random import Random

from aidllvm import emit_bundle, SIMD_FEATURES
from check import compile_source
from loopir import Selection
from objectinfo import require
from verification.frontend import checked_ir

src = Path('verification/loops/arrays.aid').read_text(encoding='ascii')
options = ('auto', 'keep', '4', Selection.parse('auto', ['22:5=expand']))
inputs = {}
for profile, (target, _) in SIMD_FEATURES.items():
    module = compile_source(src, target, loops='keep')
    for policy in options:
        raw = checked_ir(src, module, True, simd=profile, loops=policy)
        for level in (0, 3):
            inputs[profile, policy, level] = module, raw


def produce(key):
    profile, policy, level = key
    m, reference = inputs[key]
    raw = m.llvm_ir(simd=True, loops=policy)
    require(raw == reference, 'frontend drift')
    counts = {}
    files = emit_bundle(raw, m.target, level, simd=profile, loop_counts=counts)
    require(min(counts[stage]['prefix64'] for stage in ('raw', 'target')) > 0,
            'lost prefix loop')
    return counts, {k: sha256(v).digest() for k, v in files.items()}


jobs = list(inputs) * 3
Random(71).shuffle(jobs)
with ThreadPoolExecutor(5) as pool:
    tested = list(pool.map(produce, jobs))
baseline = {key: produce(key) for key in inputs}
require(all(got == baseline[k] for got, k in zip(tested, jobs, strict=True)), 'drift')
print(f'PASS {len(baseline)} configurations and {len(jobs)} concurrent emissions')
print('exit 0')
PY
```

```text
PASS 40 configurations and 120 concurrent emissions
exit 0
```

## Повреждённые записи

Подмены применяются по одной к копиям в памяти. Проверяется реакция на изменение адреса функции, нулевое время одного измерения, подмену парного ускорения, несогласованное время подготовки IR и неверный счётчик побед.

```bash
python3 -B - <<'PY'
from copy import deepcopy
import json
from verification.loops import replay

native, cost = [json.loads((replay.LOGS / f'2026-12-29-loops-{k}.json').read_text())
                for k in ('native','compile')]
for action in range(5):
    record = deepcopy(native if action < 3 else cost)
    case = record['default']
    if action == 0:
        case['layouts'][1]['symbols']['full_sum64']['address'] += 4
    elif action == 1:
        case['layouts'][0]['data']['sum64']['blocks_ns'][0][0] = 0
    elif action == 2:
        case['summary']['prefix64']['auto']['full_over_mode'] = 1
    elif action == 3:
        case['python']['blocks_ns']['auto'][0]['frontend'] += 1
    else:
        case['rust']['summary']['keep']['frontend']['wins'] += 1
    inspect = replay.runtime if action < 3 else replay.compilation
    try:
        inspect(record, 'default')
    except ValueError as ex:
        print('PASS rejected', action+1, ex)
    else:
        raise ValueError(f'accepted mutation {action+1}')
print('exit 0')
PY
```

```text
PASS rejected 1 layout or measured symbol mismatch
PASS rejected 2 missing measurement
PASS rejected 3 bad aggregate statistics
PASS rejected 4 bad frontend duration
PASS rejected 5 bad compiler statistics
exit 0
```
