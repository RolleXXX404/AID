# Повторение сравнения индексов AID Scope

Выполняйте из корня языка при наличии истории Git и внешней поставки AID Scope 1.0 в соседнем каталоге. Укажите доступный CPU вместо 6, если требуется. Пары запускаются с чередованием порядка. Отчёт показывает медиану и p95 в наносекундах и число пар с сокращением времени.

В `5dfb601` уже доступен генератор опыта, файлы компилятора соответствуют `3338beb`. В `57c4d89` добавлены индексирование и новая стратегия. Перед замерами для каждой стороны сверяются SHA-256, число запросов и размер файла с [протоколом](2026-12-29-scope-prefix-direct.json). Длина истории и предикат заданы явно. Любой ответ кроме `unsat` на корректном положительном примере прерывает запуск. Временный каталог остаётся доступен для изучения формул.

```bash
set -euo pipefail
export PATH="$PWD/build/host-tools/bin:$PATH"
export GIT_ALLOW_PROTOCOL=file GIT_NO_LAZY_FETCH=1 CARGO_NET_OFFLINE=true
work="$(mktemp -d)"
scope="$(cd ../AID-Scope && pwd)"
for rev in 5dfb601 57c4d89; do
    mkdir "$work/$rev"
    git --no-replace-objects archive "$rev" | tar -xf - -C "$work/$rev"
    (
        cd "$work/$rev"
        sha256sum --quiet -c SHA256SUMS
        cargo build --locked --offline --release --example check_corpus --bin aidc-rs
        python3 -B verification/research/scope_prefix.py "$scope" --export "$work/formulas-$rev"
    )
done
CPU=6
taskset -c "$CPU" python3 -B - "$work" <<'PY'
import json
from pathlib import Path
import sys
from time import perf_counter_ns

from verification.bench_verifier import paired, formulae
from verification.proof import z3_api
from verification.proof_cases import split_query, timed_replay

work = Path(sys.argv[1])
record = json.loads(Path('verification/logs/2026-12-29-scope-prefix-direct.json').read_text())
lib = z3_api()
for item in record['results']:
    file = f"{item['encoder']}-{item['ceiling']}.smt2"
    data = [(work / f'formulas-{rev}' / file).read_bytes() for rev in ('5dfb601', '57c4d89')]
    assert formulae([data[0]]) == item['reference']
    assert formulae([data[1]]) == item['candidate']
    if data[0] == data[1]:
        print(file, 'identical')
        continue
    parts = [split_query(blob) for blob in data]
    def elapsed(which):
        t = perf_counter_ns()
        timed_replay(lib, *parts[which])
        return perf_counter_ns() - t
    row = paired(record['pairs'], elapsed)
    print(file, row['median_ns'], row['p95_ns'], row['faster_pairs'])
PY
```

[Сравнение с промежуточной версией и границы измерений](../../docs/scope.md#стоимость-выбора-по-постоянному-индексу)
