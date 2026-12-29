# Одновременная генерация кода и сверка графика

На Linux AArch64 с LLVM 19.1.7 пять рабочих потоков обработали 112 заданий. Включены 28 сочетаний цели, профиля, исключений и уровня оптимизации. У нативных целей O3 использует PIC. У каждой конфигурации четыре запуска в перемешанном порядке. Результаты всех 112 совпали с отдельными последовательными запусками по SHA-256 трёх файлов и по сводкам дизассемблера для профилей SIMD. В том числе проверены переходы между генераторами Wasm и ELF. Это опыт с конкретным расписанием, отсутствие гонок при всех расписаниях не доказано.

Из корня репозитория после `cargo build --offline --locked --release --bin aidc-rs`

```bash
python3 -B - <<'PY'
from concurrent.futures import ThreadPoolExecutor
import hashlib
from random import Random
import aidllvm
from check import compile_source
from objectinfo import inspect_elf, inspect_wasm, require
from simd import machine_evidence
from verification.vector.checks import program
from verification.frontend import checked_ir

jobs = {}
for profile, (target, _) in aidllvm.SIMD_FEATURES.items():
    text = program(target, None)
    mod = compile_source(text, target)
    ir = checked_ir(text, mod, True, simd=profile)
    for opt in (2, 3):
        for keep in ((), ('scaled24', 'bias7')):
            jobs[profile, opt, keep] = (ir, target)
        jobs[target, opt, None] = (mod.ir, target)


def evaluate(task):
    label, opt, keep = task
    ir, target = jobs[task]
    mode = None if keep is None else label
    out = aidllvm.emit_bundle(
        ir, target, opt, pic=target != 'wasm32' and opt == 3, simd=mode, keep_scalar=keep or ()
    )
    scores = {}

    def observe(name, asm):
        scores[name] = machine_evidence(target, asm)

    if mode is not None:
        if target == 'wasm32':
            inspect_wasm(out['obj'], simd=mode, inspect_code=observe)
        else:
            inspect_elf(out['obj'], target, {}, simd=mode, inspect_code=observe)
            require(not scores['try_offer']['vector_instructions'], 'protocol drift')
        if keep:
            require(not any(scores[key]['vector_instructions'] for key in keep), 'exclusion lost')
        else:
            require(scores['scaled24']['packed_opcodes'], 'fold lost')
        require(scores['mix8']['packed_opcodes'], 'SLP lost')
    return tuple(hashlib.sha256(out[k]).hexdigest() for k in ('ir', 'asm', 'obj')), scores


sequence = list(jobs) * 4
Random(29).shuffle(sequence)
with ThreadPoolExecutor(5) as pool:
    actual = list(pool.map(evaluate, sequence))
reference = {k: evaluate(k) for k in jobs}
require(
    all(ref == reference[k] for k, ref in zip(sequence, actual, strict=True)), 'concurrent output mismatch'
)
print(
    f'PASS mixed concurrent emission and disassembly, {len(jobs)} configurations and {len(sequence)} results, IR/asm/object identical'
)
print('exit 0')
PY
```

```text
PASS mixed concurrent emission and disassembly, 28 configurations and 112 results, IR/asm/object identical
exit 0
```

## Сопоставление данных

Самостоятельный отчёт `docs/simd-benchmarks.html` содержит 24 ряда по 64 пары. Числа извлечены из восьми CSV. Для каждой пары ниже сверяются размер блока, время обеих реализаций и позиция в последовательности. Контрольные суммы CSV и агрегаты проверяет основная команда пересчёта.

```bash
python3 -B -m verification.vector.replay verification/logs/2026-12-29-simd
python3 -B - <<'PY'
import csv
import json
from pathlib import Path

page = Path('docs/simd-benchmarks.html').read_text(encoding='utf-8')
data = json.loads(page.split('id="samples">', 1)[1].split('</script>', 1)[0])
expected = {}
for path in sorted(Path('verification/logs/2026-12-29-simd').glob('O*.csv')):
    opt, ref, layout = path.stem.split('-')
    with path.open(encoding='ascii') as source:
        for line in csv.DictReader(source):
            name = '/'.join((opt, ref, line['workload'], line['operation']))
            record = expected.setdefault(name, dict(calls=int(line['calls']), blocks=[[], []]))
            values = record['blocks'][int(layout)]
            assert record['calls'] == int(line['calls']) and int(line['pair']) == len(values)
            values.append([int(line['aid_ns']), int(line['rust_ns'])])
assert data == expected and len(data) == 24
assert all(len(block) == 32 for row in data.values() for block in row['blocks'])
print('PASS 24 series, 1536 pairs')
PY
```

Дополнительно в локальном Chrome без внешних ресурсов проверены все 24 выбора на ширине 320, 414, 736 и 1 132 пикселя. Для каждого выбора проверены медианы, p95, парное отношение, число побед и вердикт, а для каждой позиции ползунка — показания обеих раскладок. Прокрутка по горизонтали не потребовалась.
