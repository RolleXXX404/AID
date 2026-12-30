# Экспорт Wasm для хоста

Команда `build --target wasm32 --wasm-export ИМЯ` выпускает готовый модуль с явно выбранной процедурой. Каждый дополнительный экспорт задаётся отдельным `--wasm-export`. Пример использует [проверенную обратную величину](../examples/arithmetic/inverse.aid) и Node.js.

```bash
python3 -B aidc.py build examples/arithmetic/inverse.aid \
    --target wasm32 --wasm-export inverse -O3 -o build/inverse-web
cd build/inverse-web
sha256sum --quiet -c SHA256SUMS
node --input-type=module - <<'JS'
import {readFileSync} from "node:fs"
import {abi, instantiate} from "./module.mjs"

const module = new WebAssembly.Module(readFileSync("module.wasm"))
const memory = new WebAssembly.Memory({initial: 1})
const api = instantiate(module, memory)
const layout = abi.records.find(r => r.name === "Output")
const ptr = layout.alignment
const offset = ptr + layout.fields.find(f => f.name === "value").offset
const bytes = new DataView(memory.buffer)
for (const x of [2, NaN]) {
    const status = api.inverse(x, ptr)
    console.log(status, bytes.getFloat64(offset, true))
}
JS
```

Первый вызов выводит `0 0.5`. Второй выводит `1 0.5`. Содержимое буфера при отказе сохраняется, а [`unwritten(dst)`](postconditions.md#отказ-без-записи) исключает даже временную запись в исходной программе.

## Договор с хостом

| Файл | Назначение |
|---|---|
| `module.wasm` | Модуль для `WebAssembly.Module` с одной импортируемой памятью `env.__linear_memory` |
| `module.mjs` | Функция `instantiate(module, memory)` и описание `abi` с физическими аргументами, смещениями и размерами полей |
| `module.d.mts` | Сигнатуры TypeScript для выбранных процедур и описание метаданных |
| `report.json` | Поле `wasm` с именами, индексами, сигнатурами, договором памяти, числом обработанных вызовов и SHA-256 исполняемого модуля |
| `module.o`, `abi.json` | Обычный объект компилятора и полный интерфейс исходника. Список доступных из JavaScript функций находится в `abi.exports` файла `module.mjs` |

Имена процедур указываются как в AID. Для `pub proc step` из модуля `optics` используйте `--wasm-export optics::step` и `const step = api["optics::step"]`. Неэкспортируемые функции могут оставаться в коде. Через интерфейс хоста доступны только запрошенные процедуры. Дубли, неизвестные имена и вспомогательные `fn` отклоняются. Порядок перечисления ключей не меняет байты. Флаг работает и при `--also-target wasm32`. Без него прежняя сборка не выпускает дополнительные файлы.

Смещения передаются в байтах от начала памяти. Хост отвечает за достаточный объём, выравнивание, время жизни и отсутствие недопустимых пересечений. Импортируется обычная неразделяемая память с минимумом ноль страниц. Модуль не резервирует диапазон под свои данные. Для работы с записями используйте `abi.records`, для массивов — `count`, `bytes` и `alignment` в `abi.exports[i].arguments`. Если хост увеличил память, создайте представления заново. Для `DataView` явно задавайте порядок little-endian.

Слова `i64` и `u64` пересекают границу JavaScript как `bigint`. Для беззнакового результата используйте `BigInt.asUintN(64, value)`. Для `u32` подходит `value >>> 0`. Указатели Wasm32, остальные слова, `float` и `double` передаются как `number`. Значения номинальных кодов и широких целых в метаданных представлены строками. Типы TypeScript не проверяют размещение и владение памятью во время исполнения. Используйте `module.wasm` и объявления из одного проверенного комплекта.

## Проверка выпуска

[Бэкенд](../aidllvm.py) прикрепляет к определениям функций атрибуты `wasm-export-name` через API LLVM. Исходный `raw.ll` остаётся доступен для независимой сверки Python и Rust. Отдельно проверяется и повтор генерации с `--explain-simd`.

[Проверяющий](../wasm_host.py) читает [секции Wasm](https://webassembly.github.io/spec/core/binary/modules.html) и сопоставляет экспортируемый индекс с символом, параметрами и результатом из ABI. Другая функция той же сигнатуры не подходит. Модуль без перемещений пригоден для прямого запуска, `module.o` и `module.wasm` совпадают.

Если остались вызовы внутренних функций, поддержаны только [перемещения индексов прямого вызова](https://github.com/WebAssembly/tool-conventions/blob/main/Linking.md). [`wasm-ld`](https://lld.llvm.org/WebAssembly.html) связывает их без входной функции и без резерва стека в линейной памяти. После линковки проверяются таблица имён, обновлённые индексы, сигнатуры, память и отсутствие неразрешённых перемещений. Входной объект не может импортировать указатель стека. Проверка рассчитана на только что выпущенный объект LLVM. Полную валидацию байткода при загрузке выполняет движок WebAssembly.

Наличие стартовой функции, сегментов данных, таблиц, посторонних импортов или неподдерживаемых перемещений останавливает выпуск до публикации каталога. Для размещения `.rodata` с явным резервированием области см. [сборку AID Scope](scope.md#линковка-wasm-с-данными). Атомарный профиль здесь недоступен. Во всех режимах действуют прежние проверки эффектов и контрактов.

## Повторение

```bash
PYTHONPATH=tests python3 -B -m unittest -v test_wasm_host
python3 -B -m verification.wasm_exports --rust
python3 -B -m verification.wasm_exports --rust --typescript
```

Нужны Node, LLVM и `wasm-ld`. Для `--rust` предварительно соберите `aidc-rs` в release. Последняя команда дополнительно требует `tsc` в `PATH`. [Проверены](../verification/logs/2026-12-30-wasm-host.txt) сборки O0–O3, типы аргументов и возвратов, знак нуля, сохранность соседних байтов, набор экспортов и [полный опыт Horizon](horizon.md#экспорт-трёх-модулей).
