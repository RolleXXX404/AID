# Как выбрать проверку и сохранить результат

Все команды запускаются из корня репозитория AID Language. Для каждого прогона выберите новый путь после `--report`. Отчёт содержит код возврата, время UTC, версию исходников, инструменты, параметры повтора, результаты загрузок и вывод. При неуспехе сохраняется последний известный этап. Существующий файл не заменяется. [TESTS.md](../TESTS.md) служит хронологическим журналом проекта.

## Быстрый прогон

Для [бюджетов](cost.md) выполните `PYTHONPATH=tests python3 -B -m unittest -v test_costs test_functions test_chunks`. После сборки Rust в режимах debug и release запустите `python3 -B -m verification.budgets --reports --cross`. При наличии локального Glow добавьте `--glow ../Glow --samples 20`. Сценарий проверяет SHA-256 обоих входов и ожидаемые отказы, затем в памяти добавляет профиль только внешнему входу. Для отдельного замера можно опустить `--cross`.

Для [сравнения команд Z3 при индукции](proof-groups.md#выбор-стратегии-для-целых-чисел) выполните `PYTHONPATH=tests python3 -B -m unittest -v test_claim_strategy` и `cargo test --locked --offline joined_divisions_use_the_full_induction_queries`. При наличии локального Glow и собранного `target/release/aidc-rs` запустите `python3 -B -m verification.glow_proof ../Glow --samples 20`. Для воспроизведения нужен исполняемый `z3` в PATH. В каждой паре сравниваются те же утверждения и та же граница 5 000 мс на запрос. Скрипт проверяет хеши прежних экспортов. При `unknown` серия прерывается без подсчёта её медианы, процесс возвращает ненулевой код.

Для [ввода и вывода больших буферов](start.md#большие-аргументы-и-двоичный-буфер) выполните `PYTHONPATH=tests python3 -B -m unittest -v test_run_buffer test_cli`. Если рядом есть оригинал Glow, команда `python3 -B -m verification.glow_run ../Glow --trace` сверит SHA-256 исходника и всех трёх полных отчётов. Для каждого входа она сравнит двоичный файл с результатом в JSON и проверит код процедуры. Исходные данные кейса не нужны для стандартного CI.

Для [прав на поля записей](internal.md#разрешённые-поля-записи) выполните `PYTHONPATH=tests python3 -B -m unittest -v test_field_writes test_record_facts test_internal_procs`. После сборки обоих вариантов `check_corpus` полная сверка решений и координат ошибок выполняется командой `python3 -B verification/system_contracts.py --rust`.

Для [заимствования одной строки](slices.md#заём-одной-записи-на-время-вызова) выполните `PYTHONPATH=tests python3 -B -m unittest -v test_row_borrow` и `python3 -B -m verification.row_borrows`. Вторая команда входит в `verify.py --rust --cross`. Нужны компилятор Rust в режиме release, инструменты LLVM, QEMU user и Node. [Клиент C11](../verification/row_borrows.c) сверяет все поля, защитные строки и промежутки после каждого вызова.

Для точного повтора проверок GitHub Actions используйте [профили CI](ci.md). В них нет доступа к локальным материалам приложений или копиям AID Core.

При сравнении системных программ с Rust вход делится до запуска на порции по 256 полных текстов UTF-8. Последняя порция может быть короче. Режим `--rust` отправляет одну порцию одновременно в debug и release. Для каждого ответа проверяются размер и все байты IR либо код и координаты отказа в сравнении с Python. Следующая порция начинается только после обеих сверок. Неполный ответ, расхождение или тайм-аут прерывают серию без повторной попытки. Лимит дочернего процесса составляет 180 секунд, общий лимит этапа `verification/system_contracts.py` в `verify.py` равен 600 секундам. На хосте с ограниченной памятью доступен последовательный режим `python3 -B verification/system_contracts.py --rust --serial`.

Первый локальный пример можно проверить через `./aid guide retry --example | ./aid check -`. Для [сверки всей справки](guide.md) после сборки обеих версий `aidc-rs` запустите `python3 -B -m verification.guide`.

Для [инкрементальных проверок](incremental.md) запустите `python3 -B -m verification.proof_edits`. Сценарий проверяет оба профиля Rust и Python, изменения зависимостей между запросами, отказы и отсутствие повторного использования после `UNKNOWN`. Дополнительный вариант `--serpent ../Serpent` требует локальную поставку игры.

Для [конечных моделей](finite.md) запустите `PYTHONPATH=tests python3 -B -m unittest -v test_finite`. После сборки `aidc-rs` проверку состояний и переходов на четырёх целях выполняет `python3 -B -m verification.finite_models`. Сравнение со специализированным поиском по модели IPC запускается командой `python3 -B -m verification.finite_protocol`.

Для [генерации и сокращения](cases.md) используйте `PYTHONPATH=tests python3 -B -m unittest -v test_cases` и `python3 -B -m verification.case_corpus`. При наличии проверенной внешней поставки `python3 -B -m verification.serpent_cases ../Serpent` находит два различия, повторяет их с обоими фронтендами и сверяет границы целочисленным перебором.

Команда `python3 -B -m verification.reduced_witnesses` открывает [архивные отчёты](mutations.md#сокращение-проверенного-примера), заново проверяет исходное нарушение и ищет краткую версию тех же входных данных. Вариант `PYTHONPATH=tests python3 -B -m unittest -v test_replay_shrink` использует небольшие локальные примеры.

На локальной поставке Serpent выполните `python3 -B -m verification.serpent_maps ../Serpent --samples 20`. Стенд [экспорта Wasm](wasm-host.md#таблицы-созданные-оптимизатором) проверяет восемь сборок через библиотеку и CLI, все клетки карты и сохранность памяти хоста.

Для [проверки игры и её усиленной версии](serpent.md#повторение) доступны отдельные стенды. Без внешнего проекта можно проверить [сохранение кадра](frames.md), [страницы кольца](buffers.md#адрес-страницы-до-цикла) и [подготовку двух координат](sumsq.md#происхождение-компонент).

```bash
python3 -B verify.py --portable --report build/portable.md
```

Достаточно Python 3.11+. Этот режим проверяет типы и ресурсы, целостность графа, модель выполнения, диагностику, интерфейсы, разбор ограниченного IR и программы с линейными ресурсами `slot` и `receipt`. Проверяется совпадение исходного IR IPC с эталоном. Библиотека LLVM, решатель Z3, компилятор C и Node.js не загружаются. Для сравнения с Rust можно добавить `--rust`.

## Режимы и зависимости

При повторении на рабочем хосте с локальным комплектом в `build/host-tools` можно добавить исполняемые файлы только в окружение текущего терминала. Этот каталог исключён из Git. В чистом клоне используйте установленные на хосте инструменты из таблицы.

```bash
if test -d build/host-tools/bin; then
    (cd build/host-tools && sha256sum --quiet -c SHA256SUMS) && export PATH="$PWD/build/host-tools/bin:$PATH"
fi
```

| Вариант | Что выполняется | Дополнительно к Python |
|---|---|---|
| `--portable` | Быстрый прогон без генерации машинного кода | Ничего |
| Без флагов | Весь набор Python, LLVM, Z3, C11, Wasm32, ELF, проверка книги и руководств | Linux AArch64 или x86‑64, LLVM 19.1 с дизассемблерами, cc с заголовками C11 и pthread, GNU nm, libz3.so.4, Node.js |
| `--rust` | Сборка и тестирование [фронтенда Rust](rust.md), сравнение с Python. При запуске машинных стендов используется совпавший IR Rust | Cargo и rustc 1.88+ |
| `--cross` | Повторная сборка эталонных листингов, нативный перебор слияний, три гостевых архитектуры и связанные модули Wasm32 | Clang, LLD с `ld.lld` и `wasm-ld`, команды `qemu-aarch64`, `qemu-riscv64`, `qemu-x86_64` |
| `--aid-core ПУТЬ` | Сверка с [крейтами закреплённой ревизии](aid-core.md), запуск кода из документации и стенда очереди | Git, tar, Cargo, rustc и локальный Git-клон с выбранным коммитом |
| `--aid-core-revision ИМЯ` | Выбор снимка для всего прогона, включая EL0 и UEFI | Только с `--aid-core`. По умолчанию `029271e`, второй вариант `23f58dc` |
| `--live` | [Реальные очереди SQ/CQ](live.md) в гостевом AID Core. Если профиль не задан, запускаются пять прямых загрузок | Локальный `--aid-core` и зависимости выбранной загрузки |
| `--modular` | [Клиент с фиксированными полями и проверенным опросом CQ](live.md#модульный-клиент) | Требуется `--live` |
| `--specialized` | Дополнительные процедуры выбора строки при N = 8. Сочетается с `--modular` | Требуется `--live` |
| `--qemu` | Пять прямых загрузок A0 | `--aid-core`, `qemu-system-aarch64`, цель Rust `aarch64-unknown-none-softfloat` и binutils для AArch64 |
| `--uefi` | Загрузка A2 с 12 vCPU, EDK2, ACPI и страницами 16 КиБ | Зависимости прямой загрузки, EDK2 и цель Rust `aarch64-unknown-uefi`. Сам флаг `--qemu` необязателен |

Флаги расширяют основной прогон за исключением `--portable`, который выбирает подмножество без нативных тестов. При нём доступны `--rust` и `--report`. Git при сохранении отчёта нужен только для идентификации коммита. Если библиотека LLVM установлена в нестандартном каталоге, укажите её абсолютный путь в `AID_LIBLLVM`.

## Блоки записей

[Проверки рядов](blocks.md#повторение) доступны без внешних примеров. В `--rust --cross` входят `verification.blocks` и однократный `verification.block_scale`. Для [сверки с Front](front.md#блоки-ячеек) укажите путь к проекту. Бенчмарк выполняйте отдельно от остальных тестов.

## Повторение на внешних проектах

Для [проверки чужого подтверждения](harbor-contracts.md#локальный-повтор) выполните `python3 -B -m verification.harbor.obligations ../Harbor` после сборки `check_corpus` в обоих профилях. Флаг `--out` сохраняет локальную редакцию контракта, отдельные наблюдатели и воспроизводимый маршрут. В команде `python3 -B -m verification.harbor.proofs ../Harbor --obligations --samples 20` сравнивается время доказательства на том же теле.

Для [Harbor](harbor.md#автономная-версия-с-привязкой-к-abi) запустите `python3 -B -m verification.harbor.standalone ../Harbor --out build/harbor-checked` из корня языка после сборки Rust CLI в режиме release. Каталог `build` должен существовать, а конечный каталог создаёт сценарий. Проверяются точные исходные данные, коды по именам, раскладка полей, три потока, автономная страница и выгруженные журналы. Старая и новая страницы используют разные форматы сохранений.

Для [Tide](tide.md#как-повторить-локально) сначала запустите `python3 -B -m verification.tide prepare ../Tide "$out"` с новым путём. Эта команда сверяет все 321 запись поставки. Сборку и выполнение запускайте в созданной рабочей копии. Для сопоставления численных законов используйте `verification.tide law`.

Численные подмены [проверьте отдельно](tide.md#контрпример-и-воспроизводимый-вход) командой `python3 -B -m verification.tide_controls ../Tide --groups 8 1`. Для сравнения только доказательств укажите `--proof-only`. С `--execution-only` выполняется самостоятельный клиент C11 для проверки изменений численного состояния.

Проверка [компактного контракта](tide.md#компактное-описание-численного-результата) запускается через `python3 -B -m verification.tide_nan ../Tide --samples 20`. Режимы `proof`, `artifacts` и `controls` можно запускать независимо. Короткие тесты `PYTHONPATH=tests python3 -B -m unittest -v test_nan_contract` не требуют внешнего проекта.

Нужны локальные каталоги Front и Horizon и отдельная копия [Echo](echo.md) на `a752bcd`. В командах ниже они находятся рядом с репозиторием языка. Входные программы проверяются по хешам. Для Horizon требуются также файлы Wasm из поставки. Сборка языка и проверка собственных примеров от этих каталогов не зависят.

```bash
cargo build --offline --locked --release --bin aidc-rs
python3 -B -m verification.arithmetic.front ../Front --cross
python3 -B -m verification.blocks ../Front
python3 -B -m verification.front_mixed ../Front
python3 -B -m verification.block_edges
python3 -B -m verification.arithmetic.writes ../Horizon
python3 -B -m verification.arithmetic.precision ../Horizon
python3 -B -m verification.arithmetic.angle_horizon ../Horizon
python3 -B -m verification.arithmetic.horizon ../Horizon --samples 5 --cross
python3 -B -m verification.arithmetic.echo ../Echo
```

Сначала проверяются последствия преждевременной записи, изменение контракта и границы блока, затем обе точности Horizon и варианты арифметики Echo. Для [суммирования в смешанной точности](front.md#сетка-f32-и-накопители-f64) требуется снимок `build/start.bin` из поставки Front. Для браузерных испытаний и воспроизведения полных приложений см. [Front](front.md#повторение), [Horizon](horizon.md) и [Echo](echo.md).

## Модули Wasm для хоста

Для [записей и перечислений из ABI](wasm-host.md#доступ-к-записи-из-javascript-и-typescript) запустите `python3 -B -m verification.records_host`. Этот опыт входит в полный режим `--rust` и в CI языка. Флаг `--typescript` у отдельного стенда добавляет сверку объявлений с помощью `tsc`.

В `--cross` входит [проверка явных экспортов](wasm-host.md#повторение). Нужны Node и `wasm-ld`. С флагом `--typescript` стенд дополнительно проверяет сгенерированные сигнатуры компилятором `tsc`.

```bash
python3 -B -m verification.wasm_exports --rust
python3 -B -m verification.wasm_exports --rust --typescript
```

## Арифметика

После сборки Rust из раздела выше выполните команды для [целого деления](arithmetic.md). Сценарий `machine` требует те же инструменты, что и `--cross`.

```bash
PYTHONPATH=tests python3 -B -m unittest -v test_core.LexerTests test_division test_signed test_ordered_math test_floating test_conversions
python3 -B verification/system_contracts.py --rust
python3 -B -m verification.arithmetic.machine division signed floating conversions
python3 -B -m verification.arithmetic.conversions
python3 -B -m verification.arithmetic.product
python3 -B -m verification.arithmetic.fixed
python3 -B -m verification.arithmetic.float_model
python3 -B -m verification.arithmetic.float_checks --samples 8
python3 -B -m verification.arithmetic.horizon
python3 -B -m verification.arithmetic.precision
python3 -B -m verification.arithmetic.angle_proof
python3 -B -m verification.arithmetic.angles
python3 -B -m verification.arithmetic.writes
python3 -B -m verification.lexer_parity
python3 -B -m verification.lexer_rust
```

[Модель FP](floating.md) сверяется со стандартными функциями C на хосте. Сценарий `float_checks` требует `check_corpus` в обеих сборках, утилиту Z3 и нативный Rust. Он сопоставляет два варианта циклов и два размера групп доказательства, собирает привязки и запускает клиент. Два самостоятельных запроса для корня воспроизводятся в каждом новом процессе Z3. Для измерения на одном ядре запустите команду через `taskset -c` с доступным номером CPU.

Для [преобразований](arithmetic.md#переход-к-целому-типу) `conversions` читает общий для двух фронтендов IR и независимо проверяет условия перехода ко всем четырём целевым типам. Ожидается `unsat` для несовпадения с математической областью и `sat` после намеренной порчи каждой из 24 ветвей. Отдельно `machine conversions` сравнивает сборки с контрактами и без них, компонует [клиент C11](../verification/arithmetic/conversions.c) и проверяет значения и сохранность буферов.

Для [Horizon](horizon.md#время-доказательства) можно передать путь к локальным исходникам и флаги `--samples 20 --cross`. Выполняются сравнение двух кодировок, мутации ранней записи и побайтная сверка при стирании контрактов. Без внешнего каталога остаётся самостоятельная проверка сравнения частных.

## Циклы в LLVM IR

Для сравнения программ после упрощения логических условий соберите `cargo build --locked --offline --release --example check_corpus` и запустите `python3 -B -m verification.arithmetic.flag_objects --cross`. [Стенд](../verification/arithmetic/flag_objects.py) собирает контрольный компилятор из локального архива `76d1e74`. Для этого нужна история Git. Принимаются только полные ответы. Для программ с изменившимся IR результаты обеих реализаций проверяются по модели на фиксированной сетке входов. Без `--cross` исполняется только нативный клиент. Сравнение прошлых ревизий не входит в обычную сборку.

Для [логических переменных](boolean.md) выполните `python3 -B -m verification.loops.flags --cross` после сборки `aidc-rs` в профиле release. В полном прогоне этот шаг включён при сочетании `--rust --cross`. Без `--cross` стенд запускает только нативный клиент C11. На каждом процессорном профиле проверяются семь стратегий, четыре уровня оптимизации и 18 432 строки входов для каждой из пяти процедур. В Node те же строки подаются напрямую в выбранные экспорты 28 модулей Wasm. Проверяется сохранность входной памяти. Для `keep` дополнительно требуется по одному обратному ребру на процедуру в исходном IR.

[Проверка формы IR](loops.md) использует LLVM 19.1, Z3 и инструменты `--cross`. Без флага `--matrix` выполняются 16 сравнений на O0 и O2. С ним добавляются все уровни оптимизации, режимы `auto` и `keep`, а также второй профиль x86‑64. Флаг `--rust` требует точного совпадения с независимо выпущенным IR.

```bash
cargo build --offline --locked --release --bin aidc-rs
cargo test --offline --locked --test frontend loop
PYTHONPATH=tests python3 -B -m unittest test_loop_ir
python3 -B -m verification.loops.schedule --rust
python3 -B -m verification.loops.history --rust
python3 -B -m verification.loops.checks --rust --cross --matrix
python3 -B -m verification.loops.sweep
python3 -B -m verification.loops.frame
python3 -B -m verification.vector.baseline --loops
```

Для [данных](../verification/loops/arrays.aid) и [протоколов](../verification/loops/protocol.aid) используются эталонные скалярные вычисления на C, проверки курсоров и соседних слов. В Wasm дополнительно проверяется край линейной памяти. Тайминги эмулятора не используются для оценки производительности.

`schedule` проверяет арифметику и порядок индексов вплоть до верхнего края `u64`. `history` анализирует символы из настоящего объекта AArch64 и отвергает непокрытые инструкции. Оба стенда и малая матрица входят в обычный `verify.py`. Дополнительный `sweep` выполняет все семь режимов на сгенерированных программах с несколькими изменяемыми переменными и ранними выходами. Для `baseline --loops` нужна локальная история Git с `3c68d58`. Сверяются все примеры той ревизии со штатными флагами и явными профилями SIMD на O0–O3.

Для [повторения замеров](loops-performance.md#пересчёт-и-повторение) доступны отдельные стенды времени исполнения и компиляции. Команда `python3 -B -m verification.loops.replay` проверяет сохранённые числа без внешних проектов.

[Отдельная проверка FrameGate](../verification/loops/frame.py) использует локальные [исходник с 20 условиями](../verification/lab/FrameGateOrdered.aid) и [входные данные](../verification/lab/framegate.json). Для проверки нужны оба фронтенда и LLVM с поддержкой AArch64. На декодированных инструкциях O1–O3 проверяются наблюдения двух сигналов, выбор полей обеих записей и три последовательных действия release. Для [одновременного выпуска и отрицательных контролей измерений](../verification/logs/2026-12-29-loop-audit.md) есть отдельные команды.

Флаг `--cross` полного прогона включает также `python3 -B -m verification.loops.wasm_masks --rust`. Этот стенд использует только сгенерированные программы, `wasm-ld` и Node. Он сверяет автоматическую стратегию с полной развёрткой и сохранением цикла на коротких свёртках с разным числом входов.

## Векторные вычисления

Обычный `verify.py` включает [стенд SIMD](simd.md#независимая-сверка) с проверкой на текущем хосте Linux AArch64 или x86‑64. С `--cross` добавляются исполняемые ELF для QEMU user-mode и связанный модуль Wasm для Node. Нужны перечисленные выше инструменты, QEMU с RVV 1.0, SSE2, AVX2 и NEON, а также Node с Wasm SIMD128. Встроенный корпус не зависит от внешних проектов.

```bash
cargo build --offline --locked --release --bin aidc-rs
PYTHONPATH=tests python3 -B -m unittest test_simd test_reductions test_vector_evidence
python3 -B -m verification.vector.bounds
python3 -B -m verification.vector.checks --rust --cross
```

Дополнительная команда `python3 -B -m verification.vector.sweep --rust` генерирует [72 программы](../verification/vector/sweep.py) с фиксированными начальными значениями генератора. Нужны зависимости `--cross` и готовый `aidc-rs`. На входах с нулями, максимальными словами, одним выделенным элементом, случайными данными и значениями у старшего бита каждый результат сравнивается с интерпретатором AID. С флагом `--rust` стенд также собирает [один клиент Rust](../verification/vector/caller.rs) и по очереди подставляет восемь разделяемых библиотек хоста. Он загружает объявления, полученные из ABI AID. На каждой проверке одна из входных областей для чтения совпадает с другой либо смещена на одно слово. Записываемые массивы всегда отдельные.

Для сверки [исходного выпуска с версией SIMD](../verification/vector/baseline.py) выполните `python3 -B -m verification.vector.baseline`. Нужны локальные объекты Git для `ce5a84e` и `27e934a`, команды `tar` и `diff`. Флаг `--head` выбирает в качестве второй версии текущий коммит. Проверка извлекает обе версии в отдельные временные каталоги и сравнивает байты на прежних примерах языка без флага `--simd`.

Для [отдельной проверки](../verification/vector/checks.py) всех примеров добавьте `--examples`. Библиотека `examples/modules/math.aid` подключается перед `main.aid`. Процедуры с атомарными и линейными ресурсами получают ожидаемый `E07` на Wasm. Остальные программы собираются на O0–O3. Параметр `--case` дополнительно читает выпуск AID-vs-Rust с закреплёнными хешами трёх файлов. В варианте для Wasm из этого выпуска используется только выбор очереди.

Две необязательные команды измеряют время на хосте. Выполняйте их без параллельной нагрузки. В `CPU` укажите доступный логический процессор. Сравнение с Rust требует установленной стандартной целевой библиотеки для хоста, GCC, GNU ld, `objcopy` и `nm`. Для x86‑64 с доступным AVX2 можно добавить `--profile avx2`. Измерения четырёх вариантов преобразования массивов с Vesper и AID Ark рассчитаны на Linux AArch64. Скрипты читают входы по хешам, собирают во временных каталогах, не запускают готовые программы из поставок и не загружают зависимости.

```bash
cpu="${CPU:-$(python3 -B -c 'import os; print(min(os.sched_getaffinity(0)))')}"
out="$(mktemp -d)"
python3 -B -m verification.vector.checks --rust --cross --examples --case ../AID-vs-Rust
python3 -B -m verification.vector.standalone ../AID-vs-Rust --cpu "$cpu" --out "$out/objects.json"
python3 -B -m verification.vector.dispatch ../AID-vs-Rust --cpu "$cpu" --out "$out/dispatch"
python3 -B -m verification.vector.kernels --ark ../AID-Ark-1.0 --vesper ../Vesper \
    --cpu "$cpu" --out "$out/kernels.json"
```

Команда `standalone` требует также `ld.lld`. Она проверяет диспетчер отдельно, сверяет исходные объекты x86‑64 с суммами из поставки и измеряет затраты на выпуск объекта на хосте. У обеих реализаций фронтенда проверяется один и тот же исходник.

Для диспетчера [проверка линковки](../verification/vector/linked.py) сравнивает инструкции таймируемых функций с объектами. Разрешены только известные формы ссылок на таблицу констант. Проверяются изменённые биты смещения, целевой адрес и содержимое. В файлах `O*-aid_default-*.csv` колонки `rust_*` и значение `first=rust` обозначают вторую реализацию AID, собранную без SIMD. Имена колонок сохраняют формат общего драйвера.

## Эксперимент matrix

Для [транспонирования с переменным шагом](matrix-pitch.md#как-повторить) после сборки Rust запустите `python3 -B -m unittest -v verification.research.matrix.test_variable`, затем `python3 -B -m verification.research.matrix.variable --json layout.json` с новым путём отчёта. Отдельные запуски `verification.research.matrix.pitch_cost` измеряют нативное выполнение на одном процессоре.

[Драйвер матричных вычислений](matrix.md) использует два анализатора. Для эксперимента соберите также пример Rust `matrix-spec`. Обычная сборка языка не требует этого примера и не принимает новую грамматику.

```bash
cargo build --offline --locked --release --features research-matrix --bin aidc-rs --example matrix-spec
cargo test --offline --locked --features research-matrix --lib matrix_experiment
python3 -B -m unittest -v verification.research.matrix.test_matrix \
    verification.research.matrix.test_fusion verification.research.matrix.test_comparison \
    verification.research.matrix.test_physical
python3 -B -m verification.research.matrix.parity
p=verification/research/matrix/cases
python3 -B -m verification.research.matrix run "$p/transform.aid" --input "$p/transform.json"
python3 -B -m verification.research.matrix prove "$p/matmul.aid" --simd neon -O3 --strict
```

`parity` перебирает индексные переменные двух матриц при трёх осях одинаковой длины. Вариант на обычном AID проверяется как с условиями статуса, так и с точным результатом. Контрпримеры `E72` возвращаются в интерпретатор. Тесты повреждают копии IR и моделируют отказ решателя. При отказе обязательной проверки каталог с программой появиться не должен.

Для проверки готового кода дополнительно нужны `clang-19`, `cc`, LLD, `wasm-ld`, Node, нативная библиотека Rust и QEMU user‑mode для AArch64, x86‑64 и RV64. Быстрый режим `--quick` оставляет только O3 и базовый SIMD каждой цели. В полном режиме используются все уровни и профили. Архивы SMT для готовых AArch64‑символов можно воспроизвести непосредственно в Z3. Должно получиться 168 ответов `unsat`.

```bash
work=$(mktemp -d)
python3 -B -m verification.research.matrix.cross --json "$work/targets.json"
python3 -B -m verification.research.matrix.aarch64 --json "$work/a64.json" --export "$work/elf"
for query in "$work"/elf/*.smt2
do
  z3 "$query"
done
```

Чтобы повторить независимую проверку всех файлов SMT‑LIB из семи каталогов примеров, можно выполнить следующую команду. При LLVM 19.1.7 для AArch64 O3 с NEON получено 676 ответов `unsat`. Повторяющиеся скрипты, например после выбора базы, посчитаны оба раза. В `clear` ожидается переход на базу с указанием причины в `checked.rejected`.

```bash
python3 -B - <<'PY'
from pathlib import Path
import subprocess
from verification.research.matrix.compiler import build

count = 0
for path in sorted(Path('verification/research/matrix/cases').glob('*.aid')):
    checked, files = build(path.read_text(), target='aarch64', profile='neon', opt=3)
    print(path.stem, checked.decision, checked.rejected or '')
    for name, script in files.items():
        if name.endswith('.smt2'):
            answers = subprocess.check_output(['z3', '-in', '-smt2'], input=script, timeout=60).split()
            if not answers or answers != [b'unsat'] * script.count(b'(check-sat'):
                raise SystemExit(f'{path.name} {name} {answers}')
            count += len(answers)
print('UNSAT', count)
PY
```

Проверка границ страниц требует Linux с `mmap` и `mprotect`. Цель для исполняемого теста соответствует хосту. Проверка минимума произведений использует фиксированный экспорт для AArch64. У неё число исторических повторов задаётся отдельно. Эти повторы необязательны и не влияют на допуск.

```bash
python3 -B -m verification.research.matrix.boundaries
python3 -B -m verification.research.matrix.mutations
CPU=6
work=$(mktemp -d)
taskset -c "$CPU" python3 -B -m verification.research.matrix.products \
    --previous 2 --json "$work/products.json"
```

Для [замера матричных вычислений](matrix-performance.md) на Linux задайте доступное ядро `CPU`. Используйте `cc`, GNU `objcopy` и свободный процессор. Сравнение в исходных измерениях выполнено при `CPU=6`. Повторный запуск требует нового имени каждого JSON.

```bash
CPU=6
work=$(mktemp -d)
for opt in 2 3
do
  python3 -B -m verification.research.matrix.timing --cpu "$CPU" -O"$opt" --json "$work/o$opt.json"
done
python3 -B -m verification.research.matrix.timing --cpu "$CPU" -O3 \
    --sets 3 --reps 262144 --json "$work/repeat.json"
for n in 1 2 3 4 5 6 7 8
do
  python3 -B -m verification.research.matrix.timing --cpu "$CPU" -O3 \
    --extent "$n" --sets 1 --reps 65536 --proofs 1 --json "$work/side-$n.json"
done
for opt in 2 3
do
  for n in 7 8
  do
    python3 -B -m verification.research.matrix.timing --cpu "$CPU" -O"$opt" \
      --extent "$n" --compare-auto --sets 2 --reps 65536 --proofs 2 --json "$work/guard-$opt-$n.json"
  done
done
python3 -B -m verification.research.matrix.replay
```

`--compare-auto` меняет набор четырёх вариантов и сравнивает в профиле SIMD принудительную группировку со стратегией `auto`. Команда `replay` читает журналы из репозитория и проверяет статистику без повторного запуска машинного кода.

Для [проверки транспонирования окна и адресов RVV](matrix-physical.md) используется та же сборка двух фронтендов с включённым экспериментом. Следующие команды проверяют также [отдельный эталон](matrix.md#сравнение-с-отдельным-эталоном) и [две последовательные стадии](matrix-fusion.md).

```bash
work="$(mktemp -d)"
python3 -B -m verification.research.matrix.reference_checks --json "$work/law.json"
python3 -B -m verification.research.matrix.fusion_cross
python3 -B -m verification.research.matrix.physical --json "$work/surface.json"
```

## Проверки протокольного языка

Переносимая проверка включает объявления, типы, диагностику и [перебор линейных программ](../verification/protocol.py). Примеры с `ensures` проверяются в полном режиме с Z3. Запуск компилятора на такой программе без решателя приводит к E74.

```bash
python3 -B -m unittest discover -s tests -p test_postconditions.py -v
python3 -B verification/rust_frontend.py
python3 -B verification/postconditions.py --rust
python3 -B verification/records.py --rust
python3 -B verification/record_layouts.py --rust --cross
python3 -B verification/record_edges.py --rust --cross
python3 -B verification/typed_rings.py --rust
python3 -B verification/ordered_a64.py --rust
```

[Стенд постусловий](../verification/postconditions.py) сравнивает два фронтенда с ожидаемыми исходами, повторяет экспортированные запросы в свежих контекстах Z3 и проверяет остановку при ошибках решателя. В режиме `--rust` к нему добавляется систематическая замена и удаление лексем во всех примерах с `ensures`. [Вызовы из C11 и Rust](../verification/records.py) проверяют выравнивание, байты между полями, коды и состояние обоих курсоров при успехе и отказе. [Машинная проверка нескольких ресурсов](../verification/ordered_a64.py) сравнивает значения, адреса и порядок на всех путях четырёх процедур AArch64. [Проверка SQ/CQ](../verification/typed_rings.py) сопоставляет представления строк и машинный код. В `--cross` часть на C11 повторяется на трёх архитектурах в QEMU.

Отдельный [перебор раскладок](../verification/record_layouts.py) запускается вручную. Он проверяет все сочетания полей 32 и 64 бита до длины 8, затем четыре шаблона для каждой длины 31, 32, 33, 63 и 64. Часть полей имеет номинальный тип. Задействованы максимальные коды `u32` и `u64`. Python сравнивает каждый размер, выравнивание, смещение и промежуток с `ctypes.Structure` и проверяет порядок чтений, полей и release-записей. Каждая корректная программа порождает четыре недопустимые с пропуском поля, неполным чтением, повторной записью и неверным типом кода.

Базовый запуск требует Python и компилятора C11 на 64-битном хосте. `--cross` добавляет проверку заголовков в Clang для AArch64, RV64 и x86‑64. `--rust` требует собранных через `verification/rust_frontend.py` программ сравнения и проверяет статические утверждения размеров и смещений в Rust на хосте. Эти проверки компиляции заголовков дополняют исполнение конкретных нативных вызовов.

[Граничный стенд](../verification/record_edges.py) запускается отдельно и требует LLVM, libz3, C11 и GNU nm. Он генерирует две 512-байтные записи с 64 полями чередующихся ширин, разным расположением промежутков и кодом успеха `2⁶⁴ − 1`. Для каждой процедуры проверяются 66 постусловий. Затем [клиент на C](../verification/record_edges.c) сверяет каждый байт, соседние контрольные значения и оба курсора при передаче и отмене. Уровни оптимизации от O0 до O3. По умолчанию исполняется только нативный профиль хоста. `--cross` добавляет три запускаемых в QEMU user-mode архитектуры, `--rust` включает сверку обоих IR.

В профиле Wasm32 [проверка пакета](../verification/protocol_wasm.aid) использует только входную структуру и целочисленные коды. [Стенд Node.js](../verification/wasm.py) проверяет все четыре исхода, беззнаковые границы `u64`, смещения 0, 8 и 16 в строке длиной 24 байта и сохранность байтов вплоть до конца линейной памяти. В стандартном режиме выполняется объект O2 без релокаций. В `--cross` дополнительно выполняются связанные `wasm-ld` модули O0 и O2. Атомарные и линейные ресурсы в Wasm32 по-прежнему отклоняются с E07.

## Системные модули и повторы

Для [полного шага CGLS](solver.md#как-повторить) доступны `python3 -B -m verification.solver_controls`, `python3 -B -m verification.solver_machine` и `python3 -B -m verification.solver_queries --samples 20`. Эти три стенда работают без внешнего проекта. Опция `--export` последней команды сохраняет полный набор SMT-LIB в новом каталоге. У проверок независимого численного решения и браузера свои зависимости.

Для [буферов известной ёмкости](buffers.md) выполните `python3 -B -m verification.buffers`. Вариант `--samples 20` сравнивает размеры экспортов и время проверки при шести ёмкостях. Внешняя копия Scan для этих команд не требуется.

Для [срезов памяти](slices.md) выполните `python3 -B -m verification.slices`. Вариант `--samples 20` проверяет экспортированные запросы в отдельных процессах Z3.

Для [модульной проверки изменяемых аргументов](internal.md) запустите `python3 -B -m verification.composition`. Для отдельных повторов экспортов в новых процессах Z3 используйте `python3 -B -m verification.composition --samples 20`. Первый вариант требует инструментов перекрёстной сборки и запуска.

### Совместимость с ранними наборами

[Проверка исторических программ](../verification/legacy_systems.py) требует локальной истории Git, `tar` и двух сборок Rust. Три фиксированные ревизии экспортируются через `git archive` без замены объектов и без обращения к сети. В изолированном процессе запускается прежний генератор программ с ожидаемыми решениями. До проверки сверяются число примеров и SHA-256 их упорядоченного списка. Все программы проверяются нынешними компиляторами, включая старые исходники `retry` с пятью отрицательными контролями каждой редакции.

```bash
cargo build --locked --offline --example check_corpus
cargo build --locked --offline --release --example check_corpus
python3 -B -m verification.legacy_systems
```

Для [трёх серий](../verification/logs/2026-12-29-advice-legacy.txt) проверяются исходные коды диагностик, совпадение позиций в современных Python и Rust и равенство исходного IR двух фронтендов принятых программ. Это сравнение решений. Сопоставление машинных артефактов выполняет отдельная команда `python3 -B -m verification.vector.baseline --advice`.

### Текущие программы

Для проверок с `--rust` сначала создайте обе сборки `check_corpus` и CLI через `verification/rust_frontend.py`. Первая команда ниже также запускает стандартный корпус фронтендов.

```bash
python3 -B verification/rust_frontend.py
python3 -B verification/retry_contracts.py --rust
python3 -B verification/system_contracts.py --rust
python3 -B verification/observations.py --rust --mutations
python3 -B verification/retry_a64.py --rust
python3 -B verification/observe_a64.py --rust
python3 -B verification/systems.py --rust --cross
python3 -B verification/retry_sizes.py --rust
```

[Факты на рёбрах повторов](../verification/retry_contracts.py) входят в переносимую проверку. Системные контракты, [история чтений](observations.md) и анализ AArch64 входят в полную проверку. Опция `--mutations` добавляет отдельное удаление и замену токенов в двенадцати программах. [Стенд C11](../verification/systems.c) проверяет все 13 примеров из `examples/systems` на хосте и с `--cross` на трёх целях QEMU при O0–O3. Для [сравнения размеров](../verification/retry_sizes.py) дополнительно нужен коммит `35c69d3` в местной истории Git. Стенд запрещает сетевую подкачку и запускает прежний компилятор во временном каталоге.

## Время жизни фактов SSA

```bash
PYTHONPATH=tests python3 -B -m unittest test_liveness test_joins test_retry_facts
python3 -B verification/flow_liveness.py
```

[Дифференциальная проверка](../verification/flow_liveness.py) повторяет исходные испытания с сохранением всех скалярных фактов. Сверяются IR и запросы доказательства принятых программ, код, координаты и причина отказа отклонённых. На графах со слияниями отдельно проверяются разворот ветвей, смена границ, инверсия `is`, повреждение входов `phi`, снятие маски, удаление операций записи, подготовки полей и изменения прав. В этой части сверяются структурные решения и бюджеты вызовов. Принятый структурным проходом изменённый граф не поступает в генератор кода.

## Порядок сигналов и полнота контрактов

После сборки фронтендов можно отдельно сравнить все пять пределов повторов, воспроизвести проверки [FrameGate](mutations.md) и измерить стоимость проверки порядка. Передавайте новые пути для результатов.

```bash
python3 -B verification/event_order.py --rust --all-limits -o order-check.json
python3 -B verification/order_cost.py --rounds 20 -o order-cost.json
python3 -B verification/frame_gate.py --rust --all-sites -o frame-run
python3 -B aidc.py replay frame-run/FrameGate.json --case buffer --rust
```

Стандартный прогон включает проверки `before` и небольшие контроли семантического сравнения. Полный перебор изменений, воспроизведение всех четырнадцати случаев и измерение времени запускаются отдельно. Файлы мутаций содержат исходный код.

## Внешний пример Vesper

[Стенд](../verification/vesper.py) запускается отдельно при наличии предоставленной копии Vesper. `python3 -B verification/vesper.py ../Vesper --rust` проверяет пересечение причин отказа, проекцию и каналы пикселей. Опция `--reports` добавляет 200 пар правок из внешних отчётов. Для запуска с Rust нужны обе сборки `check_corpus`. [Порядок действий и границы выводов](vesper.md#как-повторить)

После сборки `aidc-rs` в режиме release запустите `python3 -B verification/vesper_mutations.py ../Vesper --rust`. [Этот стенд](../verification/vesper_mutations.py) сверяет манифест и два исходника, создаёт четыре отчёта, проверяет 40 сочетаний конфликтов и воспроизводит все 138 случаев через CLI. Для проверки без внешней поставки есть [пример copy3](mutations.md#приоритет-отказов-и-запись-в-одной-итерации).

## Группы условий

После сборки `aidc-rs` и `check_corpus` в debug и release запустите `python3 -B verification/grouped_proofs.py --corpus`. Стенд сверяет отдельные и групповые ответы, имитирует `UNKNOWN` и проверяет точный контекст диагностики Rust. Для Python используются `test_proof_groups`, `test_claim_strategy`, `test_proof_profile` и `test_unknown_export`. Доступны [изолированные процессы на Mosaic](proof-groups.md#повторение) и [парная проверка сценариев из Ark, Strata и Tide](proof-groups.md#измерения-на-локальных-программах).

При наличии в локальной истории ревизии `45cc579` команда `python3 -B -m verification.symbolic_witnesses` воспроизводит расхождения [индексов символического диапазона](symbolic-all.md#как-выбирается-индекс-контрпримера). Проверки без старого архива доступны через `PYTHONPATH=tests python3 -B -m unittest -q test_symbolic_witness`.

## Проверка передачи данных

Для [контроля на двух процедурах](handoff.md#запуск-без-внешнего-проекта) запустите `PYTHONPATH=tests python3 -B -m unittest -v test_handoff test_handoff_plan test_handoff_adapter`. Команда `python3 -B aidc.py handoff verification/lab/Handoff.aid --plan verification/lab/Handoff.json --rust` добавляет независимый компилятор.

Для [проверки адаптера](handoff.md#сверка-с-адаптером-c11) нужны Clang 19 и LLVM 19.1. Для исполнения также нужны LLD, Node и QEMU user-mode. После сборки `aidc-rs` доступны команды

```bash
python3 -B -m unittest -v verification.handoff.test_adapter
python3 -B -m verification.handoff.checks
python3 -B -m verification.handoff.machine
```

К `checks` можно добавить `--pairs 20` для измерения двух режимов в отдельных процессах с чередующимся порядком. К `machine` можно добавить `--onair ../AID-OnAir-1.0` для [трёх вызовов](onair.md#проверка-передачи-слов). Последний вариант требует локальную поставку OnAir и исследовательский драйвер матриц.

## Сравнение локальных файлов AID

[Стенд](../verification/case_compat.py) читает 138 отдельных файлов из 15 локальных поставок. В выборку вошли и негативные пробы, и части проектов без зависимостей. Принимается только зафиксированный набор путей и контрольных сумм. Ключ `--focus` оставляет шесть ранее медленных входов после общей сверки. Команды запускаются из корня языка при наличии локальных поставок в соседних каталогах.

```bash
PYTHONPATH=tests python3 -B -m unittest -q test_case_compat
python3 -B -m verification.case_compat .. --baseline 18d86d7 --group-claims 1
python3 -B -m verification.case_compat .. --baseline 099d488 --group-claims 8
python3 -B -m verification.case_compat .. --baseline 099d488 --group-claims 8 --focus
```

Для контроля используется [локальный архив Git](../verification/local_control.py) и автономная сборка Cargo. Для каждой ревизии выделен отдельный процесс Python и сохранена отдельная копия исполняемого файла Rust. Из внешней папки загружается только текст AID. Сценарии сборки проектов не запускаются.

Для каждого файла сверяются решения Python и Rust на AArch64. При успехе сравниваются хеши исходного IR, при отказе — код, строка и столбец. Если IR изменился между ревизиями, дополнительно сравниваются объекты и листинги AArch64 O0–O3. Различие O0 показывается отдельно. Изменение на O1–O3 требует анализа, даже когда новый объект меньше.

| Код завершения | Значение |
|---|---|
| 0 | Нет изменений решений и расхождений оптимизированных объектов или листингов, все сравнения завершены |
| 1 | Обнаружена разница решений, фронтендов или оптимизированного выпуска, либо произошла ошибка стенда |
| 3 | Хотя бы одна проверка дала `E74`, других расхождений не обнаружено |

У строки `UNKNOWN` четыре поля в порядке «контроль Python, контроль Rust, новая версия Python, новая версия Rust». Состояние каждой ревизии учитывается отдельно. Один тайм-аут не скрывает разницу установленных решений. В частности, сравнение с `18d86d7` указывает на [изменение `str_wall`](strata.md#геометрия-поля-и-неполный-контракт) и возвращает 1. В стенде нет исключения для этой функции.

## Внешний пример Strata

После сборки фронтендов `python3 -B -m verification.strata.archive ../AID-Strata` сверяет четыре записи контракта и отрицательные варианты. `python3 -B -m verification.strata.c_bindings ../AID-Strata --cross` проверяет заголовки, компоновку и вызовы на хосте, в QEMU user-mode и Node. Для отдельной [проверки C11 без внешнего проекта](../verification/guest_c.py) достаточно `python3 -B verification/cross.py --rust`.

[Проверка упаковки ключа](strata.md#повторение) после сборки `check_corpus` в debug и release и `aidc-rs` в release выполняется командой `python3 -B -m verification.strata.shifts ../AID-Strata`. Для [перебора малых интервалов](../tests/test_left_shift.py) достаточно `PYTHONPATH=tests python3 -B -m unittest -v test_left_shift` без внешних файлов, LLVM и Z3.

## Внешние примеры AID Scope и AID Ark

Стенды читают файлы предоставленных выпусков как данные и сверяют входы по закреплённым манифестам. Для основного `verify.py` эти каталоги не требуются. Полные проверки проектов со сборкой их приложений проводятся только в отдельных копиях.

```bash
cargo build --offline --locked --example check_corpus
cargo build --offline --locked --release --example check_corpus --bin aidc-rs
work="$(mktemp -d)"
python3 -B verification/aid_scope.py ../AID-Scope
python3 -B verification/research/scope_prefix.py ../AID-Scope --export "$work/history"
python3 -B verification/aid_ark.py ../AID-Ark-1.0 --outcomes "$work/outcomes.json"
python3 -B verification/research/ark_proofs.py ../AID-Ark-1.0 --profile "$work/passes.json"
python3 -B verification/research/ark_words.py ../AID-Ark-1.0
```

- [Scope](scope.md) сопоставляет два варианта поиска и контрольное чтение. В `verification/observations.py --rust --all-positions` есть отдельная проверка постоянных и динамических индексов при 7, 8, 16, 32, 64 и 256 местах чтения без внешнего проекта.
- [Ark](ark.md) проверяет достижимость ответов, запись с двумя барьерами на временном файле, арифметические зависимости и ошибки по отдельным словам. В `outcomes.json` для каждого исхода есть допустимые количества чтений, в случае полной проверки достижимого исхода — также минимальная и максимальная длина и короткая трасса.
- Для [замеров](scope.md#стоимость-выбора-по-постоянному-индексу) нужен хост Linux с доступным ядром CPU, libz3 и командой `z3`. При сравнении разных машин считайте проверяемыми результатами формулы, исходы и совпадение артефактов. Времена зависят от окружения и нагрузки.

## Внешний пример Lumen

Требуется исходная поставка AID Lumen 1.0, libz3, Z3 для командной строки и исполняемый файл Rust. [Описание случаев и границы проверки](lumen.md). В качестве `CPU` укажите доступный процессор хоста. Если привязка к ядру недоступна, уберите `taskset -c "$CPU"` и укажите это при сравнении времени.

```bash
cargo build --offline --locked --release --bin aidc-rs
work=$(mktemp -d)
CPU=6
taskset -c "$CPU" python3 -B -m verification.lumen.span ../AID-Lumen-1.0 \
    --previous --export "$work/queries" --json "$work/span.json"
```

Без `--previous` дорогая историческая проверка пропускается. Опция `--export` сохраняет четыре текущих SMT-LIB в новом локальном каталоге. При `--previous` первая проверка воспроизводится в отдельном контексте со старой тактикой. Результат этого контроля может зависеть от хоста. Текущие запросы обязаны дать `unsat`. Условия с контрпримерами и проверка максимальной длины выполняются независимо.

Проверка масок Lumen дополнительно требует LLVM 19.1 и Node с SIMD128. Выполняйте серии по очереди на свободном ядре процессора. У флага `--reverse` обратный порядок создания модулей и распределения их по позициям измерений. Для сравнения в JSON результаты возвращаются в общий порядок политик. Упаковщик берётся из проверенной поставки Lumen, каждый модуль собирается заново во временном каталоге.

```bash
taskset -c "$CPU" python3 -B -m verification.lumen.masks ../AID-Lumen-1.0 \
    --rounds 42 --json "$work/masks.json"
taskset -c "$CPU" python3 -B -m verification.lumen.masks ../AID-Lumen-1.0 \
    --rounds 56 --calls 524288 --json "$work/repeat.json"
taskset -c "$CPU" python3 -B -m verification.lumen.masks ../AID-Lumen-1.0 \
    --rounds 56 --calls 524288 --reverse --json "$work/reverse.json"
```

Проверка кадра использует локальную копию AID Core с доступным коммитом `23f58dc`. Требуются Linux AArch64 или x86‑64 и `rustc` с поддержкой редакции 2024. Временный каталог удаляется после сборки и проверок.

```bash
python3 -B -m verification.lumen.display ../AID-Lumen-1.0 --aid-core ../aid-core-current
```

[Стенд потребителя](../verification/lumen/checks.py) запускает C‑программу и JS из закреплённой поставки только в новом временном каталоге. В нём нет готовых объектов или HTML из поставки. Анализ использует исходники AID, компиляторы хоста, Node, Clang и LLD, `nm`, а с `--cross` ещё QEMU для Linux user-mode. Ключ `--ubsan` включает отдельный прогон через GCC. Для дополнительного прогона с ASan и UBSan передайте `--asan-cc /путь/к/clang` с подходящей для хоста библиотекой. Сборка с ASan проверяет наличие символов обеих библиотек в исполняемом файле. Для Clang с целью Android AArch64 перед запуском проверяется также отсутствие `x18` и `w18` в декодированных функциях. [NDK резервирует этот регистр](https://developer.android.com/ndk/guides/abis#arm64-v8a). Такая проверка ограничена конкретными объектами Lumen и не устанавливает общую совместимость цели AID с Android. Для измерения скорости нужен GNU `objcopy` и отдельный запуск без конкурирующей нагрузки.

```bash
python3 -B -m verification.lumen.contracts ../AID-Lumen-1.0
python3 -B -m verification.lumen.checks ../AID-Lumen-1.0 --cross --ubsan --json "$work/all.json"
python3 -B -m verification.lumen.bench ../AID-Lumen-1.0 --cpu "$CPU" --json "$work/frame.json"
```

После изменений в выборе тактики Z3 можно перепроверить локальные копии внешних примеров вместе. Для двух вариантов `check_corpus` нужны сборки debug и release.

```bash
cargo build --offline --locked --example check_corpus
cargo build --offline --locked --release --example check_corpus --example matrix-spec --bin aidc-rs --features research-matrix
python3 -B verification/aid_scope.py ../AID-Scope
python3 -B verification/aid_ark.py ../AID-Ark-1.0
python3 -B verification/vesper.py ../Vesper --rust --reports
python3 -B -m verification.lumen.contracts ../AID-Lumen-1.0
```

## Совместная проверка внешних случаев

[Решения по пяти памяткам и экспертизе](developer-feedback.md) проверялись на собственных стендах репозитория. Следующий набор повторяет [контрольный запуск](../verification/logs/2026-12-29-advice-cases.txt) с отдельными копиями проектов. Для `AID-check-03be9cd` манифест называется `CHECKSUMS.sha256`. Его матрицы используются в дополнительной проверке на последней строке. Готовые программы и скрипты из внешних поставок для этих команд не нужны.

```bash
set -euo pipefail
export PATH="$PWD/build/host-tools/bin:$PATH"
export PYTHONPATH=tests
work="$(mktemp -d)"
for name in AID-Ark-1.0 AID-Scope AID-Lumen-1.0 AID-Mosaic AID-OnAir-1.0 Vesper AID-vs-Rust; do
    cp -R "../$name" "$work/$name"
    (cd "$work/$name" && sha256sum --quiet -c SHA256SUMS)
done
cp -R ../AID-check-03be9cd "$work/review"
(cd "$work/review" && sha256sum --quiet -c CHECKSUMS.sha256)
cargo build --offline --locked --example check_corpus --bin aidc-rs
cargo build --offline --locked --release --example check_corpus --example matrix-spec \
    --bin aidc-rs --features research-matrix
python3 -B verification/aid_ark.py "$work/AID-Ark-1.0" --outcomes "$work/answers.json"
python3 -B -m verification.outcome_checks "$work/AID-Ark-1.0"
python3 -B verification/aid_scope.py "$work/AID-Scope"
python3 -B -m verification.lumen.contracts "$work/AID-Lumen-1.0"
python3 -B -m verification.onair.pipeline "$work/AID-OnAir-1.0" --json "$work/plan.json"
python3 -B -m verification.mosaic.bounds "$work/AID-Mosaic"
python3 -B verification/vesper.py "$work/Vesper" --rust --reports
python3 -B verification/module_mutations.py --rust
python3 -B -m verification.families.frame
python3 -B verification/frame_gate.py --rust --all-sites
python3 -B verification/event_order.py --rust --all-limits
python3 -B -m verification.loops.frame
python3 -B -m verification.vector.checks --rust --cross --examples --case "$work/AID-vs-Rust"
python3 -B -m verification.research.matrix.shift_checks "$work/review"
```

Отдельные проверки доступны без внешних архивов. [Проверка окон](windows.md#повторение-проверок) собирает собственный пример. Для сравнения версий нужны локальные объекты Git, включая `e69ea0f`. Первая команда ниже сравнивает байты на одинаковых входах, вторая измеряет стоимость проверки текста и графов. Укажите свободное ядро вместо `6`. Порядок в каждой паре меняется, в отчёт входят обе выборки.

```bash
work="$(mktemp -d)"
python3 -B -m verification.vector.baseline --advice
python3 -B verification/bench_verifier.py --advice --rust --cpu 6 \
    --pairs 24 --output "$work/compiler.json"
```

[Аварийный перезапуск Ark](ark-power.md), [профили и измерения Mosaic](mosaic.md), [проверки наблюдателя OnAir](onair.md) и [адаптер Lumen](lumen-session.md) вынесены в отдельные команды. Штатный запуск `verify.py --rust --cross` обходится без этих архивов.

### Проверка токенов без компиляции

`python3 -B -m verification.lexer_rust` [напрямую сравнивает](../verification/lexer_rust.py) лексеры Python и Rust на текстах программ и сгенерированных строках. Нужен `rustc`. Временный исполняемый файл получается из исходного `rust/lib.rs` и [тестовой функции](../verification/lexer_stream.rs), добавленной в памяти. Сборки с отладочными проверками и с `-O` читают входы независимо от Python. Сверяются текст каждого токена, его начальная и конечная позиции, конец файла либо код и диапазон первой ошибки `E01`. Каждую строку проверяют в исходном и нормализованном виде. В Python нормализация выполняется перед входом в лексер, в Rust разбор `CR`, `CRLF` и `LF` выполняет сам лексер.

Два фиксированных примера проверяют пустой вход и границу между дробью с показателем и диапазоном после комментария с символом Unicode. Для дополнительной проверки укажите пути к файлам UTF‑8. Пример для Bash запускает и основной набор, и [локальную проверку внешних примеров](../verification/logs/2026-12-30-tested-lexer.txt).

```bash
python3 -B -m verification.lexer_rust ../Front/{src,experiments,build}/*.aid \
    ../Horizon/{src,experiments,build}/*.aid ../Echo/{examples,verification}/echo/*.aid
```

`python3 -B -m verification.lexer_parity` сравнивает [две реализации на Python](../verification/lexer_parity.py), включая независимый эталон. Выполняются отдельные проверки исходного и нормализованного текста. Для проверки внешних проектов можно использовать уже проверенные по манифестам копии из блока выше. [Контрольная серия](../verification/logs/2026-12-30-lexer-inputs.txt) охватывает 63 файла. Для `.matrix` здесь сопоставляются только токены. Смысл формулы проверяется [самостоятельно](matrix.md).

```bash
python3 -B - "$work" <<'PY'
from pathlib import Path
import sys
from verification.lexer_parity import current, previous, normalize_source

count = records = 0
for folder in ('AID-Ark-1.0', 'AID-Scope', 'AID-Lumen-1.0', 'AID-Mosaic',
               'AID-OnAir-1.0', 'Vesper', 'AID-vs-Rust', 'review'):
    for file in sorted((Path(sys.argv[1]) / folder).rglob('*')):
        if not file.is_file() or file.suffix.lower() not in ('.aid', '.matrix'):
            continue
        text = file.read_bytes().decode('utf-8')
        count += 1
        for variant in (text, normalize_source(text)):
            before = list(previous(variant))
            if before != list(current(variant)):
                raise ValueError(f'lexer mismatch in {file}')
            records += len(before)
if (count, records) != (63, 178250):
    raise ValueError((count, records))
print(count, records)
PY
```

## Ограниченные свойства истории

У [исследовательского прототипа](bounded-all.md) свой запуск. Нужны Z3 и его библиотека. Для контрольных сравнений используйте один и тот же CPU и записывайте параллельную нагрузку. Новый синтаксис в обычных фронтендах не включается.

```bash
cargo build --offline --locked --release --example prefix-proof --features research-prefix
python3 -B verification/research/test_bounded_all.py -v
python3 -B verification/research/test_prefix_parity.py -v
python3 -B verification/research/prefix_cli_cost.py --rounds 20 -o prefix-cli.json
```

## Составные протоколы

Для [модели квоты уведомлений](ipc-quota.md#повторение) используются отдельные исходники и отчёт. Команда `python3 -B -m verification.research.quota ../aid-core-current --rust --replay verification/logs/2026-12-30-ipc-quota.json --show quota-2/confirmed_by_new_signal` повторяет все пять переборов и печатает одну трассу. Достаточно локального снимка `23f58dc` без удалённых репозиториев и собранного `aidc-rs`.

Локальная копия `../aid-core-current` должна содержать коммит `23f58dc7bab433789ab8364e723eaa1bc5b9d025`. Стенд использует только чтение закреплённого Git-объекта. Для базовых испытаний ниже оставьте прежний каталог `../aid-core`.

```bash
python3 -B verification/research/test_ipc_model.py -v
python3 -B verification/research/ipc_model.py ../aid-core-current --rust --depth 32 -o ipc-run.json
python3 -B verification/research/ipc_model.py ../aid-core-current --rust \
    --replay ipc-run.json --show shared-notify
```

[Правила модели](ipc-model.md) включают три положительных сценария и шесть обязательных отказов. В `shared-notify` строка получает отдельный объект на каждое отменяемое ожидание. Отрицательный контроль `unsafe-shared` воспроизводит прежнюю ошибку. Команда `--replay` для исторического отчёта версии 1 сохраняет прежний смысл названий. Проверка не входит в стандартную сборку. При исчерпании бюджета возвращается код 2.

Для [проверки одиннадцати порядков и двухпоточной гонки](ipc-model.md#исполнение-на-aid-core-в-qemu) в отдельном ядре выполните

```bash
cargo test --offline --locked --test one_shot
python3 -B verification/research/test_protocol_guest.py -v
python3 -B verification/research/protocol_guest.py ../aid-core-current --rust --smp 1 2 4 8 12 --uefi
python3 -B verification/research/protocol_totals.py verification/logs/2027-01-01-harbor-guests.txt
python3 -B verification/guest_totals.py verification/logs/2027-01-01-harbor-final-full.md
```

Это дополнительные гостевые программы. В стандартной матрице эти обмены не участвуют.

## Модель памяти и нативный хост

[Инструкции и протокол измерения](arm-memory.md) разделяют модель herd7, физическое исполнение коротких фрагментов litmus7 на доступном Linux AArch64 и нативные вызовы функций AID. Для последних двух команд подставьте номера двух доступных CPU своего AArch64-хоста.

```bash
python3 -B verification/research/test_memory_model.py -v
python3 -B verification/research/memory_model.py --rust -o model.json
taskset -c 4,5 python3 -B verification/research/litmus_native.py --rust --size 10000 --runs 100 -o litmus-host.json
python3 -B verification/research/snapshot_host.py --rust --cpus 4 5 --iterations 1000000 --rounds 4 -o snapshot-host.json
```

## Полная проверка

[Подготовьте клон AID Core и инструменты](aid-core.md#подготовка). Если Rust установлен с помощью rustup, цели добавляются так

```bash
rustup target add aarch64-unknown-none-softfloat aarch64-unknown-uefi
```

Для ориентира на Debian 13 используются пакеты `python3`, `libllvm19`, `libz3-4`, `build-essential`, `binutils`, `nodejs`, `clang-19`, `lld`, `qemu-user`, `qemu-system-arm`, `qemu-efi-aarch64`, `git` и `tar`. На хосте x86‑64 для обработки чужих ELF пригодится `binutils-multiarch`.

```bash
python3 -B verify.py --rust --cross --aid-core ../aid-core --qemu --uefi --live --modular --specialized \
    --report build/full.md
```

Сценарий не скачивает зависимости, не устанавливает ядро и не записывает физический носитель. Машинные тесты запускают свежий код из доверенных исходников. Дополнительные проверки, доступные отдельно

```bash
python3 -B verification/compat.py
python3 -B verification/reproducible.py
python3 -B verification/aid_core.py ../aid-core --rust --queue-repeat 10
```

Первая команда требует историю Git до `37dcc98`, вторая — `sha256sum`, третья — уже собранный `target/release/aidc-rs`. Методики описаны в [проверке графа](compiler.md), [проверке сборки](build.md) и [испытаниях очереди](queue.md).

Для проверки всех 64 полей в цепочке из 64 развилок предусмотрен [отдельный стенд](joins.md#граница-в-64-поля). После `verify.py --rust` можно запустить `python3 -B verification/join_limits.py --rust`. Вариант без `--rust` использует Python, LLVM и нативный C-компилятор.

Для [сравнения размеров машинного кода](../verification/size.md) отдельно выполните `python3 -B verification/size.py ../aid-core`. Сценарий проверяет обе реализации одним C11-корпусом в QEMU user-mode.

Для проверки реакции на неверную метку в госте запустите [отрицательный опыт](live.md#дополнительные-меры-проверки) отдельной командой `python3 -B verification/live_control.py ../aid-core`.

### Контроль параллельного опроса в QEMU

При ошибке встроенной проверки `init` «цепочка с UNDO на границе прохода» сохраните отчёт первого запуска. Для сравнения выполните отдельную серию с тем же компилятором и тем же локальным снимком.

```bash
python3 -B -m verification.poll_control ../aid-core --pairs 3
taskset -c 4,5,7 python3 -B -m verification.poll_control ../aid-core --stock-only 6
python3 -B verification/aid_core.py ../aid-core --rust --qemu --uefi --live --specialized --modular
```

Первая команда извлекает два временных архива. В одном остаётся исходный `init`, в другом устанавливается клиент EL0. В каждой паре загружаются обе системы на четырёх vCPU. Очерёдность меняется от пары к паре. Стенд проверяет хеш общих исходников, неизменность образа `init` в каждой серии и отдельно наличие либо отсутствие клиента. Первая ошибка останавливает запуск. Вторая команда испытывает только исходный `init` на выбранных ядрах хоста. Замените номера на доступные в своей системе. Третья команда независимо проверяет шесть конфигураций с клиентом.

В снимке `029271e` поток, подающий конец цепочки, должен продвинуть хвост очереди одновременно с опросом. Не включайте `-icount` для этого опыта. При ненулевом выходе `aidctl` адаптер читает `@poll` из вывода процесса и свежего `last-report.json`. Поле `sq_advanced` показывает продвижение головы. Семь младших битов `ok_bits` по порядку обозначают успешный вход, получение первого ответа, прохождение нужного числа оборотов, наблюдение метки, отсутствие ошибочной связи, остановку подающего потока и выключение опроса. Поле `missing` перечисляет сброшенные биты. Эти сведения помогают разобрать сбой, если гость успел их записать. Повторный запуск не меняет результат первого.

Второй локальный снимок `23f58dc` удерживает край очереди до появления места сразу для пары и сверяет оба завершения. Разные ревизии затрагивают и другие части ядра, поэтому сравнение не устанавливает причину единичной ошибки. Для отдельного сравнения, запуска гостевой матрицы или полного прогона используйте соответствующую команду.

```bash
python3 -B -m verification.poll_control ../aid-core-current --revision 23f58dc --pairs 3
python3 -B verification/aid_core.py ../aid-core-current --revision 23f58dc --rust --qemu --uefi --live --specialized --modular
python3 -B verify.py --rust --cross --aid-core ../aid-core-current --aid-core-revision 23f58dc --qemu --uefi --live --specialized --modular --report build/verify-23f58dc.md
```

Для воспроизведения подставьте свой каталог с нужным локальным коммитом. Имя каталога и текущая ветвь не определяют выбор. Без явного ключа проверяется `029271e`. Программа проверяет наличие объекта до начала длинной серии, затем извлекает временный архив по [полному идентификатору](../verification/core_revisions.py). Получение объектов из сети отключено. При записи отчёта успешный выход должен сопровождаться одной записью о фактически извлечённой ревизии. Если запись потеряна, повторена или относится к другому снимку, отчёт помечается ошибкой. Сбой гостя сохраняет исходный статус, а данные `@poll` при наличии выводятся также в краткой сводке.

### Пересчёт двух снимков ядра

[Проверяющий журналов](../verification/guest_totals.py) работает без клона AID Core и без запуска QEMU. Укажите ожидаемую ревизию сами. По умолчанию выбрана `029271e`. Имя файла и его содержимое не могут переключить проверяющий на другое ядро.

```bash
python3 -B verification/guest_totals.py verification/logs/2027-01-01-b878f0d-full.md
python3 -B verification/guest_totals.py --revision 23f58dc verification/logs/2027-01-01-b878f0d-core-23f58dc.txt
```

Для каждого снимка закреплены полный идентификатор Git, контрольная сумма исходников ядра и шесть ожидаемых чисел проверок `init`. Сверяются все 54 строки очередей, порядок загрузок, завершение гостя и очистка ресурсов. В полном отчёте дополнительно проверяются обе сводные таблицы. Для сырого журнала сохраняйте код завершения процесса. В приложенном файле строка `UTC …, exit 0` добавлена после фактического успешного завершения команды.

Пересчёт обнаруживает пропущенные строки и внутренние противоречия протокола. Он не подтверждает происхождение произвольного файла. Для опубликованных материалов сначала сверьте контрольные суммы командой `sha256sum --quiet -c SHA256SUMS`.

### Переход курсоров через ноль

Для [опыта с переходом курсоров через ноль](rollover.md) запустите `python3 -B verification/rollover.py ../aid-core --smp 1 4 --uefi`. Сценарий отдельно меняет начальные значения в одноразовой сборке ядра. Это изменение исключено из `verify.py --live`. Журналы двух режимов ведутся раздельно. Флаги `--modular` и `--specialized` доступны также в `rollover.py`. Две намеренные ошибки адаптера, в метке CQ и локальной голове, проверяются [отдельными загрузками](live.md#отрицательные-проверки-адаптера).

## Как вести журнал

1. Для контрольного прогона запишите проверяемые исходники в Git. Отчёт снимает состояние дерева перед началом работы. Для локального запуска разрешены незакоммиченные правки.
2. Проверьте код выхода и список включённых этапов. Невыполненный этап не даёт результата. При ненулевом коде сохраните причину, исправление и результат повтора.
3. Для включения отчёта в историю сохраните его в `verification/logs/` и добавьте краткую запись со ссылкой в [TESTS.md](../TESTS.md). Вывод сокращает известные пути. Перед коммитом просмотрите диагностические сообщения, так как они могут содержать фрагменты локальных исходников.
4. Добавьте изменения в индекс. [Пересчитайте манифест](ci.md#контроль-состава) по подготовленным версиям файлов. Затем проверьте индекс из корня репозитория.

```bash
python3 -B tools/manifest.py --write
git add SHA256SUMS
python3 -B tools/manifest.py --staged
git diff --cached --check
```

Исторические значения в [спецификации 0.1](../AID-Language-0.1.md) и старые журналы относятся к своим версиям. Новые результаты записываются отдельными прогонами.

## Переносимость

На `94eb386` переносимый набор из 233 тестов пройден на [Linux AArch64 с Python 3.13.5](../verification/logs/2026-12-30-tested-linux.md) и [Android AArch64 с Python 3.14.10](../verification/logs/2026-12-30-tested-android.md). На этой ревизии испытания с Python 3.11 не повторялись.

С изменением лексера в `1d0e818` добавлены три переносимых теста. На той ревизии прошли по 223 теста на [Linux AArch64 с Python 3.11.17](../verification/logs/2026-12-30-lexer-portable-311.md) и на [Android AArch64 с Python 3.14.10](../verification/logs/2026-12-30-lexer-portable-314.md). Для чувствительных к координатам ошибок есть [отдельное сравнение потоков](testing.md#проверка-токенов-без-компиляции).

После разделения проверки заголовка и доказательства специализации один и тот же переносимый набор из 220 тестов пройден на [Linux с Python 3.11.17](../verification/logs/2026-12-29-advice-portable-311.md) и на [Android с Python 3.14.10](../verification/logs/2026-12-29-advice-portable-314.md). Профиль проверяет отказ в специализации контракта при отсутствии решателя. Доказательство всех пунктов исходной и специализированной процедуры входит в обычные тесты с Z3.

Для отдельной сверки минимальных версий подготовьте Linux AArch64 с зависимостями полного профиля. Оба исполняемых файла `python3` и `python3.11` должны указывать на выбранный интерпретатор. Команды предполагают уже установленную локальную цепочку Rust 1.88.0. Переменная `RUSTUP_TOOLCHAIN` действует только внутри блока.

```bash
(
    export RUSTUP_TOOLCHAIN=1.88.0
    python3 --version
    rustc --version
    cargo test --workspace --locked --offline --all-features
    cargo build --locked --offline --release --example check_corpus --example matrix-spec \
        --bin aidc-rs --features research-matrix
    python3.11 -B verification/system_contracts.py --rust
    python3.11 -B -m unittest verification.research.matrix.test_physical
    python3.11 -B -m verification.windows.guide
)
```

Проверка `--portable` выполнена на Linux AArch64 с Python 3.13 и на Android AArch64 с Python 3.14 в Termux. В обоих случаях работают проверки исходного пути и доступных ссылок на файл. В протестированной сборке Python для Android API создания жёстких ссылок отсутствует. На Linux тест создаёт жёсткую и символическую ссылки, на Android — символическую. Основной набор с машинным кодом проверялся в Linux. Профиль Android с нативным кодом не заявлен.

Отсутствие команды Git не мешает запуску. В таком окружении в отчёте остаётся отметка о неизвестной ревизии. Для контрольных прогонов используйте клон с доступной историей.

## Оптимизации и воспроизводимость

Для [побайтного сравнения двух снимков](../verification/vector/baseline.py) используйте две полные контрольные суммы коммитов из доверенной локальной истории AID. Оба компилятора запускаются из своих архивов. Корпус берётся из первого снимка. Изменение проверяемого примера или поставляемой вместе с ним зависимости останавливает опыт. Исключением служит отдельно зафиксированная миграция `retry`, для которой хранится исходный текст и дополнительно сравнивается результат новой записи.

```bash
python3 -B -m verification.vector.baseline --snapshots \
  39ad54ef21a655da4a216eaa3933501ff5b21ce8 \
  fe4a11e6ddc17d6e1a1443612d83bcea286dda8b
```

Сравниваются первоначальный IR, ABI, экспорты SMT-LIB, оптимизированный IR, ассемблер и объекты для целевых профилей и доступных вариантов SIMD при O0–O3. Атомарные примеры в Wasm32 получают `E07`. Инструмент использует один и тот же установленный LLVM в обоих запусках. Для проверки решений предыдущих системных наборов отдельно выполните `python3 -B -m verification.legacy_systems` после сборки `check_corpus` в debug и release.

В [контрольной серии](../verification/logs/2026-12-31-serpent-baseline.txt) участвовали 62 исходника из `39ad54e`. На трёх 64-битных целях приняты все 62. На Wasm32 приняты 39 и сохранены 23 отказа `E07`. Всего проверены 225 сочетаний исходника и цели. Отдельно проверяются два векторных профиля x86‑64. Число сравнений включает файлы с совпадающими байтами, собранные для разных режимов. Для примеров, которых не было в исходной ревизии, используйте собственные контрольные пары из соответствующих глав.

Для сравнения программ с включённым и выключенным объединением условий смотрите [проверки ёмкости](guards.md). Для работы с конкретной ёмкостью доступны [специализация](specialize.md) и [загрузка фиксированной версии для N = 8](live.md#специализация-на-n--8). Флаг `--specialized` в `verify.py` требует `--live`. Длительности компиляции и исполнения собирают [отдельные стенды](performance.md). В общий прогон входят проверки эквивалентности и контрольные ошибки. Скорость процессора не влияет на решение о корректности.

Для парной проверки изменений верификатора нужен локальный коммит `e739e8d`. Стенд [bench_verifier.py](../verification/bench_verifier.py) извлекает его и текущий `HEAD` из локальной истории языка. Источники программы и тестовые данные одинаковы для двух версий. Rust собирается с `--offline --locked --release`. Опция `--cpu` задаёт доступный процессор Linux, её можно опустить.

```bash
python3 -B verification/bench_verifier.py --rust --pairs 24 --cpu 7 --output /tmp/aid-verifier-pairs.json
```

Для [контрольного сравнения итогового компилятора](../verification/logs/2026-12-29-compiler-repeat.md) использованы CPU 6 и снимок `83dab7d`. В отдельной серии при каждом запуске проверяются две пары процессов Python. Каждая версия попадает на каждую из четырёх позиций одинаковое число раз.

Время `check` в Python измеряется в прогретом процессе, `cfg` охватывает только проверку готового графа. Для Rust замер включает запуск процесса и выдачу IR. Сравнивать следует две версии одного фронтенда в пределах одной строки. Каждый набор проходит две прогревочные пары. Порядок запуска версий чередуется, p95 берётся по ближайшему рангу. Учёт памяти в `tracemalloc` выполняется вне замеров времени. Файлы IR и запросы SMT каждого фронтенда сверяются между версиями.

Для воспроизведения смешанных компиляций выполните `python3 -B verification/target_order.py`. Строгий режим `--reviewed` описан в [руководстве по сборке](build.md#проверенный-набор-сборок).
