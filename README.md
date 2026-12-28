# AID Language · Core 0.1

Экспериментальный низкоуровневый язык для разработки системных протоколов AID. Основной документ — [спецификация и проект](AID-Language-0.1.md). Интерактивная версия — [книга с декодером IPC](AID-Language-0.1.html). Её можно открыть локально в браузере с JavaScript, WebAssembly и BigInt.

Работа с [AID Core](https://github.com/RolleXXX404/aid-core) ведётся по [плану из главы 15](AID-Language-0.1.md#15-план-допуска-к-aid-core). Для проверки ABI используется ревизия `029271e`. [Состояние этапов](ROADMAP.md) показывает, что проверено на хосте и в QEMU и что требует платы. [Результаты испытаний](TESTS.md) ведутся отдельно от спецификации 0.1.

| Задача | С чего начать |
|---|---|
| Написать первую процедуру | [Типы, выражения и грамматика](AID-Language-0.1.md#05-исполнимое-ядро-языка), [примеры](examples/) |
| Разобрать заголовок IPC или подготовить заявку | [Битовые поля wire](docs/wire.md), [очередь SQ/CQ](docs/queue.md) |
| Проверить компилятор | [Граф и диагностика](docs/compiler.md), [реализация на Rust](docs/rust.md) |
| Вызвать функцию из другой программы | [ABI C11 и Rust](docs/abi.md), [отчёт сборки](docs/build.md) |
| Подать заявку и подтвердить ответ в EL0 | [Живые SQ/CQ](docs/live.md), [линейное подтверждение receipt](docs/receipts.md) |
| Повторить испытания | [Режимы и зависимости](docs/testing.md), [загрузка AID Core](docs/aid-core.md), [журнал](TESTS.md) |

[Контрольный прогон из чистого клона](verification/logs/2026-12-28-full.md) прошёл 161 тест Python, 12 тестов Cargo и 6 загрузок AID Core в QEMU. Проверка на физической плате остаётся открытой.

## Быстрый старт

Из этого каталога с Python 3.11+ без пакетов pip

```bash
python3 -B aidc.py check examples/ipc.aid
python3 -B aidc.py run examples/ipc.aid --proc ipc_extra --args '[4290772992]'
python3 -B aidc.py run examples/ring.aid --proc ring_bytes --args '[256]'
python3 -B verify.py --portable
```

Ответы двух примеров — 256 и 32832. Одна процедура ниже специально ошибочна. Код E32 показывает, что вторая ячейка не заполнена.

```bash
python3 -B aidc.py check verification/broken.aid
```

При ошибке компилятор показывает фрагмент кода и причину отказа. Для интеграции с редактором доступна [диагностика в JSON](docs/compiler.md#диагностика) через `--diagnostic-format json`.

## Именованные поля IPC

Расширение [`wire`](docs/wire.md) из раздела 08 позволяет один раз задать биты каждого поля. Компилятор проверяет, что поля покрывают слово без пересечений, и отклоняет упаковку значений, которые могут не поместиться. В [примере MsgInfo](examples/wire/msg_info.aid) добавлено обратное кодирование заголовка.

```bash
python3 -B aidc.py run examples/wire/msg_info.aid --proc ipc_encode --args '[0,0,0,4,256]'
```

Результат — 4290772992, тот же заголовок, который используется в первом примере.

## Очередь заявок и завершений

[Пример SQ/CQ](examples/queue.aid) вычисляет свободное место и смещения строк, читает флаг пробуждения и публикует завершение. [Стенд очереди](docs/queue.md) проверяет отмену, заполненную очередь и перенос счётчиков.

```bash
python3 -B aidc.py run examples/queue.aid --proc sq_space --args '[4294967294,1,8]'
```

При переходе хвоста через ноль сохраняются пять свободных мест.

## Слияние ветвей CFG

[Общее продолжение после if](docs/joins.md) позволяет подготовить разные значения полей в двух ветвях и опубликовать строку один раз. Несогласованное состояние слота отклоняется с кодом E37. [Пример post_notify](examples/notify.aid) выбирает между `NOTIFY_SIGNAL` и `NOTIFY_WAIT`.

```bash
python3 -B aidc.py flow examples/notify.aid
```

## Живые SQ/CQ в локальном AID Core

Клиент в EL0 использует `post_notify` для записи в SQ и [accept_cqe](examples/completion.aid) для проверки и подтверждения настоящего ответа ядра. [Линейный ресурс receipt](docs/receipts.md) не позволяет подтвердить частично прочитанную строку. `retain` сохраняет её для повторной проверки.

Одну загрузку можно выполнить при наличии [локальной копии и зависимостей](docs/live.md#быстрый-запуск).

```bash
python3 -B verification/aid_core.py ../aid-core --live --smp 1
```

Временный экземпляр `init` работает с тремя кольцами. Сценарий проверяет поведение заполненных очередей, отложенные ответы, обратный порядок двух завершений, отмену и 4 096 подач в режиме опроса. [Подробности эксперимента](docs/live.md).

## Проверка путей

```bash
python3 -B aidc.py flow examples/ring.aid --proc post_signal
```

Команда выводит [типизированный граф](docs/compiler.md) с привязкой к исходнику. В ветви отмены остаются только подготовленные значения. Ветвь публикации требует инициализации всей строки. Второй проход заново проверяет граф перед генерацией LLVM.

## Интерфейс для C и Rust

```bash
python3 -B aidc.py abi examples/ring.aid
python3 -B aidc.py abi examples/ring.aid --format c
python3 -B aidc.py abi examples/ring.aid --format rust
```

[Описание ABI](docs/abi.md) содержит развёртку `slot`, формат JSON и пример вызова из Rust. Для этих команд достаточно Python.

## Машинный код

Нужна библиотека LLVM 19.1 с выбранными целями. При необходимости укажите полный путь в переменной окружения `AID_LIBLLVM`. Для проверки внешних символов ELF требуется GNU nm.

```bash
python3 -B aidc.py asm examples/ring.aid --target aarch64 -O2
python3 -B aidc.py obj examples/ring.aid --target aarch64 -O2 --closed -o ring.o
```

Для [сборки с отчётом](docs/build.md) укажите новый каталог. Там будут исходник, ABI, граф, LLVM IR, объект, листинг, дизассемблированные функции ELF и контрольные суммы.

```bash
python3 -B aidc.py build examples/ring.aid --target aarch64 -O2 --closed -o build/ring-arm
(cd build/ring-arm && sha256sum -c SHA256SUMS)
```

## Проверка прототипа

Для отчёта добавьте `--report build/tests.md`. Команда записывает отдельный Markdown-файл и сохраняет код завершения. Укажите новое имя для каждого запуска. [Руководство по испытаниям](docs/testing.md) описывает все режимы.

Запускайте на Linux x86‑64 или AArch64. Помимо Python и LLVM понадобятся CC под именем `cc`, заголовки libc и pthread, GNU nm, `libz3.so.4`, Node.js с WebAssembly и BigInt. Версии и результаты новых прогонов записаны в [журнале испытаний](TESTS.md). Сценарий ничего не скачивает, не устанавливает и не требует доступа к плате.

```bash
python3 -B verify.py
```

Каждый прогон компилирует текущее содержимое `examples` и вызывает полученный машинный код в тестовом процессе. Запускайте только доверенные исходники. Проверка не является песочницей. Данный комплект не предназначен для установки в рабочее ядро. Стенд выбирает архитектуру хоста. Пропущенный модульный тест прерывает полную проверку. Чтобы дополнительно запустить однопоточный корпус на AArch64, RV64 и x86‑64 в QEMU user-mode, выполните `python3 -B verify.py --cross`. [Зависимости и границы проверки](verification/native.md#сравнение-трёх-abi-через-qemu-user-mode).

- [Исходный контрольный прогон 0.1 на x86‑64](verification/run.txt)
- [Проверки Z3 для IPC, wire, индексов, публикации SQ и подтверждения CQ](verification/proof.md)
- [Методика C11 и двухпоточный стенд](verification/native.md)
- [Профили LLVM и исполнение Wasm](docs/backend.md)
- [Исходники на AID](examples/)
- [Аудит таблицы символов](verification/objects.py)
- [Листинги O2](verification/asm/)
- [Сверка исполнимых примеров в книге и запуск встроенного Wasm](verification/doccheck.py)

Для пересборки HTML выполните `python3 -B docs/build_reader.py`. Эта команда требует Pandoc, Python и LLVM. Она обновляет HTML рядом со спецификацией. Для проверки файлов текущей версии используйте `sha256sum -c SHA256SUMS`. Исходная поставка сохранена в коммите `df251a1`.

Разделы 05–07 исходной спецификации описывают Core 0.1. Дополнения к исходной редакции описаны отдельно в разделах про `wire`, слияние ветвей и `receipt`. Остальные эскизы полного языка пока не являются исполнимыми примерами.

## Экспериментальный фронтенд на Rust

```bash
cargo build --offline --locked --release --bin aidc-rs
target/release/aidc-rs check examples/ring.aid
target/release/aidc-rs raw examples/ipc.aid | cmp - verification/ipc.ll
```

Для отдельного `aidc-rs` достаточно Rust и Cargo 1.88+. [Реализованные проверки и ограничения](docs/rust.md) описаны отдельно. Чтобы включить сравнение обеих реализаций и испытание IR из Rust, добавьте `--rust` к `verify.py`.

## Сверка с AID Core

Существующий Git-клон ядра можно передать явно. Понадобятся Git, tar, Cargo и Rust. Сценарий собирает закреплённый снимок во временном каталоге, сверяет IPC и очередь с оригинальным `aid-abi` и проверяет, что намеренная ошибка обнаруживается.

```bash
python3 -B verify.py --aid-core ../aid-core
```

См. [подготовку окружения и границы сверки](docs/aid-core.md).

Для запуска декодера из пользовательского режима EL0 в QEMU добавьте `--qemu`. После нативных тестов команда загрузит тестовый образ AID Core с 1, 2, 4, 8 и 12 виртуальными ядрами.

```bash
python3 -B verify.py --aid-core ../aid-core --qemu
```

Флаг `--uefi` включает [дополнительную загрузку через EDK2 и ACPI](docs/aid-core.md#дополнительный-профиль-uefi-и-acpi) с 12 vCPU и страницами 16 КиБ. Для полной локальной проверки с живыми кольцами добавьте `--live`

```bash
python3 -B verify.py --rust --cross --aid-core ../aid-core --qemu --uefi --live --report build/live.md
```
