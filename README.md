<p align="center">
  <img src="docs/brand/header.svg" width="100%" alt="AID Language">
</p>

<p align="center">
  <a href="docs/start.md"><strong>Начать</strong></a> ·
  <a href="docs/protocol.md">Протоколы</a> ·
  <a href="AID-Language-0.1.md">Ядро 0.1</a> ·
  <a href="examples/">Примеры</a> ·
  <a href="TESTS.md">Испытания</a> ·
  <a href="ROADMAP.md">План развития</a>
</p>

**AID Language** — экспериментальный системный язык для IPC и очередей [AID Core](https://github.com/RolleXXX404/aid-core). Компилятор проверяет, что на каждом пути процедура завершила работу с ресурсом и вернула согласованный с этим действием код.

## Один ответ, два исхода

У клиента есть право принять ровно одну запись из очереди завершений. Если хотя бы одно слово отличается от ожидаемого, запись остаётся на месте.

```aid
proc accept_cqe(c: receipt<u64, 4>,
                tag: u64, status_flags: u64,
                v0: u64, v1: u64)
    -> u32 uses [read(c), consume(c) on 0] {
    guard c[0] == tag else { retain c -> 1; }
    guard c[1] == status_flags else { retain c -> 2; }
    guard c[2] == v0 else { retain c -> 3; }
    guard c[3] == v1 else { retain c -> 4; }
    consume c -> 0;
}
```

Удалите чтение любого слова из [примера](examples/completion.aid), и компилятор отклонит подтверждение с ошибкой **E38**. При слиянии ветвей учитываются только чтения, выполненные на каждом продолжающемся пути.

## Быстрый старт

Для этого примера достаточно Python 3.11+. Запустите из корня репозитория.

```bash
python3 -B aidc.py check examples/completion.aid
python3 -B aidc.py run examples/completion.aid --proc accept_cqe \
  --args '[{"row":[3,0,42,0],"head":7,"next":8},3,0,42,0]'
```

Ожидаемый результат — код `0` и голова очереди `8`. Замените последние четыре аргумента на `3,0,43,0`, чтобы получить код `3` и прежнюю голову `7`.

[Практикум](docs/start.md) · [Интерактивная книга для локального запуска](AID-Language-0.1.html) · [Команды сборки](docs/build.md)

## Протокол с проверяемым результатом

В [relay](examples/contracts/relay.aid) клиент принимает запись с меткой и счётчиком. Он проверяет метку, увеличивает счётчик и публикует новую запись до подтверждения входа. При ошибке метки или переполнении сохраняются обе строки и оба курсора.

```bash
python3 -B aidc.py prove examples/contracts/relay.aid
python3 -B aidc.py explain E72
```

Для `ensures` нужна локальная `libz3.so.4`. Компилятор проверяет пять условий на трёх выходах и показывает контрпример при нарушении. В [руководстве](docs/postconditions.md) описаны точные предпосылки, включая раздельную память и независимую видимость двух release-записей. [Пример fanout](docs/protocol.md) показывает проверку трёх ресурсов и двух ветвей с общим продолжением.

## Как устроен язык

| Область | Что изучить |
| --- | --- |
| Данные | [Поля структур, const, enum и error](docs/records.md) · [Пример dispatch](examples/protocol/dispatch.aid) |
| Обязательства | [Несколько ресурсов](docs/multiple.md) · [Постусловия](docs/postconditions.md) · [Диагностика](docs/compiler.md#диагностика) |
| Протоколы | [Поля wire](docs/wire.md) · [Слоты и публикация](docs/queue.md) · [Подтверждение receipt](docs/receipts.md) |
| Компилятор | [Граф и диагностика](docs/compiler.md) · [Слияние ветвей](docs/joins.md) · [Фронтенд Rust](docs/rust.md) · [Измерения](verification/performance.md) |
| Оптимизация | [Проверки ёмкости](docs/guards.md) · [Специализация](docs/specialize.md) · [Проверенные сборки](docs/build.md#проверенный-набор-сборок) |
| Машинный код | [LLVM и целевые архитектуры](docs/backend.md) · [ABI C11 и Rust](docs/abi.md) · [Листинги](verification/asm/) |
| Проверки | [Контракты Z3](verification/proof.md) · [Нативное исполнение](verification/native.md) · [Сравнение с Rust](verification/size.md) |

## Измерения на AArch64

В двух примерах время полной сборки с запуском Python снизилось на **13–15%**. В прогретой сессии после правки одного из семи модулей повторный выпуск объектов ускорился в **3,46 раза**. При N = 8 совмещение вызовов и специализация ускорили выбор двух доступных строк в **1,65–1,85 раза** относительно раздельных вызовов AID. На более длинном пути с подтверждением выигрыш зависел от CPU.

Для [пяти модулей с постусловиями](docs/performance.md#стоимость-проверки-постусловий) удаление повторного запроса к Z3 ускорило подготовку IR и отчёта в **1,47–1,48 раза**. Сами доказательства увеличили время проверки исходника. В двух процедурах SQ/CQ получился побайтно тот же машинный код, что и у исходных реализаций на массивах.

[График и условия сравнения с Rust](verification/performance.md) · [Что взяли из Rattle](docs/performance.md) · [Границы проверки](verification/proof.md)

## На AID Core

Клиент EL0 записывает [именованную строку SQ](examples/contracts/sq.aid) и подтверждает [ответ CQ](examples/contracts/cq.aid). Для этих двух процедур доказаны 14 постусловий. В [обычном режиме](verification/logs/2026-12-28-protocol-dynamic.txt) и [со специализацией](verification/logs/2026-12-28-protocol.md) все **31 074 заявки в каждом прогоне** получили ожидаемые ответы. Проверены девять ёмкостей кольца в шести локальных загрузках QEMU на AArch64. [Переход курсоров через ноль](docs/rollover.md) проверяется отдельно в одноразовой сборке.

```bash
python3 -B verify.py --portable
python3 -B verification/aid_core.py ../aid-core --live --smp 1
```

Для второй команды нужны [локальная копия AID Core и инструменты](docs/aid-core.md#подготовка). Проект находится на стадии прототипа. Испытания на физической плате и DMA остаются открытыми.

[Последний полный отчёт](verification/logs/2026-12-28-protocol.md) · [Методика SQ/CQ](docs/live.md) · [Все режимы проверки](docs/testing.md) · [Журнал результатов](TESTS.md) · [Знак проекта](docs/brand/)
