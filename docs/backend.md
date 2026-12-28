# Как проверить машинный код

Функция `aidllvm.emit(ir, target, kind="asm", opt=2)` принимает текст LLVM IR и возвращает байты. Для вызова нужны Python 3.11+ и динамическая библиотека LLVM 19.1 с выбранной архитектурой. Если загрузчик не находит её по имени, укажите полный путь в переменной `AID_LIBLLVM`. Из каталога проекта выполните

```bash
python3 -B -m unittest discover -s tests -p test_backend.py -v
python3 -B verification/wasm.py
```

Первая команда проверяет изолированные примеры LLVM IR. Для двух тестов нужны дополнительные инструменты. Проверка разделяемой библиотеки требует Linux x86-64 с `cc`, а исполнение WebAssembly требует Node.js. При их отсутствии соответствующий тест пропускается. Для второй команды Node.js обязателен.

Пример отдельного вызова для уже подготовленного IR

```python
from pathlib import Path
from aidllvm import emit

ir = Path("verification/ipc.ll").read_text(encoding="utf-8")
print(emit(ir, "aarch64", "asm", 2).decode())
```

## Выбор цели

| Имя | Triple | Параметры эксперимента |
|---|---|---|
| `aarch64` | `aarch64-unknown-none-elf` | generic, `-neon,-fp-armv8,+strict-align`, статические релокации |
| `riscv64` | `riscv64-unknown-elf` | generic-rv64, `+m,+a`, статические релокации |
| `x86_64` | `x86_64-unknown-linux-gnu` | generic, PIC для загрузки через `cc -shared` |
| `wasm32` | `wasm32-unknown-unknown` | generic, однопоточное подмножество, указатели 32 бита в линейной памяти |

Модуль задаёт triple и получает DataLayout у выбранного генератора. Затем проверяет IR. При `opt=0` оптимизирующие проходы среднего уровня пропущены. При `opt=1..3` выполняется `default<O1>`, `default<O2>` или `default<O3>` с повторной проверкой. Кодогенератор получает тот же численный уровень. Значение `kind="ir"` выдаёт текст после этих шагов, `"asm"` выдаёт ассемблер, `"obj"` выдаёт перемещаемый объект. Для ELF нужны дальнейшая компоновка и подходящая среда исполнения.

В профиле wasm32 модуль обходит инструкции до оптимизации. Он отклоняет атомарные load/store, atomicrmw, cmpxchg и fence. Это ограничение конкретного эксперимента. Оно не анализирует транзитивные вызовы, встроенный ассемблер или произвольные сторонние интринсики. На вход следует подавать IR, созданный компилятором проекта. Фатальные ошибки в нативном LLVM могут завершить процесс Python.

## Фактический результат

На Linux x86-64 с LLVM 19.1.7 и Node.js 24.24.0 прошли восемь тестов `test_backend.py`. Проверены заголовки объектов для четырёх целей при O0–O3, распознавание некорректного IR и параметров, свёртка констант, исполнение отдельных функций на x86-64 и в Wasm. Для пары выровненных 32-битных операций acquire/load и release/store в `RELAY` получены `ldar` и `stlr` на AArch64, а также `fence r, rw` и `fence rw, w` на RV64. Тест сравнивает мнемоники в выводе LLVM. Он не проверяет взаимное поведение процессоров, DMA или MMIO.

Вторая команда читает сохранённый `verification/ipc.ll`, присваивает функции атрибут экспорта, генерирует объект при O2 и вызывает `ipc_extra` в движке WebAssembly. Проверяется конкретная функция без вызовов снаружи и без релокаций кода или данных. При наличии секций `reloc.CODE` или `reloc.DATA` сценарий останавливается. В общем случае для WebAssembly нужен компоновщик. После изменения исходника AID нужно заново получить IR для теста.

Эталон строит таблицу разрешённых кодировок. Числу передаваемых capabilities от 0 до 4 соответствует 8, 7, 6, 5 и 4 варианта числа слов. Для каждого из 30 сочетаний допустимы одна короткая форма и 256 расширенных. Все прочие кодировки считаются ошибкой. При пересечении границы Wasm и JavaScript все единицы i64 представлены как `-1n`.

| Проверка `ipc_extra` при фиксированных нулях вне битов 16–31 | Количество |
|---|---:|
| Короткая форма | 30 |
| Расширенная форма | 7 680 |
| Неверная кодировка | 57 826 |
| Расхождения с таблицей на 65 536 входах | 0 |

Этот запуск охватывает все комбинации выбранных 16 бит для зафиксированного IR. Остаются отдельные вопросы о преобразовании исходника в IR, влиянии остальных битов, соглашениях вызова и корректности самого формата IPC. В тесте нет загрузки ОС на ARM или RISC-V.

## Где сверить детали

- [LLVM 19.1 Language Reference](https://releases.llvm.org/19.1.0/docs/LangRef.html) — Well-Formedness, Data Layout, Target Triple, Atomic Memory Ordering Constraints.
- [LLVM 19.1.7, TargetMachine.h](https://github.com/llvm/llvm-project/blob/llvmorg-19.1.7/llvm/include/llvm-c/TargetMachine.h) и [PassBuilder.h](https://github.com/llvm/llvm-project/blob/llvmorg-19.1.7/llvm/include/llvm-c/Transforms/PassBuilder.h) — параметры машины, форматы и запуск проходов.
- [LLVM 19.1.7, IRReader.cpp](https://github.com/llvm/llvm-project/blob/llvmorg-19.1.7/llvm/lib/IRReader/IRReader.cpp) — передача владения входным буфером в `LLVMParseIRInContext`.
- [WebAssembly Object File Linking](https://github.com/WebAssembly/tool-conventions/blob/main/Linking.md) — отличие объектного файла от модуля после компоновки.
- [WebAssembly JavaScript Interface](https://webassembly.github.io/spec/js-api/) — преобразование `ToJSValue` для `i64`.
