# AID Language · Core 0.1

Экспериментальный низкоуровневый язык для разработки системных протоколов AID. Основной документ — [спецификация и проект](AID-Language-0.1.md). Интерактивная версия — [книга с декодером IPC](AID-Language-0.1.html). Её можно открыть локально в браузере с JavaScript, WebAssembly и BigInt.

## Быстрый старт

Из этого каталога с Python 3.11+ без пакетов pip

```bash
python3 -B aidc.py check examples/ipc.aid
python3 -B aidc.py run examples/ipc.aid --proc ipc_extra --args '[4290772992]'
python3 -B aidc.py run examples/ring.aid --proc ring_bytes --args '[256]'
python3 -B -m unittest discover -s tests -p test_core.py
python3 -B verification/protocol.py
```

Ответы двух примеров — 256 и 32832. Одна процедура ниже специально ошибочна. Код E32 показывает, что вторая ячейка не заполнена.

```bash
python3 -B aidc.py check verification/broken.aid
```

## Машинный код

Нужна библиотека LLVM 19.1 с выбранными целями. При необходимости укажите полный путь в переменной окружения `AID_LIBLLVM`. Для проверки внешних символов ELF требуется GNU nm.

```bash
python3 -B aidc.py asm examples/ring.aid --target aarch64 -O2
python3 -B aidc.py obj examples/ring.aid --target aarch64 -O2 --closed -o ring.o
```

## Полная проверка

Запускайте на Linux x86‑64. Помимо Python и LLVM понадобятся CC под именем `cc`, заголовки libc и pthread, GNU nm, `libz3.so.4`, Node.js с WebAssembly и BigInt. Контрольные версии указаны в главе 13. Сценарий ничего не скачивает, не устанавливает и не требует доступа к плате.

```bash
python3 -B verify.py
```

Каждый прогон компилирует текущее содержимое `examples` и вызывает полученный машинный код в тестовом процессе. Запускайте только доверенные исходники. Проверка не является песочницей. Данный комплект не предназначен для установки в рабочее ядро. Кодогенерация AArch64 и RV64 проверялась без исполнения на этих архитектурах.

- [Журнал контрольного прогона](verification/run.txt)
- [Формула для декодера и границы результата](verification/proof.md)
- [Методика C11 и двухпоточный стенд](verification/native.md)
- [Профили LLVM и исполнение Wasm](docs/backend.md)
- [Исходники на AID](examples/)
- [Аудит таблицы символов](verification/objects.py)
- [Листинги O2](verification/asm/)
- [Сверка исполнимых примеров в книге и запуск встроенного Wasm](verification/doccheck.py)

Для пересборки HTML выполните `python3 -B docs/build_reader.py`. Эта команда требует Pandoc, Python и LLVM. Она обновляет HTML рядом со спецификацией. Файл контрольных сумм в архиве относится к исходному комплекту поставки.

Язык имеет собственный синтаксис и семантику. Разделы 08–11 содержат проект расширений и сопоставление с аппаратными технологиями. Реализованные конструкции перечислены в разделах 05–07. Проверяющий код не поддерживает произвольное выполнение примеров из проектных разделов.
