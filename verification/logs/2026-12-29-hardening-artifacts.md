# Сверка артефактов после усиления компилятора

Хост Linux AArch64, Python 3.13.5, LLVM 19.1.7. Сравнены версии `e739e8d` и `83dab7d`. Промежуточные проверки `cfa5877`, `2e9a305`, `71b57f4` и `6d6af05` против той же базы дали ту же сумму списка файлов. Для 30 примеров проверены три нативные цели. У Wasm32 принято 9 примеров, ещё 21 получил ожидаемый `E07`. Два файла из `examples/modules` для точки входа `main` объединены в порядке `math`, `main`. Библиотека `math` также проверена отдельно.

В каждой принятой конфигурации сравнивались исходный LLVM IR, описание интерфейса и запросы SMT-LIB Python. Для O0–O3 дополнительно сверены целевой IR, ассемблер и объектный файл. Сравнение каталогов не обнаружило различий. Сумма списка файлов приведена для контроля при повторном прогоне. На `6d6af05` и `83dab7d` дополнительно сопоставлены обе реализации фронтенда для 120 входов. В debug и release совпали 99 IR и 21 отказ `E07` с координатами. Отдельные [формулы Rust для постоянных индексов](../../docs/rust.md#постоянные-индексы-в-формулах) изменились и в этот список файлов не входят. В отчёте сборки хеши исходников самого компилятора меняются. Тест не сравнивает эти метаданные. В `83dab7d` сведения об импортах Wasm добавлены в `report.json`. Отдельно проверены формулы [длинных историй](../../docs/scope.md#стоимость-выбора-по-постоянному-индексу) и [цепочек умножений](../../docs/ark.md#длинные-цепочки-арифметики) на внешних примерах, которые в данный корпус из 30 программ не входят.

```text
aarch64 {'sources': 30, 'ir': 120, 'asm': 120, 'obj': 120, 'proofs': 37}
riscv64 {'sources': 30, 'ir': 120, 'asm': 120, 'obj': 120, 'proofs': 37}
x86_64 {'sources': 30, 'ir': 120, 'asm': 120, 'obj': 120, 'proofs': 37}
wasm32 {'E07': 21, 'sources': 9, 'proofs': 18, 'ir': 36, 'asm': 36, 'obj': 36}
full byte comparison passed 1515 {'.ll': 99, '.json': 99, '.ir': 396, '.asm': 396, '.obj': 396, '.smt2': 129}
manifest digest bfdf25984a7ba1601f74ddcbd0cd2e60457f12fb2bd03a87bdc774ac3e23044d
object bytes 301658
```

Команды запускаются из репозитория языка с обеими ревизиями в локальной истории. Переменная `work` указывает на новый временный каталог, в котором остаются результаты. Прошивка, ядро AID Core и QEMU для сравнения файлов не требуются.

```bash
set -eo pipefail
export GIT_ALLOW_PROTOCOL=file GIT_NO_LAZY_FETCH=1
work=$(mktemp -d)
cat > "$work/artifacts.py" <<'PY'
from collections import Counter
import sys
from pathlib import Path
from check import compile_with_proofs
from abi import interface
from aidllvm import emit_bundle
from syntax import AidError

folder = Path(sys.argv[1])
for target in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
    counts = Counter()
    for path in sorted(Path('examples').rglob('*.aid')):
        text = path.read_text(encoding='utf-8')
        if path.as_posix() == 'examples/modules/main.aid':
            text = path.with_name('math.aid').read_text(encoding='utf-8') + '\n' + text
        try:
            module, proofs = compile_with_proofs(text, target)
        except AidError as ex:
            if target != 'wasm32' or ex.code != 'E07':
                raise
            counts['E07'] += 1
            continue
        out = folder / target / path
        out.mkdir(parents=True)
        counts['sources'] += 1
        ir = module.ir
        (out / 'raw.ll').write_bytes(ir.encode())
        (out / 'abi.json').write_bytes(interface(module).encode())
        for proof in proofs:
            (out / f'{proof.procedure}.smt2').write_bytes(proof.query.encode())
            counts['proofs'] += 1
        for opt in range(4):
            for kind, blob in emit_bundle(ir, target, opt).items():
                (out / f'O{opt}.{kind}').write_bytes(blob)
                counts[kind] += 1
    print(target,dict(counts),flush=True)
PY
for side in before after; do
    if [ "$side" = before ]; then
        revision=e739e8db4c6c1b3dd412eb88c4b7a0d0fd92c43f
    else
        revision=83dab7d88fec2348ce2db9cfdc3296d2a7792cb5
    fi
    mkdir "$work/source.$side"
    git --no-replace-objects archive "$revision" | tar -xf - -C "$work/source.$side"
    (cd "$work/source.$side" && PYTHONPATH=. python3 -B "$work/artifacts.py" "$work/art.$side")
done
diff -qr "$work/art.before" "$work/art.after"
python3 -B - "$work/art.after" <<'PY'
from pathlib import Path
from collections import Counter
import sys
from hashlib import sha256
root=Path(sys.argv[1])
files=[p for p in root.rglob('*') if p.is_file()]
rows=['%s  %s\n'%(sha256(p.read_bytes()).hexdigest(),p.relative_to(root)) for p in sorted(files)]
print('full byte comparison passed',len(files),dict(Counter(p.suffix for p in files)))
print('manifest digest',sha256(''.join(rows).encode()).hexdigest())
print('object bytes',sum(p.stat().st_size for p in files if p.suffix=='.obj'))
PY
```
