# Повторение сравнения полос Vesper

Выполняйте из корня AID с локальной историей обеих ревизий, внешним каталогом `../Vesper` и локальными Cargo и Z3. Пример проверяет восемь пар SHA-256 по [исходному отчёту](2026-12-29-vesper-word-cost.json). Входы создаются в памяти, снимки компилятора извлекаются в новый временный каталог. Печатаются ширина, число запросов, длины SMT-LIB, медианы и p95 в наносекундах. Сопоставляются суммы и ответы. Время меняется вместе с нагрузкой и частотой процессора.

```bash
python3 -B - ../Vesper <<'PY'
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter_ns
import json
import os
import subprocess
import sys
from verification.bench_cli import extract
from verification.bench_verifier import paired

root = Path(sys.argv[1])
data = json.loads(Path('verification/logs/2026-12-29-vesper-word-cost.json').read_text())
text = '\n'.join((root / 'aid' / f'{name}.aid').read_text(encoding='utf-8')
                 for name in ('pigment', 'terrain'))
start = text.index('proc convert16')
end = text.index('// Coordinates', start)

def variant(n, full):
    body = text[start:end]
    for key in ('convert16', ',16>', '== 16', '0..16', 'return 16', '[15]'):
        assert key in body
        body = body.replace(key, key.replace('16', str(n)).replace('[15]', f'[{n-1}]'))
    if full:
        clauses = []
        for i in range(n):
            terms = [f'bits(dst[{i}],24,8) == 255']
            for a, b in ((0,16), (8,8), (16,0)):
                terms.append(f'bits(dst[{i}],{a},8) == bits(src[{i}],{b},8)')
            clauses.append(' && '.join(terms))
        at = body.index('] {')
        body = body[:at] + ',\n' + ',\n'.join(clauses) + body[at:]
    return (text[:start] + body + text[end:]).encode()

def compare(row, tools):
    n = row['n']
    src = variant(n, row['full_channels'])
    args = ['prove', '-', '--proc', f'convert{n}', '--format', 'smt2', '--target', 'wasm32']
    terms = [subprocess.check_output([tool, *args], input=src, timeout=60) for tool in tools]
    assert [sha256(term).hexdigest() for term in terms] == row['rust_sha256']
    def measure(index):
        t = perf_counter_ns()
        solver = subprocess.run(['z3', '-in', '-smt2'], input=terms[index],
                                capture_output=True, check=True, timeout=60)
        elapsed = perf_counter_ns() - t
        assert not solver.stderr and solver.stdout.split() == [b'unsat'] * row['questions']
        return elapsed
    result = paired(data['pairs'], measure)
    print(n, row['questions'], [len(q) for q in terms], result['median_ns'], result['p95_ns'])

with TemporaryDirectory() as work:
    tools = []
    for rev in data['rust_revisions']:
        tree = extract(Path(work), rev)
        subprocess.run(['cargo', 'build', '--locked', '--offline', '--release', '--bin', 'aidc-rs'],
                       cwd=tree, check=True, timeout=300)
        tools.append(tree / 'target/release/aidc-rs')
    if set(data['cpu']) <= os.sched_getaffinity(0):
        os.sched_setaffinity(0, data['cpu'])
    for row in data['rows']:
        compare(row, tools)
PY
```

[Методика и ограничения](../../docs/vesper.md#цена-поэлементной-проверки)
