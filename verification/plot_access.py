#!/usr/bin/env python3
"""Render the published access measurements as a deterministic, standalone SVG."""
from __future__ import annotations

import argparse
from html import escape
import json
from pathlib import Path
from statistics import median

from bench_report import check, require

HERE = Path(__file__).resolve().parent
LOGS = HERE / 'logs'
OUTPUT = LOGS / '2026-12-28-access.svg'
WIDTH, HEIGHT = 1040, 488
MINT, BLUE = '#59e3c0', '#86beff'
INK, DIM, RULE = '#edf5f4', '#acc2ca', '#2b414c'
FIELDS = [('ready', 'Строки доступны'), ('edges', 'Граничные случаи'), ('client_8', 'Цикл клиента')]


def measure(cpu):
    path = LOGS / f'2026-12-28-access-{cpu}.json'
    check(path)
    data = json.loads(path.read_text(encoding='utf-8'))
    require(data['affinity'] == [cpu] and data['blocks'] == 36 and data['iterations'] == 524288,
            'unexpected profile')
    a = data['order'].index('split')
    b = data['order'].index('fixed')
    result = {}
    for test, _ in FIELDS:
        result[test] = []
        for layout in ('forward', 'reverse'):
            rows = data[layout]['measurements'][test]['blocks_ns']
            result[test].append(median(row[a]/row[b] for row in rows))
    return result


def plot():
    series = {2: measure(2), 6: measure(6)}
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{WIDTH}" height="{HEIGHT}" '
        f'viewBox="0 0 {WIDTH} {HEIGHT}" role="img" aria-labelledby="name description">',
        '<title id="name">Выбор строк SQ и CQ при N = 8</title>',
        '<desc id="description">Медианы парных отношений времени раздельных вызовов '
        'к совмещённому пути с фиксированным N для двух компоновок на двух ядрах.</desc>',
        '<rect width="1040" height="488" rx="22" fill="#0b1620"/>',
        '<g font-family="Liberation Sans,Arial,sans-serif">',
    ]

    def pos(r):
        require(0.8 <= r <= 2.4, 'outside plot range')
        return 355 + 300 * (r - 1)

    def label(x, y, text, size=17, color=INK, bold=False, anchor='start'):
        weight = 700 if bold else 400
        parts.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" '
                     f'font-weight="{weight}" fill="{color}">{escape(text)}</text>')

    def line(x, y, x2, y2, color=RULE, width=1):
        parts.append(f'<path d="M{x:g} {y:g}L{x2:g} {y2:g}" stroke="{color}" stroke-width="{width}"/>')

    def dot(x, y, color, filled):
        parts.append(f'<circle cx="{x:.2f}" cy="{y}" r="5.6" stroke="{color}" '
                     f'stroke-width="2" fill="{color if filled else "#0b1620"}"/>')

    label(35, 44, 'Выбор строк SQ и CQ', 28, bold=True)
    label(35, 76, 'Раздельные вызовы / специализированная пара при N = 8', 18, DIM)
    label(1003, 43, 'AID   /   AArch64   ·   O2', 17, MINT, True, 'end')
    label(1003, 76, '36 блоков на вариант', 17, DIM, False, 'end')
    line(35, 100, 1005, 100)
    for x, name in [(35, 'Сценарий'), (222, 'Ядро')]:
        label(x, 132, name, 16, DIM, True)
    for y in [233, 327, 421]:
        line(35, y, 1005, y)
    for tick in (1, 1.4, 1.8, 2.2):
        x = pos(tick)
        label(x, 132, f'{tick:.1f}×'.replace('.', ','), 16, DIM, tick == 1, 'middle')
        line(x, 145, x, 409, '#68848e' if tick == 1 else RULE)
    for x, name in [(873, 'Прямая'), (970, 'Обратная')]:
        label(x, 132, name, 16, DIM, True, 'middle')
    for i, (test, title) in enumerate(FIELDS):
        center = 186 + 94*i
        label(35, center+6, title, 18, bold=True)
        for cpu, y, color in [(2, center-17, MINT), (6, center+17, BLUE)]:
            fwd, rev = series[cpu][test]
            label(222, y+6, f'CPU {cpu}', 16, color, True)
            left, right = pos(fwd), pos(rev)
            line(pos(1), y, min(left, right), y, '#3f5860', 2)
            line(left, y-3, right, y+3, color, 3)
            dot(left, y-3, color, True)
            dot(right, y+3, color, False)
            for x, ratio in [(873, fwd), (970, rev)]:
                label(x, y+6, f'{ratio:.3f}×'.replace('.', ','), 17, color, True, 'middle')
    dot(42, 454, INK, True)
    label(57, 460, 'Прямая', 16, DIM)
    dot(158, 454, INK, False)
    label(173, 460, 'Обратная компоновка', 16, DIM)
    label(1004, 460, 'Выше 1× — быстрее. Ниже 1× — медленнее.', 17, DIM, False, 'end')
    parts.extend(['</g>', '</svg>'])
    return '\n'.join(parts) + '\n'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    if parser.parse_args().check:
        require(OUTPUT.read_text(encoding='utf-8') == plot(), 'access figure differs from the samples')
        print('PASS access plot matches both sample files')
    else:
        OUTPUT.write_text(plot(), encoding='utf-8')
