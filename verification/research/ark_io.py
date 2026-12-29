"""Replay a pinned Ark transcript on an anonymous host file. No device I/O."""

from __future__ import annotations

import os
from struct import Struct
from tempfile import TemporaryFile

from model import run
from objectinfo import require

REQUEST = Struct('<4Q')
REPLY = Struct('<3Q')
SECTOR = 512
BANK = SECTOR * 12
FENCE = bytes([0xA7]) * SECTOR


def trial(machine, requests, replies, target, *, fail=None, lose=None):
    state = dict(phase=0, bank=0, serial=0, pending=0, sent=0)
    started = run(machine, 'start_tx', [state, 0, 1, 24, (2 << 32) | SECTOR, BANK])
    require(started['result'] == 0, 'transaction rejected')
    state = started['objects']['s']
    window = target[BANK:]
    base = target[:BANK] + bytes(BANK)
    with TemporaryFile() as disk:
        disk.write(FENCE + base + FENCE)
        disk.flush()
        for i, (command, reply) in enumerate(zip(requests, replies, strict=True)):
            issued = run(machine, 'issue', [state, i, [2**64 - 1] * 4])
            state = issued['objects']['s']
            require(tuple(issued['objects']['q']) == command, 'outgoing bytes differ')
            op = command[0] & 0xFFFFFFFF
            require(issued['result'] == command[0] >> 32 == reply[0] == 16 + i, 'mismatched tag or status')
            if op == 4:
                _, sector, count, offset = command
                require(
                    12 <= sector < 24 and count == 1 and offset == (sector - 12) * SECTOR,
                    'write outside bank',
                )
                disk.seek(SECTOR + sector * SECTOR)
                require(disk.write(window[offset : offset + SECTOR]) == SECTOR, 'short write')
            else:
                require(op == 5 and i in (8, 13) and not any(command[1:]), 'malformed FLUSH')
                if i != fail:
                    disk.flush()
                    os.fsync(disk.fileno())
            if i == lose:
                # The selected write was sent. Its reply is missing. A foreign
                # tag and an attempted barrier cannot substitute for completion.
                require(op == 4 and state['sent'] & state['pending'] & (1 << i), 'lost pending write')
                foreign = run(machine, 'complete', [state, [reply[0] + 16, 0, 0]])
                require(foreign['result'] == 4 and foreign['objects']['s'] == state, 'foreign completion')
                next_barrier = 8 if i < 8 else 13
                refused = run(machine, 'issue', [state, next_barrier, [0] * 4])
                require(
                    refused['result'] == 0 and refused['objects']['s'] == state,
                    'advanced past missing reply',
                )
                break
            response = list(reply)
            if i == fail:
                require(op == 5, 'fault must be at a barrier')
                response[0] |= 1 << 32
            completed = run(machine, 'complete', [state, response])
            state = completed['objects']['s']
            if i == fail:
                require(completed['result'] == 3 and state['phase'] == 6, 'failure did not terminate')
                late = run(machine, 'complete', [state, list(reply)])
                require(
                    late['result'] == 5 and late['objects']['s'] == state,
                    'late success revived failed transaction',
                )
                break
            expected = 2 if i == 13 else 1 if i in (7, 8, 12) else 0
            require(completed['result'] == expected, 'incorrect completion or early durability')
        disk.seek(0)
        data = disk.read()
        require(
            len(data) == 2 * SECTOR + 2 * BANK and data[:SECTOR] == data[-SECTOR:] == FENCE,
            'sentinel overwritten',
        )
        require(data[SECTOR : SECTOR + BANK] == base[:BANK], 'changed active bank')
        if fail is None and lose is None:
            require(state['phase'] == 5 and data[SECTOR:-SECTOR] == target, 'final bytes differ')
        else:
            require(state['phase'] != 5, 'unexpected durable result')


def check_io(machine, read):
    requests = list(REQUEST.iter_unpack(read('examples/requests.bin', binary=True)))
    replies = list(REPLY.iter_unpack(read('examples/replies.bin', binary=True)))
    image = read('examples/stable.ark', binary=True)
    require(len(image) == 2 * BANK and len(requests) == len(replies) == 14, 'unexpected transcript')
    trial(machine, requests, replies, image)
    for i in range(14):
        fault = {'fail': i} if i in (8, 13) else {'lose': i}
        trial(machine, requests, replies, image, **fault)
    print(
        'PASS host file: 14 matching requests and replies, 24 sectors, two failed barriers, 12 lost write replies and intact sentinels'
    )
