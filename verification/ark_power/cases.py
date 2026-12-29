"""Power cuts are between operations. Model arbitrary subsets of dirty whole sectors."""

from collections import Counter
from itertools import combinations
from struct import Struct

from objectinfo import require
from verification.lumen import digest
from .vm import BANK, PAGE, boot

RECORD = Struct('<4Q')
RESPONSE = Struct('<3Q')
STATUS = Struct('<6Q')
STEP = Struct('<8Q')


def writes(stop):
    return min(stop, 8) + max(0, min(stop - 9, 4))


def dirty(stop):
    require(0 <= stop <= 15, 'bad cut position')
    return range(0 if stop < 9 else 8 if stop < 14 else 12, writes(stop))


def erased(image, missing):
    data = bytearray(image)
    for i in missing:
        start = BANK + PAGE * i
        data[start : start + PAGE] = bytes(PAGE)
    return bytes(data)


def cuts(image, stop):
    pending = dirty(stop)
    for mask in range(1 << len(pending)):
        drop = [i for k, i in enumerate(pending) if mask & (1 << k)]
        # All writes in the first group survive if any root could be visible.
        expected = 42 if writes(stop) - sum(i >= 8 for i in drop) > 8 else 41
        yield mask, erased(image, drop), expected


def can_decode(missing):
    """Independent coefficient check from the layout of the eight rows."""
    if all(i in missing for i in range(8, 12)):
        return False
    rows = {0}
    for i, vector in enumerate((1, 2, 4, 8, 14, 13, 11, 7)):
        if i not in missing:
            rows |= {r ^ vector for r in rows}
    return len(rows) == 16


def verify_trace(data, mode, requests, replies):
    require(len(data) == STATUS.size + 14 * STEP.size, 'truncated writer frame')
    failed = {16: 8, 17: 13}.get(mode)
    stop = failed + 1 if failed is not None else mode
    count = min(14, stop)
    phase = (
        6
        if failed is not None
        else (1 if count < 8 else 2 if count == 8 else 3 if count < 13 else 4 if count == 13 else 5)
    )
    want = (1, 1, 42, 29) if mode == 15 else (0, 0, 0, 0)
    require(STATUS.unpack_from(data) == (count, phase, *want), 'incorrect phase or ACK')
    for i, row in enumerate(STEP.iter_unpack(data[STATUS.size :])):
        if i >= count:
            require(not any(row), 'activity past cut')
            continue
        require(row[:4] == requests[i], 'outgoing request differs from transcript')
        tag, a, b = replies[i]
        expected = (tag | ((i == failed) << 32), a, b)
        require(row[4:7] == expected, 'wrong reply')
        transition = 3 if i == failed else 2 if i == 13 else 1 if i in (7, 8, 12) else 0
        require(row[7] == transition, 'unexpected completion')
    return stop, phase


def experiment(folder, read):
    def fixture(name):
        return read('examples/' + name, binary=True)

    ready = fixture('stable.ark')
    payload = fixture('original.bin')
    requests = list(RECORD.iter_unpack(fixture('requests.bin')))
    replies = list(RESPONSE.iter_unpack(fixture('replies.bin')))
    require(
        len(ready) == 2 * BANK
        and len(payload) == 2048
        and ready[BANK : BANK + 2048] == payload
        and ready[:2048] != payload
        and len(requests) == len(replies) == 14,
        'unexpected disk fixture',
    )
    base = ready[:BANK] + bytes(BANK)
    generations = {41: base[:2048], 42: payload}
    reads = 0

    def recover(image, want):
        nonlocal reads
        data, _ = boot(folder, image)
        reads += 1
        require(
            data == want.to_bytes(8, 'little') + generations[want],
            f'wrong or partial recovery, expected {want}',
        )

    records = []
    traces = Counter()
    distinct = set()
    confirmed = None
    for mode in range(18):
        raw, seen = boot(folder, base, mode, payload)
        stop, phase = verify_trace(raw, mode, requests, replies)
        offset = BANK + writes(stop) * PAGE
        require(seen == ready[:offset] + base[offset:], 'wrong observed disk prefix')
        row = dict(
            mode=mode,
            completed=min(14, stop),
            phase=phase,
            ack=mode == 15,
            serial_frame_sha256=digest(raw),
            image_sha256=digest(seen),
        )
        records.append(row)
        if mode > 15:
            print(f'PASS injected FLUSH {mode - 15} error, late success ignored, no ACK', flush=True)
            continue
        cases = Counter()
        for mask, image, want in cuts(seen, stop):
            require(not row['ack'] or want == 42, 'durability model admits an ACK without generation 42')
            try:
                recover(image, want)
            except Exception as exc:
                raise RuntimeError(f'cut={mode} loss={mask:#x}: {exc}') from exc
            distinct.add(image)
            cases[want] += 1
        row.update(dirty=list(dirty(stop)), recoveries=dict(cases))
        traces.update(cases)
        if mode == 15:
            confirmed = seen
        print(f'PASS cut={mode} phase={phase} ACK={int(row["ack"])} recoveries={dict(cases)}', flush=True)
    require(traces == {41: 516, 42: 28} and len(distinct) == 271, 'incomplete power-loss sweep')
    require(confirmed == ready, 'state at acknowledgement differs')
    # Deliberately break the storage assumption after the confirmed transaction.
    recover(erased(confirmed, range(8, 12)), 41)
    print('CONTROL if the last FLUSH loses all four roots despite ACK, the reader gets 41', flush=True)
    recover(fixture('damaged.ark'), 42)
    damage = {}
    for count in range(1, 5):
        tally = Counter()
        for missing in combinations(range(12), count):
            want = 42 if can_decode(missing) else 41
            try:
                recover(erased(confirmed, missing), want)
            except Exception as exc:
                raise RuntimeError(f'erased={missing}: {exc}') from exc
            tally[want] += 1
        damage[count] = dict(tally)
        print(f'PASS separate post-ACK control: {count} erased sectors {dict(tally)}', flush=True)
    require(
        damage == {1: {42: 12}, 2: {42: 66}, 3: {42: 220}, 4: {41: 15, 42: 480}},
        'unexpected erasure threshold',
    )
    require(reads == 1339, 'wrong number of reader boots')
    return dict(
        writers=len(records),
        readers=reads,
        cuts=records,
        recoveries=dict(traces),
        distinct_cut_images=len(distinct),
        erasures=damage,
        lying_final_flush=41,
        original_damage=42,
        payload_bytes=2048,
    )
