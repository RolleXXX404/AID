"""One-shot AID notifications, one SQ poller and two application participants.

A positive request number is a ghost identity, never an extra ABI field.
Bitsets labelled by these numbers track the sources of *the same* signal bit 1.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from typing import NamedTuple

from verification.research.protocol_abi import CANCELLED, CQ_SIZE, SQ_SIZE, Client, words

REQUESTS = (1, 2, 3)
ALL = (1 << len(REQUESTS)) - 1
EXPECTED = {
    'fresh': None,
    'drained': None,
    'slot-tag': 'stale_ack',
    'shared-notify': None,
    'unsafe-shared': 'stale_signal',
    'duplicate': 'double_completion',
    'abandon': 'lost_ownership',
    'no-recheck': 'orphan_waiter',
    'cycle': 'deadlock',
}


def bit(req):
    return 1 << (req - 1)


def members(mask):
    return tuple(i for i in REQUESTS if mask & bit(i))


def slot(req):
    return (req - 1) % SQ_SIZE


class Completion(NamedTuple):
    req: int
    status: int
    sources: int


class Delivery(NamedTuple):
    req: int  # 0 = return bits to the notification after Outcome::Gone
    sources: int


@dataclass(frozen=True, slots=True)
class State:
    # SQ contents are the contiguous range taken + 1 .. posted. No wrap in this model.
    posted: int = 0
    taken: int = 0
    phase: str = 'idle'
    poll: Delivery | None = None
    pending: int = 0
    queue: tuple[int, ...] = ()
    # One direct RING_CANCEL against the first user_data, including its second lock phase.
    attempted: bool = False
    cancelled: int = 0
    withdraw: tuple[int, ...] = ()
    # A peer issues one signal per request. Its syscall can race the polling CPU.
    sent: int = 0
    peer: Delivery | None = None
    bits: int = 0
    used: int = 0
    drained: int = 0
    cq: tuple[Completion, ...] = ()
    owned: int = 0
    ack: int = 0
    # One-shot profile only. A peer can relinquish its permit without
    # replying to a cancelled request. An object dies at the last reference.
    skipped: int = 0
    released: int = 0
    discarded: int = 0

    def issued(self):
        return (1 << self.posted) - 1

    def reserved(self):
        # No LINK, held entries or multishot. A taken operation holds one reservation up to add.
        return len(self.cq) + self.pending.bit_count() + int(self.phase == 'taken')

    def references(self):
        # A receiver lives through the checked ACK. A sender lives through
        # SIGNAL (including a retry after Gone) or an explicit close.
        tx = self.issued() & ~(self.sent | self.skipped)
        if self.peer:
            tx |= self.peer.sources
        held = self.pending
        if self.phase != 'idle':
            held |= bit(self.taken)
        for req in (*self.queue, *self.withdraw):
            held |= bit(req)
        if self.poll:
            held |= self.poll.sources
        return self.owned, tx, held

    def complete(self):
        return (
            self.ack == (self.sent | self.skipped) == ALL
            and self.phase == 'idle'
            and not self.withdraw
            and not self.peer
            and not self.queue
            and not self.cq
            and not self.owned
        )


class Step(NamedTuple):
    actor: str
    op: str
    data: dict
    after: State
    coverage: tuple[str, ...] = ()
    fault: str | None = None


def violation(s: State):
    """Check independent accounting after each action, including unobservable request identities."""
    taken = (1 << s.taken) - 1
    if not 0 <= s.taken <= s.posted <= len(REQUESTS) or s.posted - s.taken > SQ_SIZE:
        return 'sq_capacity'
    if s.reserved() > CQ_SIZE:
        return 'cq_capacity'
    if s.owned & s.ack or s.owned | s.ack != s.issued():
        return 'lost_ownership'
    # Every taken request is in exactly one of the reserve, pending, CQ and acknowledged sets.
    locations = s.ack | s.pending
    if s.ack & s.pending:
        return 'double_completion'
    if s.phase == 'taken':
        if locations & bit(s.taken):
            return 'double_completion'
        locations |= bit(s.taken)
    for c in s.cq:
        if locations & bit(c.req):
            return 'double_completion'
        locations |= bit(c.req)
        if c.status != (CANCELLED if s.cancelled & bit(c.req) else 0):
            return 'wrong_status'
        if bool(c.sources) != (c.status == 0):
            return 'wrong_payload'
    if locations != taken:
        return 'lost_request'
    # Cancellation and the post-enqueue recheck may each still be responsible for withdrawal.
    for req in s.queue:
        if not (s.pending & bit(req) or req in s.withdraw or (s.phase == 'check' and s.taken == req)):
            return 'orphan_waiter'
    if len(set(s.queue)) != len(s.queue):
        return 'duplicate_waiter'
    for req in members(s.pending):
        origins = (
            int(req in s.queue)
            + int(s.phase == 'added' and s.taken == req)
            + sum(int(d.req == req) for d in (s.poll, s.peer) if d)
        )
        if origins != 1:
            return 'lost_origin'
    if s.skipped & (s.sent | ~(s.ack & s.cancelled)):
        return 'invalid_sender_close'
    if s.released & ~s.issued() or any(s.released & ref for ref in s.references()):
        return 'release_while_live'
    if s.discarded & ~(s.released & s.cancelled):
        return 'wrong_signal_discard'
    if s.bits & s.released:
        return 'bits_after_release'
    seen = 0
    for part in (s.bits, s.used, s.drained, s.discarded, *(d.sources for d in (s.poll, s.peer) if d)):
        if seen & part:
            return 'double_signal'
        seen |= part
    if seen != s.sent or seen & ~s.issued():
        return 'lost_signal'
    return None


class Protocol:
    def __init__(self, client: Client, scenario: str):
        if scenario not in EXPECTED:
            raise ValueError(f'unknown scenario {scenario}')
        self.client = client
        self.scenario = scenario
        self.shared = scenario in ('unsafe-shared', 'drained')
        self.isolated = scenario == 'shared-notify'

    def tag(self, req):
        generation = 0 if self.scenario == 'slot-tag' else 1 + (req - 1) // SQ_SIZE
        return generation << 32 | slot(req)

    def handle(self, req):
        # Object identity, not the numeric CSpace slot. In the protected
        # profile receiver and signal-only capabilities refer to this object
        # through two different handles in the actual adapter.
        return 1 + slot(req) if self.shared else req

    def group(self, req):
        return sum(bit(r) for r in REQUESTS if self.handle(r) == self.handle(req))

    def publish(self, s):
        if s.posted == len(REQUESTS) or s.posted - s.taken == SQ_SIZE:
            return
        req = s.posted + 1
        if (self.shared or self.isolated) and req == 3:
            # Even the unsafe reuse example has already consumed the first completion.
            if not s.ack & bit(1):
                return
            if self.scenario == 'drained':
                # Explicit application handshake: peer finished signal 1, poll returned from arm.
                if not s.sent & bit(1) or (s.peer and s.peer.sources & bit(1)):
                    return
                if s.taken == 1 and s.phase != 'idle':
                    return
                if s.cancelled & bit(1) and not s.drained & bit(1):
                    # Only in the cancelled case, a synchronous WAIT consumes the known spare bit.
                    if s.bits & bit(1):
                        yield Step(
                            'client',
                            'drain',
                            {'handle': 1, 'value': 1},
                            replace(s, bits=s.bits & ~bit(1), drained=s.drained | bit(1)),
                            ('drain_after_cancel',),
                        )
                    return
        row = self.client.wait(s.posted, self.tag(req), self.handle(req))
        yield Step(
            'client',
            'WAIT',
            {'req': req, 'slot': slot(req), 'sqe': row},
            replace(s, posted=req, owned=s.owned | bit(req)),
            ('slot_reused',) if req == 3 else (),
        )

    def client_steps(self, s):
        if s.withdraw:
            req = s.withdraw[0]
            yield Step(
                'client',
                'withdraw',
                {'req': req},
                replace(s, withdraw=s.withdraw[1:], queue=tuple(r for r in s.queue if r != req)),
                ('cancel_before_enqueue',) if s.phase == 'added' and s.taken == req else (),
            )
            return
        yield from self.publish(s)
        if s.owned & bit(1) and not s.attempted and self.scenario != 'cycle':
            # One ring lock section. All pending matches retire, even if signal already took bits.
            gone = tuple(r for r in members(s.pending) if self.tag(r) == self.tag(1))
            mask = sum(map(bit, gone))
            cq = s.cq + tuple(Completion(r, CANCELLED, 0) for r in gone)
            coverage = []
            if gone:
                coverage.append('cancel_wins')
                if any(d and d.req in gone for d in (s.poll, s.peer)):
                    coverage.append('cancel_in_flight')
            elif any(c.req == 1 for c in s.cq):
                coverage.append('completion_wins')
            else:
                coverage.append('cancel_too_early')
            yield Step(
                'client',
                'CANCEL',
                {'tag': self.tag(1), 'count': len(gone), 'removed': gone},
                replace(
                    s,
                    attempted=True,
                    cancelled=mask,
                    withdraw=gone,
                    pending=s.pending & ~mask,
                    cq=cq,
                    owned=s.owned & ~mask if self.scenario == 'abandon' else s.owned,
                ),
                tuple(coverage),
            )
        if s.cq:
            yield self.acknowledge(s)

    def acknowledge(self, s):
        c = s.cq[0]
        row = words(self.tag(c.req), c.status)
        # Dispatch sees only 4 words, the live client table and the result of cancel.
        # Probe the newest ticket for this row first. No ghost identity enters the comparison.
        tries = []
        matched = None
        for req in reversed(members(s.owned)):
            if slot(req) != row[0] % SQ_SIZE:
                continue
            # RING_CANCEL returns only a count. With a unique tag the request is
            # unambiguous. The intentionally unsafe slot-tag policy attributes
            # a single removal to its original target first.
            count = s.cancelled.bit_count()
            status = CANCELLED if (req == 1 and count) or (req == 3 and count == 2) else 0
            expected = words(self.tag(req), status)
            code = self.client.accept(s.ack.bit_count(), row, expected)
            tries.append({'candidate': req, 'expected': expected, 'result': code})
            if code == 0:
                matched = req
                break
        data = {'cqe': row, 'probes': tries, 'accepted_as': matched}
        if matched is None:
            return Step('client', 'retain', data, s, fault='unmatched_completion')
        fault = None
        if matched != c.req:
            fault = 'stale_ack'
        elif c.status == 0 and c.sources != bit(matched):
            fault = 'stale_signal'
        coverage = []
        if len(tries) > 1:
            coverage.append('old_completion_retained')
        if matched == 3 and s.cancelled & bit(1) and not fault:
            coverage.append('reused_after_cancel')
            if self.isolated and s.skipped & bit(1):
                coverage.append('no_old_reply')
            if self.isolated and s.bits & bit(1):
                coverage.append('new_reply_with_old_bit')
        if any(req < matched for req in members(s.owned)):
            coverage.append('out_of_order')
        return Step(
            'client',
            'ACK',
            data,
            replace(s, cq=s.cq[1:], ack=s.ack | bit(matched), owned=s.owned & ~bit(matched)),
            tuple(coverage),
            fault,
        )

    def poll_steps(self, s):
        req = s.taken
        if s.phase == 'idle':
            if s.taken < s.posted and s.reserved() < CQ_SIZE:
                yield Step('poll', 'take', {'req': req + 1}, replace(s, taken=req + 1, phase='taken'))
        elif s.phase == 'taken':
            yield Step('poll', 'add', {'req': req}, replace(s, phase='added', pending=s.pending | bit(req)))
        elif s.phase == 'added':
            sources = s.bits & self.group(req)
            if sources:
                yield Step(
                    'poll',
                    'ready',
                    {'req': req, 'value': 1},
                    replace(s, phase='deliver', poll=Delivery(req, sources), bits=s.bits & ~sources),
                    ('signal_before_wait',),
                )
            else:
                yield Step(
                    'poll', 'enqueue', {'req': req}, replace(s, phase='check', queue=s.queue + (req,))
                )
        elif s.phase == 'check':
            active = bool(s.pending & bit(req))
            remove = not active and self.scenario != 'no-recheck'
            queue = tuple(r for r in s.queue if r != req) if remove else s.queue
            yield Step(
                'poll',
                'recheck',
                {'req': req, 'active': active, 'withdraw': remove},
                replace(s, phase='idle', queue=queue),
                ('recheck_removed',) if queue != s.queue else (),
            )
        elif s.phase == 'deliver':
            yield self.deliver(s, 'poll', s.poll)
        else:
            raise ValueError('bad poll phase')

    def signal(self, s, actor, sources):
        # One notification lock section. Real bits are ORed, so two writes of 1 still read as 1.
        example = members(sources)[0]
        group = self.group(example)
        combined = sources | (s.bits & group)
        req = next((r for r in s.queue if group & bit(r)), None)
        if req:
            s = replace(s, queue=tuple(r for r in s.queue if r != req), bits=s.bits & ~combined)
            delivery = Delivery(req, combined)
        else:
            s = replace(s, bits=s.bits | combined)
            delivery = None
        if actor == 'peer':
            return replace(s, peer=delivery)
        return replace(s, poll=delivery, phase='deliver' if delivery else 'idle')

    def peer_steps(self, s):
        if s.peer:
            yield self.deliver(s, 'peer', s.peer)
        elif self.scenario != 'cycle' or s.ack:
            if self.isolated:
                for req in members(s.ack & s.cancelled & ~(s.sent | s.skipped)):
                    yield Step(
                        'peer', 'close_sender', {'req': req}, replace(s, skipped=s.skipped | bit(req))
                    )
            for req in members(s.issued() & ~(s.sent | s.skipped)):
                # The destination is captured at publication. The old
                # producer never looks up a replacement through the SQ row.
                after = self.signal(replace(s, sent=s.sent | bit(req)), 'peer', bit(req))
                labels = ()
                if self.isolated and req == 1 and s.ack & s.cancelled & bit(1):
                    if s.posted < 3:
                        labels = ('late_before_rearm',)
                    elif 3 in s.queue and not s.sent & bit(3):
                        labels = ('late_after_rearm',)
                yield Step(
                    'peer',
                    'SIGNAL',
                    {'for': req, 'handle': self.handle(req), 'mask': 1},
                    after,
                    labels,
                )

    def deliver(self, s, actor, d):
        if not d.req:
            return Step(
                actor,
                'return_bits',
                {'sources': members(d.sources)},
                self.signal(s, actor, d.sources),
                ('bits_returned',),
            )
        req = d.req
        gone = not s.pending & bit(req)
        data = {'req': req, 'sources': members(d.sources), 'gone': gone}
        if gone and self.scenario != 'duplicate':
            retry = Delivery(0, d.sources)
            return Step(actor, 'gone', data, replace(s, **{actor: retry}))
        after = replace(
            s,
            pending=s.pending & ~bit(req),
            used=s.used | d.sources,
            cq=s.cq + (Completion(req, 0, d.sources),),
        )
        after = replace(after, peer=None) if actor == 'peer' else replace(after, poll=None, phase='idle')
        return Step(actor, 'deliver', data, after)

    def steps(self, s):
        yield from self.client_steps(s)
        yield from self.poll_steps(s)
        yield from self.peer_steps(s)
        if self.isolated:
            rx, tx, held = s.references()
            for req in members(s.issued() & ~s.released):
                group = self.group(req)
                if group & (rx | tx | held):
                    continue
                # The kernel can reclaim an object only after its last
                # reference disappears. This is not a consumer-side WAIT.
                unused = s.bits & group
                yield Step(
                    'kernel',
                    'release_object',
                    {'req': req, 'bits': int(bool(unused))},
                    replace(
                        s,
                        released=s.released | bit(req),
                        bits=s.bits & ~unused,
                        discarded=s.discarded | unused,
                    ),
                    ('discarded_old_bit',) if unused else (),
                )

    def complete(self, s):
        return s.complete() and (not self.isolated or (s.released == ALL and s.bits == 0))

    def check_state(self, s):
        # Use the ghost source only in the monitor. Detect contamination
        # at wakeup or CQ publication even if nobody consumes that row.
        if self.isolated:
            for delivery in (s.poll, s.peer):
                if delivery and delivery.req and delivery.sources != bit(delivery.req):
                    return 'stale_wakeup'
            if any(row.status == 0 and row.sources != bit(row.req) for row in s.cq):
                return 'stale_signal'
        return violation(s)
