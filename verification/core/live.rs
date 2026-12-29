//! EL0-only probe, compiled into a temporary aid-init. The AID kernel owns
//! SQ_HEAD, CQ_TAIL and the completion rows. The client never writes those.
use aid_abi::{ANY_CORE, Error, ring, sys, vm};
use aid_sys::{call1, decimal, new_handle, ok, syscall, write_parts};
use core::sync::atomic::{AtomicU32, Ordering, fence};

#[path = "one_shot.rs"]
mod one_shot;
use one_shot::{Prepared, Signal};

mod aid {
    include!("aid_live/notify.rs");
    include!("aid_live/completion.rs");
    include!("aid_live/queue.rs");
    include!("aid_live/memory.rs");
    #[cfg(aid_fixed_eight)]
    include!("aid_live/access8.rs");
    #[cfg(aid_modular)]
    include!("aid_live/observe.rs");
}

const _: () = {
    assert!(aid_abi::ABI_VERSION == 2);
    assert!(sys::NOTIFY_SIGNAL == 28 && sys::NOTIFY_WAIT == 29);
    assert!(aid::Aid_NotifyCommand::Signal.0 == sys::NOTIFY_SIGNAL as u64);
    assert!(aid::Aid_NotifyCommand::Wait.0 == sys::NOTIFY_WAIT as u64);
    assert!(aid::Aid_const_MAX_HANDLE == u32::MAX as u64);
    #[cfg(aid_modular)]
    {
        assert!(aid::Aid_const_aidm_4_ring_6_cursor_8_ATTEMPTS == 4);
        assert!(aid::Aid_aidm_4_ring_6_cursor_10_ReadyCount::new(16).is_some());
        assert!(aid::Aid_aidm_4_ring_6_cursor_10_ReadyCount::new(17).is_none());
        assert!(aid::Aid_HandleWord::new(u32::MAX as u64).is_some());
        assert!(aid::Aid_HandleWord::new(1 << 32).is_none());
    }
    assert!(core::mem::size_of::<aid::Aid_NotifySqe>() == ring::SQE_BYTES);
    assert!(core::mem::size_of::<aid::Aid_Completion>() == ring::CQE_BYTES);
    assert!(ring::SQE_WORDS == 8 && ring::CQE_WORDS == 4);
    assert!(ring::HEADER == 64 && ring::ENTRIES_MAX == 256 && ring::NEED_WAKEUP == 1);
};
const MS: u64 = 1_000_000;
const WAIT: u64 = 2_000 * MS;
const FULL: u32 = 3;
const STREAM: u32 = 4096;
type Check<T = ()> = Result<T, &'static str>;

fn ensure(ok: bool, why: &'static str) -> Check {
    if ok { Ok(()) } else { Err(why) }
}

fn tag(ticket: u32) -> u64 {
    0xa1d0_0000_0000_0000 | u64::from(ticket)
}

struct Client {
    base: *mut u8,
    handle: u64,
    n: u32,
    tail: u32,
    head: u32,
    cancelled: u32,
    retained: u32,
    full: u32,
    polled: bool,
    wakeups: u32,
    reversed: u32,
    streamed: u32,
    #[cfg(aid_fixed_eight)]
    fixed_sq: u32,
    #[cfg(aid_fixed_eight)]
    fixed_cq: u32,
    #[cfg(aid_modular)]
    probe_calls: u32,
    #[cfg(aid_modular)]
    probe_ready: u32,
}

impl Client {
    fn word(&self, offset: usize) -> &AtomicU32 {
        assert!(offset.is_multiple_of(4) && offset + 4 <= ring::HEADER);
        // SAFETY: the ring is mapped and pinned until the client is dropped.
        // Header cursors and flags are only accessed atomically.
        unsafe { AtomicU32::from_ptr(self.base.add(offset).cast()) }
    }

    fn load(&self, offset: usize) -> u32 {
        self.word(offset).load(Ordering::Acquire)
    }

    fn pending(&self) -> Check<u32> {
        // SAFETY: one acquire of the kernel-owned aligned CQ tail.
        let used = unsafe { aid::distance(self.word(ring::CQ_TAIL).as_ptr(), self.head) };
        ensure(used <= 2 * self.n, "CQ distance")?;
        Ok(used)
    }

    #[cfg(aid_modular)]
    fn probe(&mut self) -> Check<u32> {
        ensure(self.n == 8, "CQ probe capacity")?;
        // SAFETY: the aligned atomic remains mapped for all four reads.
        // The kernel owns CQ_TAIL and only this client advances CQ_HEAD.
        let ready = unsafe { aid::observe_cq(self.word(ring::CQ_TAIL).as_ptr(), self.head) };
        ensure(ready <= 16, "CQ probe distance")?;
        self.probe_calls += 1;
        self.probe_ready += u32::from(ready != 0);
        Ok(ready)
    }

    fn needs_wakeup(&self) -> bool {
        // Pair with the poller's barrier after it sets NEED_WAKEUP.
        fence(Ordering::SeqCst);
        // SAFETY: SQ_FLAGS is an aligned, live atomic in the shared header.
        unsafe { aid::need_wakeup(self.word(ring::SQ_FLAGS).as_ptr()) != 0 }
    }

    fn space(&self) -> Check<u32> {
        // SAFETY: SQ_HEAD is a live atomic. This is the only producer.
        let room = unsafe { aid::sq_space(self.word(ring::SQ_HEAD).as_ptr(), self.tail, self.n) };
        ensure(room <= self.n, "SQ space")?;
        Ok(room)
    }

    fn write_offset(&mut self) -> Check<usize> {
        #[cfg(aid_fixed_eight)]
        if self.n == 8 {
            self.fixed_sq += 1;
            // SAFETY: n matches the specialized ABI. One acquire of SQ_HEAD.
            return Ok(unsafe {
                aid::sq_write_offset__n_8(self.word(ring::SQ_HEAD).as_ptr(), self.tail)
            } as usize);
        }
        if self.space()? == 0 {
            return Ok(0);
        }
        // SAFETY: integer ABI only. The caller validates the offset before use.
        Ok(unsafe { aid::sq_offset(self.tail, self.n) } as usize)
    }

    fn offer(&mut self, handle: u64, mask: u64, mode: u32) -> Check<u32> {
        self.offer_tag(tag(self.tail), handle, mask, mode)
    }

    fn offer_tag(&mut self, user_data: u64, handle: u64, mask: u64, mode: u32) -> Check<u32> {
        let at = self.write_offset()?;
        if at == 0 {
            self.full += 1;
            return Ok(FULL);
        }
        ensure(at == ring::sq_offset(self.tail % self.n), "SQ offset")?;
        // SAFETY: the current ticket reserves one aligned 64-byte row until publication.
        let row: *mut [u64; 8] = unsafe { self.base.add(at).cast() };
        let next = self.tail.wrapping_add(1);
        let local_error = handle > aid::Aid_const_MAX_HANDLE || mode > 1;
        // SAFETY: read only our unsubmitted, initialized row. Used to check local cancellation.
        let before = local_error.then(|| unsafe { row.read_volatile() });
        // SAFETY: exactly one free SQE, disjoint atomic tail and the next ticket.
        // No access to a successfully published row occurs after this call.
        let status = unsafe {
            aid::post_notify(
                row.cast(),
                self.word(ring::SQ_TAIL).as_ptr(),
                next,
                user_data,
                handle,
                mask,
                mode,
            )
        };
        if let Some(snapshot) = before {
            ensure(
                status
                    == if handle > aid::Aid_const_MAX_HANDLE {
                        aid::Aid_NotifyResult::WideHandle
                    } else {
                        aid::Aid_NotifyResult::BadMode
                    },
                "cancel status",
            )?;
            ensure(self.load(ring::SQ_TAIL) == self.tail, "cancel moved tail")?;
            // SAFETY: tail did not advance, so no reader owns this row.
            ensure(
                unsafe { row.read_volatile() } == snapshot,
                "cancel changed row",
            )?;
            self.cancelled += 1;
        } else {
            ensure(
                status == aid::Aid_NotifyResult::Ok && self.load(ring::SQ_TAIL) == next,
                "publication",
            )?;
            self.tail = next;
        }
        Ok(status.0)
    }

    fn post(&mut self, handle: u64, mask: u64, mode: u32) -> Check {
        ensure(self.offer(handle, mask, mode)? == 0, "SQ unexpectedly full")
    }

    fn enter(&self, request: u32, minimum: u32, took: u32, available: u32) -> Check {
        let [status, accepted, count, _] = syscall(
            sys::RING_ENTER,
            [
                self.handle,
                u64::from(request),
                u64::from(minimum),
                if minimum == 0 { 0 } else { WAIT },
            ],
        );
        ensure(status == 0, "RING_ENTER status")?;
        ensure(accepted == u64::from(took), "RING_ENTER submitted")?;
        ensure(
            count == u64::from(available) && self.pending()? == available,
            "CQ count",
        )
    }

    fn read_offset(&mut self) -> Check<usize> {
        #[cfg(aid_fixed_eight)]
        if self.n == 8 {
            self.fixed_cq += 1;
            // SAFETY: n matches the specialized ABI. One acquire of CQ_TAIL.
            let at =
                unsafe { aid::cq_read_offset__n_8(self.word(ring::CQ_TAIL).as_ptr(), self.head) };
            ensure(at != 0, "empty CQ")?;
            ensure(at != 1, "CQ distance")?;
            return Ok(at as usize);
        }
        ensure(self.pending()? != 0, "empty CQ")?;
        // SAFETY: integer ABI only. The caller validates the offset before use.
        Ok(unsafe { aid::cq_offset(self.head, self.n) } as usize)
    }

    fn inspect(&mut self, expected: [u64; 4], mismatch: u32) -> Check {
        let at = self.read_offset()?;
        ensure(
            at == ring::cq_offset(self.n, self.head % (2 * self.n)),
            "CQ offset",
        )?;
        let next = self.head.wrapping_add(1);
        // SAFETY: the acquire in read_offset observed a published CQE. The kernel cannot
        // reuse this row until the sole reader releases CQ_HEAD. We never write the row.
        let result = unsafe {
            aid::accept_cqe(
                self.base.add(at).cast(),
                self.word(ring::CQ_HEAD).as_ptr(),
                next,
                expected[0],
                expected[1],
                expected[2],
                expected[3],
            )
        };
        ensure(
            Some(result) == aid::Aid_CqeResult::from_code(mismatch),
            match result {
                aid::Aid_CqeResult::Ok => "unexpected consume",
                aid::Aid_CqeResult::Tag => "CQ tag",
                aid::Aid_CqeResult::Status => "CQ status/flags",
                aid::Aid_CqeResult::Value0 => "CQ value 0",
                aid::Aid_CqeResult::Value1 => "CQ value 1",
                _ => "invalid CQ result",
            },
        )?;
        if result == aid::Aid_CqeResult::Ok {
            self.head = next;
        } else {
            self.retained += 1;
        }
        ensure(self.load(ring::CQ_HEAD) == self.head, "CQ acknowledgement")
    }

    fn expect(&mut self, status: i64, v0: u64) -> Check {
        let cqe = ring::Cqe {
            user_data: tag(self.head),
            status: status as i32,
            flags: 0,
            values: [v0, 0],
        };
        self.inspect(cqe.to_words(), 0)
    }

    fn empty(&self) -> Check {
        ensure(
            self.head == self.tail
                && self.load(ring::SQ_HEAD) == self.tail
                && self.load(ring::SQ_TAIL) == self.tail
                && self.load(ring::CQ_HEAD) == self.head
                && self.load(ring::CQ_TAIL) == self.head
                && self.pending()? == 0
                && self.load(ring::OVERFLOW) == 0,
            "ring not drained",
        )
    }
}

impl Client {
    const CANCELLED: u64 = Error::Cancelled.status() as u32 as u64;

    fn new_notification() -> Check<u64> {
        let id = new_handle(call1(sys::NOTIFY_CREATE, 0));
        ensure(
            id != 0 && id <= u64::from(u32::MAX),
            "one-shot NOTIFY_CREATE",
        )?;
        Ok(id)
    }

    fn signal_only(receiver: u64) -> Check<u64> {
        let id = new_handle(super::dup(receiver, aid_abi::rights::SIGNAL));
        ensure(id != 0 && id <= u64::from(u32::MAX), "one-shot HANDLE_DUP")?;
        Ok(id)
    }

    fn close_notification(id: u64) -> Check {
        ensure(ok(super::close(id)), "one-shot HANDLE_CLOSE")
    }

    fn send_signal(handle: u64, mask: u64) -> Check {
        ensure(
            mask != 0 && ok(syscall(sys::NOTIFY_SIGNAL, [handle, mask, 0, 0])),
            "one-shot NOTIFY_SIGNAL",
        )
    }

    fn cancel_wait(&self, tag: u64) -> Check<u64> {
        let [status, count, _, _] = syscall(sys::RING_CANCEL, [self.handle, tag, 0, 0]);
        ensure(status == 0, "RING_CANCEL status")?;
        Ok(count)
    }

    fn direct(&mut self, notify: u64, clock: u64) -> Check<Signal> {
        ensure(self.load(ring::ENTRIES) == self.n, "RING_CREATE entries")?;
        self.empty()?;
        ensure(self.offer(1 << 32, 1, 0)? == 1, "wide handle")?;
        ensure(self.offer(notify, 1, 2)? == 2, "unknown mode")?;
        self.enter(1, 0, 0, 0)?;
        self.empty()?;

        // Two full SQ batches fill CQ. A third published SQE must remain pending.
        let mut bits = 0u64;
        for batch in 1..=2 {
            for _ in 0..self.n {
                let bit = 1u64 << (self.tail.wrapping_sub(1) % 64);
                self.post(notify, bit, 0)?;
                bits |= bit;
            }
            ensure(self.offer(notify, 1, 0)? == FULL, "SQ overcommit")?;
            self.enter(self.n, 0, self.n, batch * self.n)?;
            ensure(
                self.load(ring::SQ_HEAD) == self.tail && self.load(ring::CQ_TAIL) == self.tail,
                "kernel batch cursors",
            )?;
        }
        self.post(notify, 1, 0)?;
        bits |= 1;
        self.enter(1, 0, 0, 2 * self.n)?;
        ensure(
            self.load(ring::SQ_HEAD) == self.tail.wrapping_sub(1),
            "backpressure",
        )?;

        // Challenge each word of the first real CQE. None may recycle the row.
        let words = [tag(self.head), 0, 0, 0];
        for i in 0..4 {
            let mut wrong = words;
            wrong[i] ^= 1 << 63;
            self.inspect(wrong, i as u32 + 1)?;
            ensure(self.pending()? == 2 * self.n, "retain lost CQE")?;
        }
        self.expect(0, 0)?;
        self.enter(1, 0, 1, 2 * self.n)?;
        for _ in 0..2 * self.n {
            self.expect(0, 0)?;
        }
        self.empty()?;

        // Verify the actual notification state, not just success statuses.
        self.post(notify, u64::MAX, 1)?;
        self.enter(1, 1, 1, 1)?;
        self.expect(0, bits)?;

        // Valid-width handles reach the kernel and fail via a real error CQE.
        for (h, why) in [(0, Error::InvalidHandle), (clock, Error::WrongType)] {
            self.post(h, 1, 0)?;
            self.enter(1, 1, 1, 1)?;
            self.expect(why.status(), 0)?;
        }

        // Wait is pending until explicitly signalled outside the ring.
        self.post(notify, 0, 1)?;
        self.enter(1, 0, 1, 0)?;
        ensure(
            ok(syscall(sys::NOTIFY_SIGNAL, [notify, 0x104, 0, 0])),
            "signal pending",
        )?;
        self.enter(0, 1, 0, 1)?;
        self.expect(0, 0x104)?;

        // Never arm a cancellable wait on the notification used by later
        // operations. The old producer can still signal after cancellation.
        let waiting = tag(self.tail);
        let (mut pending, late) = Prepared::allocate()?.submit(self, waiting)?;
        self.enter(1, 0, 1, 0)?;
        ensure(pending.cancel(self)? == 1, "RING_CANCEL")?;
        pending.acknowledge(self, 0)?;
        ensure(
            syscall(sys::RING_CANCEL, [self.handle, pending.tag(), 0, 0]) == [0; 4],
            "cancel twice",
        )?;
        self.empty()?;
        Ok(late)
    }

    fn set_poll(&mut self, ctl: u64, cpu: u64) -> Check {
        let idle = if cpu == ANY_CORE { 0 } else { 2 * MS };
        ensure(
            ok(syscall(sys::RING_POLL, [self.handle, ctl, cpu, idle])),
            "RING_POLL",
        )?;
        self.polled = cpu != ANY_CORE;
        Ok(())
    }

    fn reversed_pair(&mut self, first: u64, second: u64, late: Signal) -> Check {
        let ticket = self.tail;
        self.post(first, 0, 1)?;
        self.post(second, 0, 1)?;
        self.enter(2, 0, 2, 0)?;
        // Same payload as the first real reply. A unique tag alone would
        // not detect an old signal delivered to this new WAIT.
        late.send(0x100)?;
        self.enter(0, 0, 0, 0)?;
        ensure(
            ok(syscall(sys::NOTIFY_SIGNAL, [second, 0x200, 0, 0])),
            "reverse signal 2",
        )?;
        self.enter(0, 1, 0, 1)?;
        // Deliberately ask for the oldest submission. Its CQE has not arrived yet.
        self.inspect([tag(ticket), 0, 0x200, 0], 1)?;
        self.inspect([tag(ticket.wrapping_add(1)), 0, 0x200, 0], 0)?;
        self.reversed += 1;
        ensure(
            ok(syscall(sys::NOTIFY_SIGNAL, [first, 0x100, 0, 0])),
            "reverse signal 1",
        )?;
        self.enter(0, 1, 0, 1)?;
        self.inspect([tag(ticket), 0, 0x100, 0], 0)?;
        self.reversed += 1;
        self.empty()
    }

    fn kick(&mut self, must_sleep: bool) -> Check {
        let asleep = self.needs_wakeup();
        ensure(!must_sleep || asleep, "missing wakeup flag after post")?;
        if asleep {
            let [status, accepted, _, _] = syscall(sys::RING_ENTER, [self.handle, 0, 0, 0]);
            ensure(status == 0 && accepted == 0, "RING_ENTER wake")?;
            self.wakeups += 1;
        }
        Ok(())
    }

    fn kick_and_observe(&mut self, clock: u64, must_sleep: bool) -> Check {
        self.kick(must_sleep)?;
        // Do not wait via RING_ENTER here: that would mask a missing kick.
        for _ in 0..200 {
            #[cfg(aid_modular)]
            let ready = self.probe()?;
            #[cfg(not(aid_modular))]
            let ready = self.pending()?;
            if ready != 0 {
                // There is exactly one outstanding request at each of these sites.
                #[cfg(aid_modular)]
                ensure(
                    ready == 1 && self.pending()? == ready,
                    "CQ probe disagreement",
                )?;
                return Ok(());
            }
            super::sleep_ns(clock, 5 * MS);
        }
        Err("poll completion timeout")
    }

    fn stream(&mut self, notify: u64, clock: u64) -> Check {
        let mut sent = 0;
        let mut stalls = 0;
        while self.streamed < STREAM {
            // The producer and the kernel can run on different CPUs. Snapshot
            // capacity once per burst, and recheck before each reservation.
            let mut batch = self.space()?.min(STREAM - sent);
            // Stop at zero on rollover. Let the poller catch up before reusing
            // any post-rollover ticket and observe all four cursors together.
            if self.tail != 0 {
                batch = batch.min(self.tail.wrapping_neg());
            } else if self.head != 0 {
                batch = 0;
            } else {
                self.empty()?;
            }
            for _ in 0..batch {
                self.post(notify, 1u64 << (sent % 64), 0)?;
                sent += 1;
            }
            let ready = self.pending()?;
            ensure(
                ready <= sent - self.streamed,
                "unexpected stream completion",
            )?;
            for _ in 0..ready {
                self.expect(0, 0)?;
                self.streamed += 1;
            }
            if batch != 0 || ready != 0 {
                // Both SQ submission and CQ recycling can unblock a sleeping poller.
                self.kick(false)?;
                stalls = 0;
            } else {
                stalls += 1;
                ensure(stalls <= 2000, "stream stalled")?;
                super::sleep_ns(clock, MS / 4);
            }
        }
        ensure(sent == STREAM, "short stream")?;
        self.empty()?;
        self.post(notify, 0, 1)?;
        self.kick_and_observe(clock, false)?;
        self.expect(0, u64::MAX)?;
        self.empty()
    }

    fn poll_test(&mut self, notify: u64, clock: u64, ctl: u64, online: u64) -> Check {
        // The queue is empty and polling is still disabled. Force exhaustion.
        #[cfg(aid_modular)]
        ensure(self.probe()? == 0, "expected empty CQ")?;
        self.set_poll(ctl, online.saturating_sub(1))?;
        for _ in 0..100 {
            super::sleep_ns(clock, 10 * MS);
            if self.needs_wakeup() {
                break;
            }
        }
        ensure(self.needs_wakeup(), "poller never slept")?;
        self.post(notify, 0x410, 0)?;
        self.kick_and_observe(clock, true)?;
        self.enter(1, 1, 0, 1)?;
        self.expect(0, 0)?;
        self.post(notify, 0, 1)?;
        self.kick_and_observe(clock, false)?;
        self.enter(1, 1, 0, 1)?;
        self.expect(0, 0x410)?;
        self.stream(notify, clock)?;
        self.set_poll(ctl, ANY_CORE)?;
        // Once polling is off, the syscall must report a submission again.
        self.post(notify, 0x8000, 0)?;
        self.enter(1, 1, 1, 1)?;
        self.expect(0, 0)?;
        self.post(notify, 0, 1)?;
        self.enter(1, 1, 1, 1)?;
        self.expect(0, 0x8000)?;
        self.empty()
    }
}

fn with_ring(
    n: u32,
    proc_h: u64,
    ctl: u64,
    exercise: impl FnOnce(&mut Client, u64, u32) -> Check,
) -> Check {
    // Reuse the temporary VA of init's completed ring_poll_test. Never replace a mapping.
    let base = vm::MAP_BASE + (9 << 30);
    let bytes = (ring::bytes(n) as u64).next_multiple_of(vm::ALIGN);
    let mo = new_handle(super::memobj(bytes));
    ensure(mo != 0, "MEMOBJ_CREATE")?;
    if !ok(super::aspace_map(
        proc_h,
        mo,
        base,
        0,
        bytes,
        vm::PROT_READ | vm::PROT_WRITE,
    )) {
        super::close(mo);
        return Err("ASPACE_MAP");
    }
    let start = 0u32;
    let handle = new_handle(syscall(sys::RING_CREATE, [mo, u64::from(n), 0, 0]));
    let notify = new_handle(call1(sys::NOTIFY_CREATE, 0));
    let mut client = Client {
        base: base as *mut u8,
        handle,
        n,
        tail: start,
        head: start,
        cancelled: 0,
        retained: 0,
        full: 0,
        polled: false,
        wakeups: 0,
        reversed: 0,
        streamed: 0,
        #[cfg(aid_fixed_eight)]
        fixed_sq: 0,
        #[cfg(aid_fixed_eight)]
        fixed_cq: 0,
        #[cfg(aid_modular)]
        probe_calls: 0,
        #[cfg(aid_modular)]
        probe_ready: 0,
    };
    let result = (|| {
        ensure(handle != 0 && notify != 0, "RING_CREATE/NOTIFY_CREATE")?;
        exercise(&mut client, notify, start)
    })();

    // Try all cleanup operations even after a failed assertion or poll setup.
    let mut clean = !client.polled || client.set_poll(ctl, ANY_CORE).is_ok();
    if handle != 0 {
        clean &= ok(super::close(handle));
    }
    if notify != 0 {
        clean &= ok(super::close(notify));
    }
    clean &= ok(super::aspace_unmap(proc_h, base, bytes));
    clean &= ok(super::close(mo));
    result?;
    ensure(clean, "ring cleanup")
}

fn run_one(n: u32, log: u64, clock: u64, proc_h: u64, ctl: u64, online: u64) -> Check {
    with_ring(n, proc_h, ctl, |client, notify, start| {
        let late = client.direct(notify, clock)?;
        if n == 8 {
            let other = new_handle(call1(sys::NOTIFY_CREATE, 0));
            ensure(other != 0, "second NOTIFY_CREATE")?;
            let pair = client.reversed_pair(notify, other, late);
            let closed = ok(super::close(other));
            pair?;
            ensure(closed, "second NOTIFY close")?;
            client.poll_test(notify, clock, ctl, online)?;
        } else {
            late.send(0x100)?;
            client.empty()?;
        }
        ensure(
            client.tail.wrapping_sub(start) == 2 * n + 6 + if n == 8 { STREAM + 7 } else { 0 },
            "ticket count",
        )?;
        ensure(
            client.cancelled == 2 && client.retained == 4 + u32::from(n == 8) && client.full == 2,
            "path counts",
        )?;
        client.empty()?;
        log_counts(client, log, start)
    })
}

fn log_counts(client: &Client, log: u64, start: u32) -> Check {
    let n = client.n;
    #[cfg(aid_modular)]
    if n == 8 {
        ensure(
            (4..=601).contains(&client.probe_calls) && client.probe_ready == 3,
            "CQ probe counts",
        )?;
        let mut calls = [0; 20];
        let mut ready = [0; 20];
        let mut empty = [0; 20];
        write_parts(
            log,
            &[
                "AID modular n=8 calls=",
                decimal(client.probe_calls.into(), &mut calls),
                " ready=",
                decimal(client.probe_ready.into(), &mut ready),
                " exhausted=",
                decimal((client.probe_calls - client.probe_ready).into(), &mut empty),
            ],
        );
    } else {
        ensure(
            client.probe_calls == 0 && client.probe_ready == 0,
            "CQ probe on wrong capacity",
        )?;
    }

    #[cfg(aid_fixed_eight)]
    if n == 8 {
        ensure(
            client.fixed_sq == client.tail.wrapping_sub(start) + client.cancelled + client.full
                && client.fixed_cq == client.head.wrapping_sub(start) + client.retained,
            "specialized call counts",
        )?;
        let mut sq = [0; 20];
        let mut cq = [0; 20];
        write_parts(
            log,
            &[
                "AID fixed n=8 sq_checks=",
                decimal(client.fixed_sq.into(), &mut sq),
                " cq_checks=",
                decimal(client.fixed_cq.into(), &mut cq),
            ],
        );
    } else {
        ensure(
            client.fixed_sq == 0 && client.fixed_cq == 0,
            "specialization on wrong capacity",
        )?;
    }

    let mut a = [0; 20];
    let mut b = [0; 20];
    let mut c = [0; 20];
    let mut d = [0; 20];
    let mut e = [0; 20];
    let mut f = [0; 20];
    let mut g = [0; 20];
    let mut h = [0; 20];
    let mut i = [0; 20];
    let mut j = [0; 20];
    let mut k = [0; 20];
    write_parts(
        log,
        &[
            "AID live SQ/CQ n=",
            decimal(n.into(), &mut a),
            " sq=",
            decimal(client.tail.wrapping_sub(start).into(), &mut b),
            " cq=",
            decimal(client.head.wrapping_sub(start).into(), &mut c),
            " cancel=",
            decimal(client.cancelled.into(), &mut d),
            " retain=",
            decimal(client.retained.into(), &mut e),
            " full=",
            decimal(client.full.into(), &mut f),
            " wake=",
            decimal(client.wakeups.into(), &mut g),
            " reverse=",
            decimal(client.reversed.into(), &mut h),
            " stream=",
            decimal(client.streamed.into(), &mut i),
            " start=",
            decimal(start.into(), &mut j),
            " end=",
            decimal(client.head.into(), &mut k),
        ],
    );
    Ok(())
}

pub(super) fn test(
    checks: &mut super::Checks,
    log: u64,
    clock: u64,
    proc_h: u64,
    ctl: u64,
    online: u64,
) {
    for n in [1, 2, 4, 8, 16, 32, 64, 128, 256] {
        let result = run_one(n, log, clock, proc_h, ctl, online);
        if let Err(why) = result {
            let mut size = [0; 20];
            write_parts(
                log,
                &["AID live FAIL n=", decimal(n.into(), &mut size), " ", why],
            );
        }
        checks.check("AID live SQ/CQ", result.is_ok());
        if result.is_err() {
            break;
        }
    }
}
