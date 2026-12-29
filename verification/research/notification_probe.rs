// Included only in the experimental EL0 overlay. All schedules below are driven
// explicitly with RING_ENTER. No changes to the kernel and no hidden SQ poller.
const _: () = {
    assert!(sys::RING_CANCEL == 58);
    assert!(Error::Cancelled.status() == -11);
};

#[derive(Clone, Copy, PartialEq)]
enum Schedule {
    SlotTag,
    UniqueTag,
    UnsafeShared,
    FreshNotify,
    Drained,
    CancelAll,
    LateBefore,
    LateAfter,
    Burst,
    Silent,
    EarlyCancel,
}

fn send_one(handle: u64) -> Check {
    ensure(
        ok(syscall(sys::NOTIFY_SIGNAL, [handle, 1, 0, 0])),
        "P3 NOTIFY_SIGNAL",
    )
}

fn drain_one(handle: u64) -> Check {
    // The sole peer has returned from SIGNAL. There is no other consumer.
    ensure(call1(sys::NOTIFY_WAIT, handle) == [0, 1, 0, 0], "P3 drain")
}

impl Client {
    // Keep row 1 in flight while row 0 is recycled. The peer capability
    // belongs to the request that issued it, even after its CQE was consumed.
    fn protected(&mut self, kind: Schedule, middle: u64) -> Check {
        let old = 1u64 << 32;
        let next = 2u64 << 32;
        self.empty()?;
        ensure(self.n == 2 && self.tail == 0, "protected start")?;
        let (mut original, delayed) = Prepared::allocate()?.submit(self, old)?;
        ensure(
            call1(sys::HANDLE_INSPECT, delayed.handle())
                == [
                    0,
                    u64::from(aid_abi::obj::NOTIFICATION),
                    u64::from(aid_abi::rights::SIGNAL),
                    0,
                ],
            "peer must hold only SIGNAL",
        )?;
        self.wait_tag(old | 1, middle)?;
        if kind == Schedule::EarlyCancel {
            ensure(original.cancel(self)? == 0, "cancel before take")?;
        }
        self.enter(2, 0, 2, 0)?;
        ensure(
            original.cancel(self)? == 1 && original.cancel(self)? == 0,
            "protected cancel",
        )?;
        self.enter(0, 1, 0, 1)?;
        original.acknowledge(self, 0)?;
        self.enter(0, 0, 0, 0)?;
        let late = match kind {
            Schedule::LateBefore => {
                delayed.send(1)?;
                None
            }
            Schedule::Silent => {
                delayed.close()?;
                None
            }
            Schedule::Burst => {
                // A faulty producer may write several masks using its old
                // SIGNAL-only capability, including across a slot recycle.
                Self::send_signal(delayed.handle(), 1 << 63)?;
                Some(delayed)
            }
            _ => Some(delayed),
        };
        let (mut replacement, fresh) = Prepared::allocate()?.submit(self, next)?;
        self.enter(1, 0, 1, 0)?;
        if let Some(old_peer) = late {
            if kind == Schedule::Burst {
                Self::send_signal(old_peer.handle(), 2)?;
            }
            old_peer.send(1)?;
        }
        self.enter(0, 0, 0, 0)?;
        ensure(
            self.head == 1 && self.load(ring::CQ_HEAD) == 1,
            "late signal moved CQ_HEAD",
        )?;
        fresh.send(1)?;
        self.enter(0, 1, 0, 1)?;
        replacement.acknowledge(self, 1)?;
        send_one(middle)?;
        self.enter(0, 1, 0, 1)?;
        self.inspect([old | 1, 0, 1, 0], 0)?;
        ensure(self.head == 3 && self.retained == 0, "protected count")?;
        self.empty()
    }

    fn wait_tag(&mut self, tag: u64, handle: u64) -> Check {
        ensure(self.offer_tag(tag, handle, 0, 1)? == 0, "P3 WAIT")
    }

    fn cancel_tag(&self, tag: u64, count: u64) -> Check {
        ensure(
            syscall(sys::RING_CANCEL, [self.handle, tag, 0, 0]) == [0, count, 0, 0],
            "P3 RING_CANCEL count",
        )
    }

    fn schedule(&mut self, kind: Schedule, first: u64, second: u64, third: u64) -> Check {
        use Schedule::*;
        let alias = matches!(kind, SlotTag | CancelAll);
        let old = if alias { 0 } else { 1u64 << 32 };
        let next = if alias { 0 } else { 2u64 << 32 };
        let middle = old | 1;
        let cancelled = u64::from(Error::Cancelled.status() as u32);
        self.empty()?;
        ensure(
            self.n == 2 && self.tail == 0 && self.load(ring::ENTRIES) == 2,
            "P3 start",
        )?;
        self.wait_tag(old, first)?;
        self.wait_tag(middle, second)?;
        self.enter(2, 0, 2, 0)?;
        match kind {
            SlotTag | UniqueTag => {
                send_one(first)?;
                self.enter(0, 1, 0, 1)?;
                self.cancel_tag(old, 0)?;
                // Reuse SQ row zero while the first completion still occupies CQ.
                self.wait_tag(next, third)?;
                ensure(self.load(ring::SQ_HEAD) == 2, "P3 third WAIT already taken")?;
                if alias {
                    // Negative control. A consumer dispatching by row alone calls
                    // this a match for the new WAIT, before that WAIT even ran.
                    self.inspect([next, 0, 1, 0], 0)?;
                } else {
                    self.inspect([next, 0, 1, 0], 1)?;
                    self.inspect([old, 0, 1, 0], 0)?;
                }
                self.enter(1, 0, 1, 0)?;
                send_one(third)?;
                self.enter(0, 1, 0, 1)?;
                self.inspect([next, 0, 1, 0], 0)?;
            }
            UnsafeShared | FreshNotify | Drained => {
                self.cancel_tag(old, 1)?;
                self.enter(0, 1, 0, 1)?;
                self.inspect([old, cancelled, 0, 0], 0)?;
                self.cancel_tag(old, 0)?;
                if kind == Drained {
                    // After a handshake with the only producer, consume the spare
                    // bit before assigning this object to the next generation.
                    send_one(first)?;
                    drain_one(first)?;
                }
                let object = if kind == FreshNotify { third } else { first };
                self.wait_tag(next, object)?;
                self.enter(1, 0, 1, 0)?;
                if kind != Drained {
                    send_one(first)?; // deliberately delayed response for request one
                }
                if kind != UnsafeShared {
                    self.enter(0, 0, 0, 0)?;
                    send_one(object)?; // only the two safe schedules send the new reply
                }
                self.enter(0, 1, 0, 1)?;
                self.inspect([next, 0, 1, 0], 0)?;
                if kind == FreshNotify {
                    // Old signal is still on its original object.
                    drain_one(first)?;
                }
            }
            CancelAll => {
                self.wait_tag(next, third)?;
                self.enter(1, 0, 1, 0)?;
                self.cancel_tag(old, 2)?;
                self.cancel_tag(old, 0)?;
                self.enter(0, 2, 0, 2)?;
                for _ in 0..2 {
                    self.inspect([old, cancelled, 0, 0], 0)?;
                }
            }
            LateBefore | LateAfter | Burst | Silent | EarlyCancel => {
                return Err("unprotected schedule");
            }
        }
        send_one(second)?;
        self.enter(0, 1, 0, 1)?;
        self.inspect([middle, 0, 1, 0], 0)?;
        ensure(
            self.head == 3 && self.retained == u32::from(kind == UniqueTag),
            "P3 completion count",
        )?;
        self.empty()
    }
}

fn one_schedule(proc_h: u64, ctl: u64, kind: Schedule) -> Check {
    with_ring(2, proc_h, ctl, |client, first, _| {
        use Schedule::*;
        if matches!(kind, LateBefore | LateAfter | Burst | Silent | EarlyCancel) {
            return client.protected(kind, first);
        }
        let second = new_handle(call1(sys::NOTIFY_CREATE, 0));
        let third = new_handle(call1(sys::NOTIFY_CREATE, 0));
        let result = if second != 0 && third != 0 {
            client.schedule(kind, first, second, third)
        } else {
            Err("P3 NOTIFY_CREATE")
        };
        let mut clean = true;
        for handle in [second, third] {
            if handle != 0 {
                clean &= ok(super::close(handle));
            }
        }
        result?;
        ensure(clean, "P3 close")
    })
}

pub(super) fn notification_probe(t: &mut super::Checks, log: u64, proc_h: u64, ctl: u64) {
    use Schedule::*;
    for (kind, message) in [
        (SlotTag, "slot-tag old=0 next=0 probe=0 third_taken=0"),
        (
            UniqueTag,
            "unique-tag old=4294967296 next=8589934592 probe=1 third_taken=0",
        ),
        (
            UnsafeShared,
            "unsafe-shared old_signal=1 new_signal=0 accepted=1",
        ),
        (
            FreshNotify,
            "fresh-notify old_signal=1 pending=0 new_signal=1 accepted=1",
        ),
        (
            Drained,
            "drained old_signal=1 drained=1 pending=0 new_signal=1 accepted=1",
        ),
        (CancelAll, "cancel-all matches=2 repeat=0 cancelled=2"),
        (
            LateBefore,
            "late-before old_signal=1 pending=0 new_signal=1 accepted_new=1",
        ),
        (
            LateAfter,
            "shared-notify old_signal=1 pending=0 new_signal=1 accepted_new=1",
        ),
        (
            Burst,
            "burst old_signal=3 pending=0 new_signal=1 accepted_new=1",
        ),
        (
            Silent,
            "silent old_signal=0 pending=0 new_signal=1 accepted_new=1",
        ),
        (
            EarlyCancel,
            "early-cancel early=0 cancel=1 old_signal=1 pending=0 new_signal=1 accepted_new=1",
        ),
    ] {
        let result = one_schedule(proc_h, ctl, kind);
        if let Err(why) = result {
            write_parts(log, &["AID live FAIL ", why]);
        }
        t.check("AID notifications", result.is_ok());
        if result.is_err() {
            break;
        }
        write_parts(log, &["AID P3 ", message, " sq=3 cq=3 overflow=0"]);
    }
}

// Separate two-thread trial. Only the client maps the ring into its operations.
// The sole producer hands off a signal-only handle once per generation.
// The owning Signal remains in the parent until SENT or worker teardown.
static P3_STACK: super::Stack = super::Stack(core::cell::UnsafeCell::new([0; super::WORKER_STACK]));
static START: AtomicU32 = AtomicU32::new(0);
static DESTINATION: AtomicU32 = AtomicU32::new(0);
static ENTERING: AtomicU32 = AtomicU32::new(0);
static SENT: AtomicU32 = AtomicU32::new(0);
const TRIALS: u32 = 64;
const STOP: u32 = u32::MAX;

fn advance(word: &AtomicU32, step: u32) {
    word.store(step, Ordering::Release);
    super::wake_addr(word, 1);
}

fn await_step(word: &AtomicU32, step: u32) -> bool {
    if word.load(Ordering::Acquire) == step - 1 {
        // A step change between load and WAIT_ADDR returns WOULD_BLOCK.
        // On timeout only the exact generation can allow progress.
        super::wait_addr(word, step - 1, WAIT);
    }
    word.load(Ordering::Acquire) == step
}

extern "C" fn signal_peer(_: u64) -> ! {
    for step in 1..=TRIALS {
        if !await_step(&START, step) {
            advance(&SENT, STOP);
            super::exit(1);
        }
        let target = DESTINATION.swap(0, Ordering::Acquire);
        ENTERING.store(step, Ordering::Release);
        if target == 0 || send_one(u64::from(target)).is_err() {
            advance(&SENT, STOP);
            super::exit(1);
        }
        advance(&SENT, step);
    }
    super::exit(0)
}

impl Client {
    fn arm_round(&mut self, step: u32) -> Check<(one_shot::Pending, Signal)> {
        let tag = (u64::from(step) << 32) | u64::from(self.tail % 2);
        let pair = Prepared::allocate()?.submit(self, tag)?;
        self.enter(1, 0, 1, 0)?;
        Ok(pair)
    }

    fn race(&mut self, active: &mut Option<Signal>, clock: u64) -> Check<u64> {
        let mut cancelled = 0u64;
        let mut next = None;
        for step in 1..=TRIALS {
            let (mut current, sender) = match next.take() {
                Some(pair) => pair,
                None => self.arm_round(step)?,
            };
            let tag = current.tag();
            ensure(active.is_none(), "previous sender still active")?;
            let target = active.insert(sender).handle() as u32;
            ensure(
                DESTINATION
                    .compare_exchange(0, target, Ordering::Release, Ordering::Relaxed)
                    .is_ok(),
                "undelivered SIGNAL",
            )?;
            // First two controls enforce opposite serial outcomes. For each
            // remaining WAIT the peer can signal before or after cancellation.
            if step != 2 {
                advance(&START, step);
            }
            if step == 1 {
                ensure(await_step(&SENT, step), "P3 peer control")?;
            } else if step > 2 && step.is_multiple_of(2) {
                // In half the races, give the woken thread a chance to start
                // before CANCEL. ENTERING precedes SIGNAL, SENT follows it.
                let begin = super::now(clock);
                while ENTERING.load(Ordering::Acquire) != step {
                    ensure(
                        super::now(clock).saturating_sub(begin) < WAIT,
                        "P3 peer start",
                    )?;
                    call1(sys::THREAD_YIELD, 0);
                }
            }
            let count = current.cancel(self)?;
            if count == 1 {
                cancelled |= 1u64 << (step - 1);
                self.enter(0, 1, 0, 1)?;
                current.acknowledge(self, 0)?;
            }
            if step == 2 {
                ensure(count == 1, "cancel must win second control")?;
                self.empty()?;
                // Arm WAIT 3 *before* allowing the peer to send reply 2.
                // The peer still owns the old destination, independent of row 3.
                next = Some(self.arm_round(step + 1)?);
                advance(&START, step);
            }
            ensure(await_step(&SENT, step), "P3 peer timeout")?;
            active.take().ok_or("lost SIGNAL permit")?.close()?;
            if count == 0 {
                self.enter(0, 1, 0, 1)?;
                current.acknowledge(self, 1)?;
            }
            self.cancel_tag(tag, 0)?;
            if step == 2 {
                self.enter(0, 0, 0, 0)?;
                ensure(
                    self.head == 2 && self.tail == 3,
                    "old peer completed WAIT 3",
                )?;
            } else {
                self.empty()?;
            }
        }
        ensure(
            self.head == TRIALS && cancelled & 3 == 2,
            "P3 serial controls",
        )?;
        Ok(cancelled)
    }
}

fn run_race(client: &mut Client, proc_h: u64, ctl: u64, clock: u64, cpu: u64) -> Check<u64> {
    let sc = new_handle(call1(sys::SCHEDCTX_CREATE, 0));
    ensure(sc != 0, "P3 SCHEDCTX_CREATE")?;
    let top = P3_STACK.0.get() as u64 + super::WORKER_STACK as u64;
    let thread = new_handle(syscall(
        sys::THREAD_CREATE,
        [proc_h, signal_peer as *const () as u64, top, 0],
    ));
    let mut started = false;
    let mut active = None;
    let outcome = (|| {
        ensure(thread != 0, "P3 THREAD_CREATE")?;
        ensure(
            ok(super::configure(ctl, sc, 1024, 3 * MS, 0, 0, cpu)),
            "P3 configure",
        )?;
        ensure(
            ok(syscall(sys::SCHEDCTX_BIND, [sc, thread, 0, 0])),
            "P3 SCHEDCTX_BIND",
        )?;
        ensure(ok(call1(sys::THREAD_START, thread)), "P3 THREAD_START")?;
        started = true;
        client.race(&mut active, clock)
    })();
    if started && outcome.is_err() {
        advance(&START, STOP);
    }
    let mut clean =
        !started || (super::wait_dead(clock, &[thread]) && super::thread_code(thread) == 0);
    if let Some(sender) = active.take() {
        clean &= sender.close().is_ok();
    }
    if thread != 0 {
        clean &= ok(super::close(thread));
    }
    clean &= ok(super::close(sc));
    let mask = outcome?;
    ensure(clean, "P3 worker cleanup")?;
    Ok(mask)
}

pub(super) fn notification_race(
    t: &mut super::Checks,
    log: u64,
    proc_h: u64,
    ctl: u64,
    clock: u64,
    cpu: u64,
) {
    let mut mask = 0;
    let result = with_ring(2, proc_h, ctl, |client, _, _| {
        mask = run_race(client, proc_h, ctl, clock, cpu)?;
        Ok(())
    });
    t.check("AID notification race", result.is_ok());
    if let Err(why) = result {
        write_parts(log, &["AID live FAIL ", why]);
        return;
    }
    let mut cpu_text = [0; 20];
    let mut bits = [0; 20];
    let mut count = [0; 20];
    write_parts(
        log,
        &[
            "AID race threads=2 peer_cpu=",
            decimal(cpu, &mut cpu_text),
            " trials=64 controls=2 announced=31 late_pending=0 cancelled=",
            decimal(u64::from(mask.count_ones()), &mut count),
            " mask=",
            decimal(mask, &mut bits),
            " sq=64 cq=64 overflow=0",
        ],
    );
}
