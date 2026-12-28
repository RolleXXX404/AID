//! Host-only submission/completion model for NOTIFY_SIGNAL. No system calls to AID.
//! Locks guard test storage even on a compiler bug. This tests the protocol and
//! ABI, not whether release/acquire alone suffices on every hardware memory model.

use aid_abi::{ring, sys};
use std::mem::{offset_of, size_of};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU32, Ordering, fence};
use std::sync::mpsc::{TrySendError, sync_channel};
use std::thread;
use std::time::{Duration, Instant};

include!(env!("AID_MODULE_DECLS"));
include!(env!("AID_RING_DECLS"));

#[repr(C, align(64))]
struct Header {
    sq_head: AtomicU32,
    sq_tail: AtomicU32,
    cq_head: AtomicU32,
    cq_tail: AtomicU32,
    entries: u32,
    overflow: AtomicU32,
    flags: AtomicU32,
}

const _: () = {
    assert!(size_of::<Header>() == ring::HEADER);
    assert!(offset_of!(Header, sq_head) == ring::SQ_HEAD);
    assert!(offset_of!(Header, sq_tail) == ring::SQ_TAIL);
    assert!(offset_of!(Header, cq_head) == ring::CQ_HEAD);
    assert!(offset_of!(Header, cq_tail) == ring::CQ_TAIL);
    assert!(offset_of!(Header, entries) == ring::ENTRIES);
    assert!(offset_of!(Header, overflow) == ring::OVERFLOW);
    assert!(offset_of!(Header, flags) == ring::SQ_FLAGS);
    assert!(ring::SQE_WORDS == 8 && ring::CQE_WORDS == 4 && ring::NEED_WAKEUP == 1);
};

#[repr(align(64))]
struct Submission([u64; ring::SQE_WORDS]);

#[repr(align(32))]
struct Completion([u64; ring::CQE_WORDS]);

struct Queue {
    h: Header,
    sq: Vec<Mutex<Submission>>,
    cq: Vec<Mutex<Completion>>,
}

// One owner per pair of cursors. No second split while either side is live.
struct Client<'a> {
    queue: &'a Queue,
    tail: u32,
    head: u32,
}

struct Service<'a> {
    queue: &'a Queue,
    head: u32,
    tail: u32,
}

#[must_use]
struct Reservation<'a> {
    queue: &'a Queue,
    tail: &'a mut u32,
    index: usize,
}

impl Queue {
    fn new(n: u32, start: u32) -> Self {
        assert!(n.is_power_of_two() && n <= ring::ENTRIES_MAX);
        // SAFETY: by-value integer, no references cross the ABI.
        assert_eq!(unsafe { ring_bytes(n.into()) }, ring::bytes(n) as u64);
        Self {
            h: Header {
                sq_head: start.into(),
                sq_tail: start.into(),
                cq_head: start.into(),
                cq_tail: start.into(),
                entries: n,
                overflow: 0.into(),
                flags: 0.into(),
            },
            sq: (0..n)
                .map(|_| Mutex::new(Submission([u64::MAX; 8])))
                .collect(),
            cq: (0..2 * n)
                .map(|_| Mutex::new(Completion([u64::MAX; 4])))
                .collect(),
        }
    }

    fn split(&mut self) -> (Client<'_>, Service<'_>) {
        let h = &self.h;
        let client = Client {
            queue: self,
            tail: h.sq_tail.load(Ordering::Acquire),
            head: h.cq_head.load(Ordering::Acquire),
        };
        let service = Service {
            queue: self,
            head: h.sq_head.load(Ordering::Acquire),
            tail: h.cq_tail.load(Ordering::Acquire),
        };
        (client, service)
    }

    fn sq_index(&self, ticket: u32) -> usize {
        let n = self.h.entries;
        // SAFETY: only scalar values cross the ABI. Verify the offset before indexing.
        let at = unsafe { sq_offset(ticket, n) } as usize;
        assert_eq!(at, ring::sq_offset(ticket % n));
        (at - ring::HEADER) / ring::SQE_BYTES
    }

    fn cq_index(&self, ticket: u32) -> usize {
        let n = self.h.entries;
        // SAFETY: only scalar values cross the ABI. The CQ is twice as long as the SQ.
        let at = unsafe { cq_offset(ticket, n) } as usize;
        assert_eq!(at, ring::cq_offset(n, ticket % (2 * n)));
        (at - ring::cq_offset(n, 0)) / ring::CQE_BYTES
    }

    fn drained(&self, expected: u32) {
        for cursor in [
            &self.h.sq_head,
            &self.h.sq_tail,
            &self.h.cq_head,
            &self.h.cq_tail,
        ] {
            assert_eq!(cursor.load(Ordering::Acquire), expected);
        }
        assert_eq!(self.h.flags.load(Ordering::Acquire), 0);
        assert_eq!(self.h.overflow.load(Ordering::Acquire), 0);
    }
}

impl Client<'_> {
    fn reserve(&mut self) -> Option<Reservation<'_>> {
        let h = &self.queue.h;
        // SAFETY: sq_head is an aligned AtomicU32, live for the complete call.
        let space = unsafe { sq_space(h.sq_head.as_ptr(), self.tail, h.entries) };
        assert!(space <= h.entries);
        if space == 0 {
            return None;
        }
        let index = self.queue.sq_index(self.tail);
        Some(Reservation {
            queue: self.queue,
            tail: &mut self.tail,
            index,
        })
    }

    fn pop(&mut self) -> Option<ring::Cqe> {
        let h = &self.queue.h;
        let used = h.cq_tail.load(Ordering::Acquire).wrapping_sub(self.head);
        assert!(used <= 2 * h.entries);
        if used == 0 {
            return None;
        }
        let index = self.queue.cq_index(self.head);
        let words = self.queue.cq[index].lock().unwrap().0;
        self.head = self.head.wrapping_add(1);
        h.cq_head.store(self.head, Ordering::Release);
        Some(ring::Cqe::from_words(&words))
    }

    fn needs_kick(&self) -> bool {
        // Pair with Service::arm, after publishing or freeing a completion slot.
        fence(Ordering::SeqCst);
        // SAFETY: flags is a separate live AtomicU32 with only atomic accesses.
        unsafe { need_wakeup(self.queue.h.flags.as_ptr()) != 0 }
    }
}

impl Reservation<'_> {
    fn post(self, tag: u64, handle: u64) -> bool {
        let mut row = self.queue.sq[self.index].lock().unwrap();
        let before = row.0;
        let shared = &self.queue.h.sq_tail;
        let next = self.tail.wrapping_add(1);
        // SAFETY: the exclusive reservation and guard cover exactly eight words.
        // The atomic cursor is disjoint from the row and has a single writer.
        let status =
            unsafe { post_signal(row.0.as_mut_ptr(), shared.as_ptr(), next, tag, handle, !tag) };
        if handle > u64::from(u32::MAX) {
            assert_eq!(status, 1);
            assert_eq!(row.0, before);
            assert_eq!(shared.load(Ordering::Acquire), *self.tail);
            return false;
        }
        assert_eq!(status, 0);
        assert_eq!(shared.load(Ordering::Acquire), next);
        *self.tail = next;
        true
    }
}

impl Service<'_> {
    fn ready(&self) -> bool {
        let h = &self.queue.h;
        let used = h.sq_tail.load(Ordering::Acquire).wrapping_sub(self.head);
        assert!(used <= h.entries);
        // SAFETY: cq_head is a disjoint aligned atomic. Only the client writes it.
        let space = unsafe { cq_space(h.cq_head.as_ptr(), self.tail, h.entries) };
        assert!(space <= 2 * h.entries);
        used != 0 && space != 0
    }

    fn arm(&self) -> bool {
        self.queue
            .h
            .flags
            .fetch_or(ring::NEED_WAKEUP, Ordering::SeqCst);
        fence(Ordering::SeqCst);
        if self.ready() {
            self.disarm();
            false
        } else {
            true
        }
    }

    fn disarm(&self) {
        self.queue
            .h
            .flags
            .fetch_and(!ring::NEED_WAKEUP, Ordering::Release);
    }

    fn step(&mut self) -> bool {
        if !self.ready() {
            return false;
        }
        let index = self.queue.sq_index(self.head);
        let words = self.queue.sq[index].lock().unwrap().0;
        let sqe = ring::Sqe::from_words(&words).expect("initialized SQE");
        let tag = sqe.user_data;
        assert_eq!(
            sqe,
            ring::Sqe {
                op: sys::NOTIFY_SIGNAL.try_into().unwrap(),
                user_data: tag,
                args: [tag + 1, !tag, 0, 0, 0, 0],
                ..Default::default()
            }
        );
        let result = completion(tag).to_words();
        let next = self.tail.wrapping_add(1);
        let index = self.queue.cq_index(self.tail);
        let mut row = self.queue.cq[index].lock().unwrap();
        // SAFETY: a free CQ row is reserved by the sole writer under its guard.
        // The aligned tail and initialized four-word snapshot are separate objects.
        let status = unsafe {
            post_completion(
                row.0.as_mut_ptr(),
                self.queue.h.cq_tail.as_ptr(),
                next,
                result.as_ptr(),
            )
        };
        assert_eq!(status, 0);
        assert_eq!(self.queue.h.cq_tail.load(Ordering::Acquire), next);
        self.tail = next;
        self.head = self.head.wrapping_add(1);
        self.queue.h.sq_head.store(self.head, Ordering::Release);
        true
    }
}

// Synthetic acknowledgements. No handle or NOTIFY operation is submitted to a kernel.
fn completion(tag: u64) -> ring::Cqe {
    ring::Cqe {
        user_data: tag,
        values: [tag + 1, !tag],
        ..Default::default()
    }
}

fn boundaries(n: u32) {
    let start = 0u32.wrapping_sub(n);
    let mut queue = Queue::new(n, start);
    let (mut client, mut service) = queue.split();
    assert!(client.pop().is_none());
    {
        let reserved = client.reserve().unwrap();
        assert!(!service.step()); // stopped before publication
        assert!(!reserved.post(0, 1 << 32)); // cancellation after two fields
    }
    assert_eq!(client.tail, start);
    assert!(!service.step());
    // Simulate a producer dropping its reservation without calling AID.
    {
        let _unpublished = client.reserve().unwrap();
    }
    assert_eq!(client.tail, start);
    assert!(!service.step());

    // SQ full, then two batches in CQ, then a third batch blocked by a full CQ.
    let mut tag = 0u64;
    for batch in 0..3 {
        for _ in 0..n {
            assert!(client.reserve().unwrap().post(tag, tag + 1));
            tag += 1;
        }
        assert!(client.reserve().is_none());
        if batch < 2 {
            for _ in 0..n {
                assert!(service.step());
            }
        }
        assert!(!service.step());
    }
    assert!(service.arm());
    assert_eq!(client.pop(), Some(completion(0)));
    assert!(client.needs_kick());
    service.disarm();
    assert!(service.step());
    for id in 1..n {
        assert_eq!(client.pop(), Some(completion(id.into())));
        assert!(service.step());
    }
    for id in n..3 * n {
        assert_eq!(client.pop(), Some(completion(id.into())));
    }
    assert!(client.pop().is_none());
    // A publish between the first empty observation and raising NEED_WAKEUP
    // must be seen by the second check even when the client saw a clear flag.
    assert!(!service.ready());
    assert!(client.reserve().unwrap().post(tag, tag + 1));
    assert!(!client.needs_kick());
    assert!(!service.arm());
    assert!(service.step());
    assert_eq!(client.pop(), Some(completion(tag)));
    queue.drained(start.wrapping_add(3 * n + 1));
}

fn threaded(n: u32, count: u32) {
    let start = 0u32.wrapping_sub(count / 2);
    let mut queue = Queue::new(n, start);
    let (mut client, mut service) = queue.split();
    let (wake, receive) = sync_channel(1);
    let (armed, begin) = sync_channel(0);
    let wait = Duration::from_secs(5);
    thread::scope(|scope| {
        let worker = scope.spawn(move || {
            let mut done = 0;
            let mut initial = true;
            while done < count {
                if service.step() {
                    done += 1;
                } else if service.arm() {
                    if initial {
                        armed.send(()).unwrap();
                        initial = false;
                    }
                    receive.recv_timeout(wait).expect("missed wakeup");
                    service.disarm();
                }
            }
        });
        begin.recv_timeout(wait).expect("consumer did not arm");
        let mut submitted = 0;
        let mut completed = 0;
        let deadline = Instant::now() + Duration::from_secs(30);
        let mut signalled = false;
        while completed < count {
            let mut changed = false;
            if submitted < count
                && let Some(reserved) = client.reserve()
            {
                let tag = u64::from(submitted);
                assert!(reserved.post(tag, tag + 1));
                submitted += 1;
                changed = true;
            }
            if let Some(result) = client.pop() {
                assert!(completed < submitted);
                assert_eq!(result, completion(completed.into()));
                completed += 1;
                changed = true;
            }
            if changed && client.needs_kick() {
                match wake.try_send(()) {
                    Ok(()) => signalled = true,
                    Err(TrySendError::Full(())) => {} // wakeup already queued
                    Err(TrySendError::Disconnected(())) => assert_eq!(submitted, count),
                }
            }
            if !changed {
                assert!(Instant::now() < deadline, "stalled queue");
                thread::yield_now();
            }
        }
        worker.join().unwrap();
        assert!(signalled);
        assert!(client.pop().is_none());
        assert_eq!((submitted, completed), (count, count));
    });
    queue.drained(start.wrapping_add(count));
}

fn main() {
    for power in 0..=8 {
        boundaries(1 << power);
    }
    println!("PASS SQ/CQ: 9 capacities, cancellation, wrap, backpressure, wakeup recheck");
    for n in [1, 8, 256] {
        threaded(n, 10000);
    }
    println!("PASS SQ/CQ: 30000 ordered round trips, capacities 1/8/256, two threads");
}
