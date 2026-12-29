//! Exercise the actual EL0 adapter, including its rollback paths, with a
//! deterministic notification table. Queue entries and handles are separate.
use std::cell::RefCell;
use std::collections::{BTreeMap, VecDeque};

#[path = "../verification/core/one_shot.rs"]
mod one_shot;
use one_shot::Prepared;

type Check<T = ()> = Result<T, &'static str>;

fn ensure(ok: bool, message: &'static str) -> Check {
    if ok { Ok(()) } else { Err(message) }
}

#[derive(Default)]
struct Kernel {
    next: u64,
    caps: BTreeMap<u64, (u64, bool)>, // object, signal-only
    bits: BTreeMap<u64, u64>,
    waits: Vec<(u64, u64, u64)>, // ring, tag, object
    cq: VecDeque<(u64, [u64; 4])>,
    fail_create: bool,
    fail_dup: bool,
}

thread_local! { static STATE:RefCell<Kernel> = RefCell::default(); }

fn kernel<R>(f: impl FnOnce(&mut Kernel) -> R) -> R {
    STATE.with_borrow_mut(f)
}

#[derive(Default)]
struct Client {
    handle: u64,
    sq: VecDeque<(u64, u64)>,
    full: bool,
    submitted: usize,
    consumed: usize,
}

impl Client {
    const CANCELLED: u64 = (-11_i32) as u32 as u64;

    fn start() -> Self {
        kernel(|k| *k = Kernel::default());
        Self {
            handle: 41,
            ..Self::default()
        }
    }

    fn new_notification() -> Check<u64> {
        kernel(|k| {
            ensure(!k.fail_create, "quota")?;
            k.next += 1;
            k.caps.insert(k.next, (k.next, false));
            k.bits.insert(k.next, 0);
            Ok(k.next)
        })
    }

    fn signal_only(id: u64) -> Check<u64> {
        kernel(|k| {
            ensure(!k.fail_dup, "dup")?;
            let &(object, false) = k.caps.get(&id).ok_or("receiver")? else {
                return Err("no duplicate right");
            };
            k.next += 1;
            k.caps.insert(k.next, (object, true));
            Ok(k.next)
        })
    }

    fn close_notification(id: u64) -> Check {
        kernel(|k| {
            let (object, _) = k.caps.remove(&id).expect("double close");
            if !k.caps.values().any(|&(other, _)| object == other) {
                k.bits.remove(&object).expect("unknown object");
            }
        });
        Ok(())
    }

    fn offer_tag(&mut self, tag: u64, id: u64, mask: u64, mode: u32) -> Check<u32> {
        assert_eq!((mask, mode), (0, 1));
        if self.full {
            return Ok(3);
        }
        let object = kernel(|k| match k.caps.get(&id) {
            Some((object, false)) => Ok(*object),
            _ => Err("no WAIT right"),
        })?;
        self.sq.push_back((tag, object));
        self.submitted += 1;
        Ok(0)
    }

    fn enter(&mut self) {
        while let Some((tag, object)) = self.sq.pop_front() {
            kernel(|k| {
                let bits = std::mem::take(k.bits.get_mut(&object).unwrap());
                if bits != 0 {
                    k.cq.push_back((self.handle, [tag, 0, bits, 0]));
                } else {
                    k.waits.push((self.handle, tag, object));
                }
            });
        }
    }

    fn send_signal(handle: u64, mask: u64) -> Check {
        kernel(|k| {
            let &(obj, true) = k.caps.get(&handle).ok_or("bad signal")? else {
                return Err("wrong sender");
            };
            ensure(mask != 0, "empty")?;
            let bits = k.bits.get_mut(&obj).unwrap();
            *bits |= mask;
            if let Some(i) = k.waits.iter().position(|&(_, _, id)| id == obj) {
                let (ring, tag, _) = k.waits.remove(i);
                k.cq.push_back((ring, [tag, 0, std::mem::take(bits), 0]));
            }
            Ok(())
        })
    }

    fn cancel_wait(&self, tag: u64) -> Check<u64> {
        kernel(|k| {
            let mut count = 0;
            k.waits.retain(|&(ring, t, _)| {
                if (ring, t) == (self.handle, tag) {
                    k.cq.push_back((ring, [t, Self::CANCELLED, 0, 0]));
                    count += 1;
                    false
                } else {
                    true
                }
            });
            Ok(count)
        })
    }

    fn inspect(&mut self, row: [u64; 4], mismatch: u32) -> Check {
        assert_eq!(mismatch, 0);
        kernel(|k| {
            ensure(k.cq.front() == Some(&(self.handle, row)), "retain")?;
            k.cq.pop_front();
            self.consumed += 1;
            Ok(())
        })
    }
}

fn clean() {
    kernel(|k| {
        assert!(k.bits.is_empty() && k.caps.is_empty());
        assert!(k.cq.is_empty() && k.waits.is_empty());
    })
}

#[test]
fn same_row_and_mask_out_of_order_late_reply() {
    for timing in 0..4 {
        let mut q = Client::start();
        let (mut original, old) = Prepared::allocate()
            .unwrap()
            .submit(&mut q, 1 << 32)
            .unwrap();
        let (mut middle, m) = Prepared::allocate()
            .unwrap()
            .submit(&mut q, (1 << 32) | 1)
            .unwrap();
        q.enter();
        assert_eq!(original.cancel(&q), Ok(1));
        assert_eq!(original.cancel(&q), Ok(0));
        original.acknowledge(&mut q, 0).unwrap();
        assert!(original.cancel(&q).is_err());
        assert!(original.acknowledge(&mut q, 0).is_err());
        let mut old = Some(old);
        if timing == 0 {
            old.take().unwrap().send(1).unwrap();
        }
        let (mut current, new) = Prepared::allocate()
            .unwrap()
            .submit(&mut q, 2 << 32)
            .unwrap();
        if timing == 1 {
            old.take().unwrap().send(1).unwrap();
        }
        q.enter();
        if timing == 2 {
            old.take().unwrap().send(1).unwrap();
        }
        if timing == 3 {
            old.take().unwrap().close().unwrap();
        }
        assert_eq!(current.acknowledge(&mut q, 1), Err("retain"));
        assert_eq!(q.consumed, 1);
        new.send(1).unwrap();
        current.acknowledge(&mut q, 1).unwrap();
        m.send(1).unwrap();
        middle.acknowledge(&mut q, 1).unwrap();
        assert_eq!((q.submitted, q.consumed), (3, 3));
        clean();
    }
}

#[test]
fn delivery_wins_or_cancel_is_too_early() {
    let mut q = Client::start();
    let (mut wait, peer) = Prepared::allocate()
        .unwrap()
        .submit(&mut q, u64::MAX)
        .unwrap();
    assert_eq!(wait.tag(), u64::MAX);
    assert_eq!(wait.cancel(&q), Ok(0));
    assert!(wait.acknowledge(&mut q, 0).is_err());
    peer.send(7).unwrap();
    q.enter();
    assert_eq!(wait.cancel(&q), Ok(0));
    assert!(wait.acknowledge(&mut q, 8).is_err());
    assert_eq!(q.consumed, 0);
    wait.acknowledge(&mut q, 7).unwrap();
    clean();
}

#[test]
fn foreign_ring_and_corrupt_cancelled_cqe_cannot_retire_the_wait() {
    let mut q = Client::start();
    let mut other = Client {
        handle: 42,
        ..Client::default()
    };
    let (mut wait, peer) = Prepared::allocate().unwrap().submit(&mut q, 9).unwrap();
    q.enter();
    assert!(wait.cancel(&other).is_err());
    assert_eq!(wait.cancel(&q), Ok(1));
    assert!(wait.acknowledge(&mut other, 0).is_err());
    for i in 0..4 {
        kernel(|k| k.cq[0].1[i] ^= 1_u64 << 63);
        assert!(wait.acknowledge(&mut q, 0).is_err());
        assert_eq!(kernel(|k| k.caps.len()), 2);
        kernel(|k| k.cq[0].1[i] ^= 1_u64 << 63);
    }
    assert_eq!(q.consumed, 0);
    wait.acknowledge(&mut q, 0).unwrap();
    assert_eq!(kernel(|k| k.caps.len()), 1);
    peer.send(1).unwrap();
    clean();
}

#[test]
fn quota_dup_and_full_queue_fail_before_publication() {
    let mut q = Client::start();
    kernel(|k| k.fail_create = true);
    assert!(Prepared::allocate().is_err());
    clean();
    kernel(|k| {
        k.fail_create = false;
        k.fail_dup = true;
    });
    assert!(Prepared::allocate().is_err());
    clean();
    kernel(|k| k.fail_dup = false);
    q.full = true;
    assert!(Prepared::allocate().unwrap().submit(&mut q, 7).is_err());
    assert_eq!(q.submitted, 0);
    clean();
}

#[test]
fn expired_senders_cannot_be_rebound_as_waiters() {
    let mut q = Client::start();
    let (mut first, peer) = Prepared::allocate().unwrap().submit(&mut q, 1).unwrap();
    q.enter();
    first.cancel(&q).unwrap();
    first.acknowledge(&mut q, 0).unwrap();
    assert_eq!(q.offer_tag(2, peer.handle(), 0, 1), Err("no WAIT right"));
    assert!(Client::signal_only(peer.handle()).is_err());
    kernel(|k| k.fail_create = true);
    assert!(Prepared::allocate().is_err());
    assert_eq!(q.submitted, 1);
    peer.send(1).unwrap();
    clean();
}

#[test]
fn burst_of_old_signals_stays_on_retired_objects() {
    let mut q = Client::start();
    let mut delayed = Vec::new();
    for generation in 1..=16 {
        let (mut old, peer) = Prepared::allocate()
            .unwrap()
            .submit(&mut q, generation << 32)
            .unwrap();
        q.enter();
        assert_eq!(old.cancel(&q), Ok(1));
        old.acknowledge(&mut q, 0).unwrap();
        delayed.push(peer);
    }
    let (mut current, sender) = Prepared::allocate()
        .unwrap()
        .submit(&mut q, 17 << 32)
        .unwrap();
    q.enter();
    for stale in delayed.into_iter().rev() {
        stale.send(1).unwrap();
        assert!(kernel(|k| k.cq.is_empty()));
    }
    sender.send(1).unwrap();
    current.acknowledge(&mut q, 1).unwrap();
    clean();
}

#[test]
fn matching_two_requests_requires_teardown() {
    let mut q = Client::start();
    let (mut first, old) = Prepared::allocate().unwrap().submit(&mut q, 7).unwrap();
    let (other, second) = Prepared::allocate().unwrap().submit(&mut q, 7).unwrap();
    q.enter();
    assert_eq!(first.cancel(&q), Err("non-unique cancellation"));
    assert!(first.cancel(&q).is_err());
    assert!(first.acknowledge(&mut q, 1).is_err());
    assert_eq!(q.consumed, 0);
    kernel(|k| {
        assert_eq!(k.cq.len(), 2);
        k.cq.clear(); // teardown without acknowledging either ambiguous completion
    });
    drop((first, other, old, second));
    clean();
}
