//! EL0 ownership of a cancellable NOTIFY_WAIT. A notification bit has no
//! request ID. Only the sender may outlive acknowledgement of this request.
//! In particular there is no constructor that adopts an existing handle.
use super::{Check, Client, ensure};

struct Capability(u64);

impl Capability {
    fn close(&mut self) -> Check {
        let handle = core::mem::take(&mut self.0);
        if handle != 0 {
            Client::close_notification(handle)?;
        }
        Ok(())
    }
}

impl Drop for Capability {
    fn drop(&mut self) {
        // Error paths also release unsubmitted/rejected requests. A caller
        // aborting a live operation must tear down its ring as well.
        let _ = self.close();
    }
}

#[must_use]
pub(super) struct Prepared {
    receiver: Capability,
    sender: Signal,
}

#[must_use]
pub(super) struct Signal {
    capability: Capability,
}

#[must_use]
pub(super) struct Pending {
    receiver: Capability,
    ring: u64,
    tag: u64,
    state: WaitState,
}

#[derive(Clone, Copy, PartialEq)]
enum WaitState {
    Waiting,
    Cancelled,
    Aborted,
}

impl Prepared {
    /// Explicit setup, before publishing any SQE. Keep an independent reference
    /// with SIGNAL rights only, even when both participants share a CSpace.
    pub(super) fn allocate() -> Check<Self> {
        let mut receiver = Capability(Client::new_notification()?);
        let side = match Client::signal_only(receiver.0) {
            Ok(id) => id,
            Err(why) => {
                receiver.close()?;
                return Err(why);
            }
        };
        Ok(Self {
            receiver,
            sender: Signal {
                capability: Capability(side),
            },
        })
    }

    /// The caller reserves a unique live user_data. On failure neither handle
    /// escapes, and no retry can fall back to a previously cancelled object.
    pub(super) fn submit(self, queue: &mut Client, tag: u64) -> Check<(Pending, Signal)> {
        ensure(
            queue.offer_tag(tag, self.receiver.0, 0, 1)? == 0,
            "one-shot SQ full",
        )?;
        Ok((
            Pending {
                receiver: self.receiver,
                ring: queue.handle,
                tag,
                state: WaitState::Waiting,
            },
            self.sender,
        ))
    }
}

impl Signal {
    /// If handed to a worker, keep the permit alive until it has stopped using
    /// this exact handle. The worker must never rediscover it via the SQ row.
    pub(super) fn handle(&self) -> u64 {
        self.capability.0
    }

    pub(super) fn send(self, mask: u64) -> Check {
        let sent = Client::send_signal(self.handle(), mask);
        self.close()?;
        sent
    }

    pub(super) fn close(mut self) -> Check {
        self.capability.close()
    }
}

impl Pending {
    pub(super) fn tag(&self) -> u64 {
        self.tag
    }

    fn check(&self, queue: &Client) -> Check {
        ensure(
            self.receiver.0 != 0 && self.ring == queue.handle && self.state != WaitState::Aborted,
            "closed, aborted or foreign WAIT",
        )
    }

    /// Zero removed can mean either an early CANCEL or that completion won.
    /// Keep a confirmed cancellation across retries. An unexpected count
    /// or syscall error requires teardown, never a guess about the next CQE.
    pub(super) fn cancel(&mut self, queue: &Client) -> Check<u64> {
        self.check(queue)?;
        let prior = core::mem::replace(&mut self.state, WaitState::Aborted);
        let removed = queue.cancel_wait(self.tag)?;
        self.state = match removed {
            0 => prior,
            1 if prior == WaitState::Waiting => WaitState::Cancelled,
            _ => return Err("non-unique cancellation"),
        };
        Ok(removed)
    }

    /// Keep ownership on mismatch. The only terminal transition is an exact
    /// four-word match and a confirmed CQ_HEAD release, followed by close.
    pub(super) fn acknowledge(&mut self, queue: &mut Client, mask: u64) -> Check {
        self.check(queue)?;
        let row = if self.state == WaitState::Cancelled {
            [self.tag, Client::CANCELLED, 0, 0]
        } else {
            ensure(mask != 0, "empty signal mask")?;
            [self.tag, 0, mask, 0]
        };
        queue.inspect(row, 0)?;
        self.receiver.close()
    }
}
