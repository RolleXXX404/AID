//! Optional single-connection adapter for the verified Lumen stream.
//! Keep each ticket at its original completion callback. A bare response
//! byte from an untrusted, uncorrelated transport cannot identify a request.

use core::marker::PhantomData;

mod raw {
    include!("stream.rs");
}

pub struct NeedFull;
pub struct Synced;
pub struct Sending;
pub struct Waiting;
pub struct Broken;

// Invariant lifetime, freshly chosen for each call of with_stream.
// No ticket, session, or callback can escape into another stream.
type Brand<'id> = PhantomData<fn(&'id ()) -> &'id ()>;

#[must_use]
pub struct Session<'id, Phase> {
    state: raw::Aid_Stream,
    brand: Brand<'id>,
    phase: PhantomData<Phase>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Request {
    Rectangle,
    Present,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Ticket<'id> {
    brand: Brand<'id>,
    epoch: u64,
    frame: u64,
    position: u64,
    request: Request,
}

impl Ticket<'_> {
    pub fn request(&self) -> Request {
        self.request
    }
}

#[must_use]
pub enum Reply<'id> {
    Stale(Session<'id, Waiting>),
    Next(Session<'id, Sending>),
    Shown(Session<'id, Synced>),
    Failed(Session<'id, Broken>),
}

pub fn with_stream<R>(
    epoch: u64,
    action: impl for<'id> FnOnce(Session<'id, NeedFull>) -> R,
) -> Option<R> {
    let mut state = raw::Aid_Stream {
        epoch: 0,
        phase: 0,
        last: 0,
        frame: 0,
        left: 0,
        waiting: 0,
        sent: 0,
    };
    // SAFETY: the generated record is fully initialized, aligned and
    // exclusively borrowed. No AID procedure retains the pointer.
    let ok = unsafe { raw::connect_stream(&mut state, epoch) };
    (ok == 1).then(|| {
        action(Session {
            state,
            brand: PhantomData,
            phase: PhantomData,
        })
    })
}

impl<'id, Phase> Session<'id, Phase> {
    fn into_phase<P>(self) -> Session<'id, P> {
        Session {
            state: self.state,
            brand: self.brand,
            phase: PhantomData,
        }
    }

    fn begin(
        mut self,
        frame: u64,
        commands: u64,
        coverage: u64,
    ) -> Result<Session<'id, Sending>, Self> {
        // SAFETY: as for connect_stream, self is moved into this call.
        if unsafe { raw::begin_frame(&mut self.state, frame, commands, coverage) } == 1 {
            Ok(self.into_phase())
        } else {
            Err(self)
        }
    }

    pub fn last_shown(&self) -> u64 {
        self.state.last
    }
}

impl<'id> Session<'id, NeedFull> {
    pub fn begin_full(
        self,
        frame: u64,
        commands: u64,
        coverage: u64,
    ) -> Result<Session<'id, Sending>, Self> {
        self.begin(frame, commands, coverage)
    }
}

impl<'id> Session<'id, Synced> {
    pub fn begin_delta(
        self,
        frame: u64,
        commands: u64,
        coverage: u64,
    ) -> Result<Session<'id, Sending>, Self> {
        self.begin(frame, commands, coverage)
    }
}

impl<'id> Session<'id, Sending> {
    pub fn request_next(mut self) -> Option<(Session<'id, Waiting>, Ticket<'id>)> {
        // SAFETY: access to the private record remains exclusive.
        let code = unsafe { raw::request_next(&mut self.state) };
        let request = match code {
            1 => Request::Rectangle,
            2 => Request::Present,
            _ => return None,
        };
        let ticket = Ticket {
            brand: self.brand,
            epoch: self.state.epoch,
            frame: self.state.frame,
            position: self.state.sent,
            request,
        };
        Some((self.into_phase(), ticket))
    }
}

impl<'id> Session<'id, Waiting> {
    pub fn answer(mut self, ticket: Ticket<'id>, status: u64) -> Reply<'id> {
        // Reject duplicates before passing an unnumbered byte to the ABI.
        let operation = match ticket.request {
            Request::Rectangle => 1,
            Request::Present => 2,
        };
        if (ticket.epoch, ticket.frame, ticket.position, operation)
            != (
                self.state.epoch,
                self.state.frame,
                self.state.sent,
                self.state.waiting,
            )
        {
            return Reply::Stale(self);
        }
        // SAFETY: as for request_next. All status words are valid inputs.
        let result = unsafe { raw::answer(&mut self.state, ticket.epoch, status) };
        match result {
            raw::Aid_Answer::Continue => Reply::Next(self.into_phase()),
            raw::Aid_Answer::Shown => Reply::Shown(self.into_phase()),
            raw::Aid_Answer::Ignored => Reply::Stale(self),
            _ => Reply::Failed(self.into_phase()),
        }
    }

    pub fn lost(mut self) -> Option<Session<'id, Broken>> {
        let epoch = self.state.epoch;
        // SAFETY: status zero reports a lost reply on this exact connection.
        let result = unsafe { raw::answer(&mut self.state, epoch, 0) };
        (result == raw::Aid_Answer::Broken).then(|| self.into_phase())
    }
}

impl<'id> Session<'id, Broken> {
    /// The caller must independently retire the old device and transport.
    pub fn reconnect(mut self, fresh_epoch: u64) -> Result<Session<'id, NeedFull>, Self> {
        // SAFETY: the old state is owned and remains initialized.
        if unsafe { raw::connect_stream(&mut self.state, fresh_epoch) } == 1 {
            Ok(self.into_phase())
        } else {
            Err(self)
        }
    }
}
