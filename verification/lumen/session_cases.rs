//! Exercise the public API without touching the private ledger.
mod session;
use session::{Reply, Request, Sending, Session, Synced, Ticket, Waiting, with_stream};

fn reject_old<'id>(
    s: Session<'id, Waiting>,
    old: Ticket<'id>,
    status: u64,
) -> Session<'id, Waiting> {
    let last = s.last_shown();
    let Reply::Stale(pending) = s.answer(old, status) else {
        panic!("stale answer changed phase")
    };
    assert_eq!(pending.last_shown(), last);
    pending
}

fn show<'id>(
    mut sending: Session<'id, Sending>,
    commands: u64,
    stale: Option<Ticket<'id>>,
) -> (Session<'id, Synced>, Ticket<'id>) {
    let mut previous = stale;
    for _ in 0..commands {
        let (mut pending, ticket) = sending.request_next().unwrap();
        assert_eq!(ticket.request(), Request::Rectangle);
        if let Some(old) = previous {
            pending = reject_old(pending, old, 1);
            pending = reject_old(pending, old, 0);
        }
        let Reply::Next(next) = pending.answer(ticket, 1) else {
            panic!("rectangle")
        };
        sending = next;
        previous = Some(ticket);
    }
    let (mut pending, ticket) = sending.request_next().unwrap();
    assert_eq!(ticket.request(), Request::Present);
    pending = reject_old(pending, previous.unwrap(), 1);
    let Reply::Shown(ready) = pending.answer(ticket, 1) else {
        panic!("present")
    };
    (ready, ticket)
}

fn main() {
    assert_eq!(with_stream(0, |_| 1), None);
    for commands in 1..=300 {
        with_stream(21, |first| {
            let first = first.begin_full(1, commands, 299).err().unwrap();
            let first = first.begin_full(1, 0, 300).err().unwrap();
            let first = first.begin_full(1, 301, 300).err().unwrap();
            let sending = first.begin_full(1, commands, 300).ok().unwrap();
            let (ready, old) = show(sending, commands, None);
            assert_eq!(ready.last_shown(), 1);
            let ready = ready.begin_delta(1, 1, 1).err().unwrap();
            let next = ready.begin_delta(2, 1, 1).ok().unwrap();
            let (ready, _) = show(next, 1, Some(old));
            assert_eq!(ready.last_shown(), 2);
        })
        .unwrap();
    }
    // Same command position in a new frame and in a new epoch.
    with_stream(1, |first| {
        let run = first.begin_full(1, 1, 300).ok().unwrap();
        let (s, old) = run.request_next().unwrap();
        let Reply::Next(run) = s.answer(old, 1) else {
            panic!()
        };
        let (ready, _) = show(run, 0, Some(old));
        let next = ready.begin_delta(2, 1, 1).ok().unwrap();
        let (pending, lost) = next.request_next().unwrap();
        let pending = reject_old(pending, old, 1);
        let broken = pending.lost().unwrap();
        assert_eq!(broken.last_shown(), 1);
        let broken = broken.reconnect(1).err().unwrap();
        let fresh = broken.reconnect(2).ok().unwrap();
        let fresh = fresh.begin_full(2, 1, 1).err().unwrap();
        let run = fresh.begin_full(2, 1, 300).ok().unwrap();
        let (ready, _) = show(run, 1, Some(lost));
        assert_eq!(ready.last_shown(), 2);
    })
    .unwrap();

    // The client must recover the same way whether a lost PRESENT reply
    // means the display changed or the command never reached the device.
    for displayed in [false, true] {
        with_stream(12, |first| {
            let run = first.begin_full(9, 1, 300).ok().unwrap();
            let (s, t) = run.request_next().unwrap();
            let Reply::Next(next) = s.answer(t, 1) else {
                panic!()
            };
            let (s, old_present) = next.request_next().unwrap();
            assert_eq!(old_present.request(), Request::Present);
            let remote_frame = if displayed { 9 } else { 0 };
            let broken = s.lost().unwrap();
            assert_eq!(broken.last_shown(), 0);
            assert_eq!(remote_frame == broken.last_shown(), !displayed);
            let fresh = broken.reconnect(13).ok().unwrap();
            let run = fresh.begin_full(9, 1, 300).ok().unwrap();
            let (s, t) = run.request_next().unwrap();
            let Reply::Next(next) = s.answer(t, 1) else {
                panic!()
            };
            let (s, new_present) = next.request_next().unwrap();
            let s = reject_old(s, old_present, 1);
            let Reply::Shown(ready) = s.answer(new_present, 1) else {
                panic!()
            };
            assert_eq!(ready.last_shown(), 9);
        })
        .unwrap();
    }

    // Inject loss or a malformed status at each position, including PRESENT.
    let mut failures = 0;
    for n in [1, 2, 4, 16, 300] {
        for cut in 0..=n {
            for bad in [None, Some(0), Some(2), Some(u64::MAX)] {
                with_stream(7, |first| {
                    let mut run = first.begin_full(19, n, 300).ok().unwrap();
                    for _ in 0..cut {
                        let (s, t) = run.request_next().unwrap();
                        let Reply::Next(next) = s.answer(t, 1) else {
                            panic!()
                        };
                        run = next;
                    }
                    let (s, t) = run.request_next().unwrap();
                    let broken = if let Some(value) = bad {
                        let Reply::Failed(b) = s.answer(t, value) else {
                            panic!("continued after failure")
                        };
                        b
                    } else {
                        s.lost().unwrap()
                    };
                    assert_eq!(broken.last_shown(), 0);
                    let fresh = broken.reconnect(8).ok().unwrap();
                    let fresh = fresh.begin_full(19, 1, 299).err().unwrap();
                    let run = fresh.begin_full(19, 1, 300).ok().unwrap();
                    let (ready, _) = show(run, 1, Some(t));
                    assert_eq!(ready.last_shown(), 19);
                    failures += 1;
                })
                .unwrap();
            }
        }
    }
    assert_eq!(failures, 1312);
    with_stream(u64::MAX, |fresh| {
        let run = fresh.begin_full(u64::MAX, 1, 300).ok().unwrap();
        let (pending, _) = run.request_next().unwrap();
        let broken = pending.lost().unwrap();
        let broken = broken.reconnect(0).err().unwrap();
        assert!(broken.reconnect(u64::MAX).is_err());
    })
    .unwrap();
    println!("PASS 300 full and delta pairs, 1312 losses or errors, stale tickets, epoch overflow");
}
