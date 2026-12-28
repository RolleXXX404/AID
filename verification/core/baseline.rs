//! Rust comparison fixtures. The single-threaded C harness provides valid,
//! disjoint objects for the entire call, including an exclusive output row.
#![no_std]
use aid_abi::{ipc::MsgInfo, ring, sys};
use core::sync::atomic::{AtomicU32, Ordering};

#[unsafe(no_mangle)]
pub extern "C" fn ipc_extra(x8: u64) -> u64 {
    match MsgInfo::decode_extended(x8) {
        Some((_, extra)) => u64::from(extra),
        None => u64::MAX,
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn ring_bytes(entries: u64) -> u64 {
    let max = u64::from(ring::ENTRIES_MAX);
    let valid = if cfg!(matched_mask) {
        (entries.wrapping_sub(1) & (entries | !(max - 1))) == 0
    } else {
        entries.is_power_of_two() && entries <= max
    };
    if valid {
        ring::bytes(entries as u32) as u64
    } else {
        0
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn byte_count(count: u64, stride: u64) -> u64 {
    count.checked_mul(stride).unwrap_or(0)
}

#[unsafe(no_mangle)]
pub extern "C" fn distance(tail: &AtomicU32, head: u32) -> u32 {
    tail.load(Ordering::Acquire).wrapping_sub(head)
}

#[unsafe(no_mangle)]
pub extern "C" fn peek(words: &[u64; 8], index: u64) -> u64 {
    words.get(index as usize).copied().unwrap_or(0)
}

#[unsafe(no_mangle)]
pub extern "C" fn post_signal(
    row: &mut [u64; 8],
    tail: &AtomicU32,
    next: u32,
    tag: u64,
    handle: u64,
    mask: u64,
) -> u32 {
    if handle > u64::from(u32::MAX) {
        return 1;
    }
    *row = ring::Sqe {
        op: sys::NOTIFY_SIGNAL as u16,
        user_data: tag,
        args: [handle, mask, 0, 0, 0, 0],
        ..Default::default()
    }
    .to_words();
    tail.store(next, Ordering::Release);
    0
}

#[inline(always)]
fn valid(n: u32) -> bool {
    if cfg!(matched_mask) {
        (n.wrapping_sub(1) & (n | !(ring::ENTRIES_MAX - 1))) == 0
    } else {
        n.is_power_of_two() && n <= ring::ENTRIES_MAX
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn sq_space(head: &AtomicU32, tail: u32, n: u32) -> u32 {
    if !valid(n) {
        return 0;
    }
    n.saturating_sub(tail.wrapping_sub(head.load(Ordering::Acquire)))
}

#[unsafe(no_mangle)]
pub extern "C" fn cq_space(head: &AtomicU32, tail: u32, n: u32) -> u32 {
    if !valid(n) {
        return 0;
    }
    (2 * n).saturating_sub(tail.wrapping_sub(head.load(Ordering::Acquire)))
}

#[unsafe(no_mangle)]
pub extern "C" fn sq_offset(ticket: u32, n: u32) -> u32 {
    if !valid(n) {
        return 0;
    }
    ring::sq_offset(ticket & (n - 1)) as u32
}

#[unsafe(no_mangle)]
pub extern "C" fn cq_offset(ticket: u32, n: u32) -> u32 {
    if !valid(n) {
        return 0;
    }
    ring::cq_offset(n, ticket & (2 * n - 1)) as u32
}

#[unsafe(no_mangle)]
pub extern "C" fn need_wakeup(flags: &AtomicU32) -> u32 {
    flags.load(Ordering::Acquire) & ring::NEED_WAKEUP
}

#[unsafe(no_mangle)]
pub extern "C" fn post_completion(
    row: &mut [u64; 4],
    tail: &AtomicU32,
    next: u32,
    words: &[u64; 4],
) -> u32 {
    *row = *words;
    tail.store(next, Ordering::Release);
    0
}

#[unsafe(no_mangle)]
pub extern "C" fn post_notify(
    row: &mut [u64; 8],
    tail: &AtomicU32,
    next: u32,
    tag: u64,
    handle: u64,
    mask: u64,
    mode: u32,
) -> u32 {
    if handle > u64::from(u32::MAX) {
        return 1;
    }
    let (op, value) = match mode {
        0 => (sys::NOTIFY_SIGNAL, mask),
        1 => (sys::NOTIFY_WAIT, 0),
        _ => return 2,
    };
    *row = ring::Sqe {
        op: op as u16,
        user_data: tag,
        args: [handle, value, 0, 0, 0, 0],
        ..Default::default()
    }
    .to_words();
    tail.store(next, Ordering::Release);
    0
}

#[unsafe(no_mangle)]
pub extern "C" fn accept_cqe(
    row: &[u64; 4],
    head: &AtomicU32,
    next: u32,
    tag: u64,
    status_flags: u64,
    v0: u64,
    v1: u64,
) -> u32 {
    for (i, expected) in [tag, status_flags, v0, v1].into_iter().enumerate() {
        // SAFETY: the C11 fixture provides a stable, initialized row of four
        // words. Match the ordered volatile reads in the AID receipt contract.
        if unsafe { core::ptr::read_volatile(&row[i]) } != expected {
            return (i + 1) as u32;
        }
    }
    head.store(next, Ordering::Release);
    0
}

#[cfg(access_paths)]
mod access {
    use super::{AtomicU32, Ordering, ring, valid};

    #[unsafe(no_mangle)]
    pub extern "C" fn sq_write_offset(head: &AtomicU32, ticket: u32, n: u32) -> u32 {
        if !valid(n) || ticket.wrapping_sub(head.load(Ordering::Acquire)) >= n {
            return 0;
        }
        ring::sq_offset(ticket & (n - 1)) as u32
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn cq_read_offset(tail: &AtomicU32, ticket: u32, n: u32) -> u32 {
        if !valid(n) {
            return 0;
        }
        let count = tail.load(Ordering::Acquire).wrapping_sub(ticket);
        if count == 0 {
            return 0;
        }
        if count > 2 * n {
            return 1;
        }
        ring::cq_offset(n, ticket & (2 * n - 1)) as u32
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn sq_write_offset__n_8(head: &AtomicU32, ticket: u32) -> u32 {
        sq_write_offset(head, ticket, 8)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn cq_read_offset__n_8(tail: &AtomicU32, ticket: u32) -> u32 {
        cq_read_offset(tail, ticket, 8)
    }
}
