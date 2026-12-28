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
    if entries.is_power_of_two() && entries <= u64::from(ring::ENTRIES_MAX) {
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
