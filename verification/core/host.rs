//! Compare freshly emitted AID objects with Rust from the pinned aid-core revision.
mod ipc;

use aid_abi::{ring, sys};
use std::sync::atomic::{AtomicU32, Ordering};

unsafe extern "C" {
    fn ring_bytes(entries: u64) -> u64;
    fn post_signal(
        row: *mut u64,
        tail: *mut u32,
        next: u32,
        tag: u64,
        handle: u64,
        mask: u64,
    ) -> u32;
}

#[repr(align(64))]
struct Rows([[u64; ring::SQE_WORDS]; 3]);

fn compare_ring() {
    let edges = [
        0,
        1,
        2,
        3,
        7,
        8,
        9,
        255,
        256,
        257,
        0xffff_fffe,
        0xffff_ffff,
        1 << 32,
        (1 << 32) + 1,
        u64::MAX / 2,
        1 << 63,
        u64::MAX - 1,
        u64::MAX,
    ];
    let mut sizes = 0;
    for n in (0..=512).chain(edges) {
        // RING_CREATE validates the capacity before ring::bytes is called.
        let expected = if n.is_power_of_two() && n <= u64::from(ring::ENTRIES_MAX) {
            ring::bytes(n as u32) as u64
        } else {
            0
        };
        // SAFETY: a single by-value u64 in each direction.
        assert_eq!(unsafe { ring_bytes(n) }, expected, "entries={n}");
        sizes += 1;
    }

    let (mut published, mut cancelled) = (0, 0);
    for handle in edges {
        for mask in edges {
            let tag = !(handle ^ mask);
            let before = mask as u32;
            let next = before.wrapping_add(1);
            let tail = AtomicU32::new(before);
            let mut rows = Rows(std::array::from_fn(|r| {
                std::array::from_fn(|i| 0xabab_abab_0000_0000 + (r * ring::SQE_WORDS + i) as u64)
            }));
            let mut expected = rows.0;
            // SAFETY: exclusively owned aligned eight-word row and a separate
            // live, aligned atomic. Only the middle row has been reserved.
            let status = unsafe {
                post_signal(
                    rows.0[1].as_mut_ptr(),
                    tail.as_ptr(),
                    next,
                    tag,
                    handle,
                    mask,
                )
            };
            if u32::try_from(handle).is_ok() {
                let sqe = ring::Sqe {
                    op: sys::NOTIFY_SIGNAL.try_into().unwrap(),
                    user_data: tag,
                    args: [handle, mask, 0, 0, 0, 0],
                    ..Default::default()
                };
                expected[1] = sqe.to_words();
                assert_eq!((status, tail.load(Ordering::Acquire)), (0, next));
                published += 1;
            } else {
                assert_eq!((status, tail.load(Ordering::Acquire)), (1, before));
                cancelled += 1;
            }
            assert_eq!(rows.0, expected, "handle={handle:#x} mask={mask:#x}");
        }
    }
    assert_eq!((sizes, published, cancelled), (531, 216, 108));
    println!("PASS ring::bytes={sizes} Sqe::to_words={published} cancelled={cancelled}");
}

fn main() {
    match ipc::compare() {
        Ok(counts) => {
            assert_eq!(counts, ipc::EXPECTED);
            println!(
                "PASS MsgInfo::decode_extended: {} calls {counts:?}",
                counts.iter().sum::<u32>()
            );
        }
        Err((input, rust, aid)) => {
            eprintln!("IPC mismatch x8={input:#018x} Rust={rust:#018x} AID={aid:#018x}");
            std::process::exit(42);
        }
    }
    compare_ring();
}
