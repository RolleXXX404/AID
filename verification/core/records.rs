//! Run the generated AID interface, including transparent status values.
use std::mem::{align_of, offset_of, size_of};
use std::sync::atomic::{AtomicU32, Ordering};

include!("dispatch.rs");
include!("forward.rs");
include!("relay.rs");
include!("bounds.rs");
include!("fanout.rs");

fn check_fanout() -> usize {
    let mut cases = 0;
    for flags in [0, 255, 256, u32::MAX] {
        for kind in [Aid_Priority::Normal, Aid_Priority::Urgent] {
            for expected in [77, 78] {
                let src = Aid_Inbound {
                    tag: 77,
                    flags,
                    kind,
                };
                let mut dst = Aid_Delivery {
                    tag: 1,
                    lane: 2,
                    flags: 3,
                };
                let mut log = Aid_Audit {
                    tag: 4,
                    lane: 5,
                    kind: Aid_Priority::Urgent,
                };
                let head = AtomicU32::new(u32::MAX);
                let sent = AtomicU32::new(8);
                let logged = AtomicU32::new(16);
                // SAFETY: all three rows and counters are live, distinct and
                // aligned. The inputs have valid representations throughout.
                let code = unsafe {
                    fanout(
                        &src,
                        head.as_ptr(),
                        0,
                        &mut dst,
                        sent.as_ptr(),
                        9,
                        &mut log,
                        logged.as_ptr(),
                        17,
                        expected,
                    )
                };
                let cursors = [sent, logged, head].map(|x| x.load(Ordering::Acquire));
                if expected != src.tag || flags > 255 {
                    assert_eq!(
                        code,
                        if expected != src.tag {
                            Aid_FanoutResult::WrongTag
                        } else {
                            Aid_FanoutResult::UnsupportedFlags
                        }
                    );
                    assert_eq!(cursors, [8, 16, u32::MAX]);
                    assert_eq!((dst.tag, dst.lane, dst.flags), (1, 2, 3));
                    assert_eq!((log.tag, log.lane, log.kind), (4, 5, Aid_Priority::Urgent));
                } else {
                    assert_eq!(code, Aid_FanoutResult::Ok);
                    assert_eq!(cursors, [9, 17, 0]);
                    let lane = if kind == Aid_Priority::Urgent { 4 } else { 2 };
                    assert_eq!((dst.tag, dst.lane, dst.flags), (77, lane, flags));
                    assert_eq!((log.tag, log.lane, log.kind), (77, lane, kind));
                }
                cases += 1;
            }
        }
    }
    cases
}

fn main() {
    assert_eq!(Aid_Kind::from_code(17), Some(Aid_Kind::Notice));
    assert_eq!(Aid_Kind::from_code(u32::MAX), None);
    assert_eq!(Aid_Relay::from_code(3), None);
    assert_eq!(Aid_const_LIMIT, 4096);
    for x in [0, 1, 4095, 4096, 4097, u32::MAX] {
        // SAFETY: integer-only ABI with a total function over u32.
        assert_eq!(unsafe { clamp(x) }, x.min(4096));
    }
    let mut relays = 0;
    for value in [0, 1, u64::MAX - 1, u64::MAX] {
        for expected in [17, 18] {
            let input = Aid_Event {
                tag: 17,
                count: value,
            };
            let mut output = Aid_Event { tag: 41, count: 99 };
            let head = AtomicU32::new(u32::MAX);
            let tail = AtomicU32::new(8);
            // SAFETY: stable input, exclusive output and separate aligned cursors.
            let result = unsafe {
                relay(
                    &input,
                    head.as_ptr(),
                    0,
                    &mut output,
                    tail.as_ptr(),
                    9,
                    expected,
                )
            };
            let status = if expected != input.tag {
                Aid_Relay::Stale
            } else if value == u64::MAX {
                Aid_Relay::Overflow
            } else {
                Aid_Relay::Ok
            };
            assert!(result.is_valid());
            assert_eq!(result, status);
            let cursors = (head.load(Ordering::Acquire), tail.load(Ordering::Acquire));
            if result == Aid_Relay::Ok {
                assert_eq!((output.tag, output.count), (expected, value + 1));
                assert_eq!(cursors, (0, 9));
            } else {
                assert_eq!((output.tag, output.count), (41, 99));
                assert_eq!(cursors, (u32::MAX, 8));
            }
            relays += 1;
        }
    }
    assert_eq!((size_of::<Aid_Output>(), align_of::<Aid_Output>()), (32, 8));
    assert_eq!(offset_of!(Aid_Output, tag), 8);
    assert_eq!(offset_of!(Aid_Output, value), 24);
    let mut count = 0;
    for kind in [Aid_Kind::Data, Aid_Kind::Notice] {
        for value in [0, 1, u64::MAX - 1, u64::MAX] {
            for expected in [17, 18] {
                let input = Aid_Input { tag: 17, value };
                let mut output = Aid_Output {
                    tag: 0,
                    kind: Aid_Kind::Data,
                    flags: 99,
                    value: 0,
                };
                let head = AtomicU32::new(u32::MAX);
                let tail = AtomicU32::new(8);
                // SAFETY: disjoint, aligned, live objects. This test is the sole
                // owner of both endpoints and their counters for the entire call.
                let code = unsafe {
                    dispatch(
                        &input,
                        head.as_ptr(),
                        0,
                        &mut output,
                        tail.as_ptr(),
                        9,
                        expected,
                        kind,
                    )
                };
                let status = if expected != input.tag {
                    Aid_Status::WrongTag
                } else if value == u64::MAX {
                    Aid_Status::Overflow
                } else {
                    Aid_Status::Ok
                };
                assert_eq!(code, status);
                if code == Aid_Status::Ok {
                    assert_eq!(output.tag, input.tag);
                    assert_eq!(output.kind, kind);
                    assert_eq!(
                        output.flags,
                        if kind == Aid_Kind::Data {
                            0
                        } else {
                            Aid_const_FLAG
                        }
                    );
                    assert_eq!(output.value, value + 1);
                    assert_eq!(head.load(Ordering::Acquire), 0);
                    assert_eq!(tail.load(Ordering::Acquire), 9);
                } else {
                    assert_eq!((output.tag, output.flags, output.value), (0, 99, 0));
                    assert_eq!(head.load(Ordering::Acquire), u32::MAX);
                    assert_eq!(tail.load(Ordering::Acquire), 8);
                }
                count += 1;
            }
        }
    }
    let triples = check_fanout();
    println!("PASS Rust FFI: {count} dispatch, {relays} relay, 6 clamp, {triples} fanout");
}
