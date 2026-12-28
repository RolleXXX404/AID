//! Run the generated AID interface, including transparent status values.
use std::mem::{align_of, offset_of, size_of};
use std::sync::atomic::{AtomicU32, Ordering};

include!("dispatch.rs");
include!("forward.rs");

fn main() {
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
    println!("PASS Rust FFI: {count} dispatch paths");
}
