//! Shared by the native executable and the EL0 probe. No allocator or host I/O.
use aid_abi::ipc::MsgInfo;

const _: () = assert!(aid_abi::ABI_VERSION == 2);

unsafe extern "C" {
    fn ipc_extra(x8: u64) -> u64;
}

// Short, extended, malformed. Four choices for the bits outside the control field.
pub const EXPECTED: [u32; 3] = [30 * 4, 7680 * 4, 57826 * 4];

/// On the first mismatch return (input, Rust projection, AID result).
pub fn compare() -> Result<[u32; 3], (u64, u64, u64)> {
    let mut counts = [0; 3];
    for control in 0..=u64::from(u16::MAX) {
        let outside = [
            0,
            0xffff_ffff_0000_ffff,
            0xfe12_ab32_0000_0015,
            ((control * 2_654_435_761) << 32) | (65535 - control),
        ];
        for bits in outside {
            let x8 = (control << 16) | bits;
            let expected = match MsgInfo::decode_extended(x8) {
                Some((_, extra)) => {
                    counts[usize::from(extra != 0)] += 1;
                    u64::from(extra)
                }
                None => {
                    counts[2] += 1;
                    u64::MAX
                }
            };
            // SAFETY: the checked AID entry point takes and returns a u64.
            // No pointers, handles or shared memory cross this boundary.
            let actual = unsafe { ipc_extra(x8) };
            if actual != expected {
                return Err((x8, expected, actual));
            }
        }
    }
    Ok(counts)
}
