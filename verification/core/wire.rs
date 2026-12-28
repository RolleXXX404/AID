//! Test both procedures from examples/wire/msg_info.aid against the original ABI.
mod ipc;

use aid_abi::ipc::MsgInfo;

unsafe extern "C" {
    fn ipc_encode(nr: u64, label: u64, words: u64, caps: u64, extra: u64) -> u64;
}

fn reference([nr, label, words, caps, extra]: [u64; 5]) -> Option<u64> {
    let nr = u16::try_from(nr).ok()?;
    let info = MsgInfo {
        label: label.try_into().ok()?,
        words: words.try_into().ok()?,
        caps: caps.try_into().ok()?,
    };
    Some(info.encode_extended(extra.try_into().ok()?)? | u64::from(nr))
}

fn check(args: [u64; 5]) -> bool {
    let expected = reference(args);
    let [nr, label, words, caps, extra] = args;
    // SAFETY: five u64 parameters and a u64 result, no pointer arguments.
    let actual = unsafe { ipc_encode(nr, label, words, caps, extra) };
    assert_eq!(actual, expected.unwrap_or(u64::MAX), "args={args:x?}");
    expected.is_some()
}

fn main() {
    assert_eq!(ipc::compare(), Ok(ipc::EXPECTED));
    let mut accepted = 0;
    let mut total = 0;
    for (nr, label) in [
        (0, 0),
        (0xffff, 0xffff_ffff),
        (0x15, 0xfe12_ab32),
        (0x8000, 0x8000_0000),
    ] {
        for words in 0..=15 {
            for caps in 0..=7 {
                for extra in 0..=257 {
                    accepted += usize::from(check([nr, label, words, caps, extra]));
                    total += 1;
                }
            }
        }
    }
    for (index, bad) in [1 << 16, 1 << 32, 1 << 8, 1 << 8, 1 << 32]
        .into_iter()
        .enumerate()
    {
        for value in [bad, u64::MAX] {
            let mut args = [0; 5];
            args[index] = value;
            assert!(!check(args));
            total += 1;
        }
    }
    assert_eq!((total, accepted), (132106, 30840));
    println!("PASS wire MsgInfo: 262144 decode, {total} encode ({accepted} valid)");
}
