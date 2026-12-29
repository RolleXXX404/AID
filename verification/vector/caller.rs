//! Link one Rust caller to each target-compatible PIC build in the local sweep.
include!("bindings.rs");

fn main() {
    for round in 0..512_u32 {
        let input: [u32; 32] = std::array::from_fn(|i| {
            let word = round.wrapping_mul(0x87a5b32d).wrapping_add(i as u32);
            word.rotate_left((i as u32) & 31)
        });
        let mut output = [0x5a5a5a5au32; 10];
        let mask = !round;
        let delta = (round & 1) as usize;
        let mut wide: [u64; 9] = std::array::from_fn(|i| {
            u64::MAX - ((u64::from(input[i]) << 32) | u64::from(input[i + 1]))
        });
        let saved = wide;
        let bias = u64::MAX - u64::from(round);
        let mut cumulative: [u32; 16] = input[1..17].try_into().unwrap();
        let best_scale = input[2..26]
            .iter()
            .fold(100, |top, x| top.max((x & 65535) * ((x >> 16) & 63) * 64));
        let best_odd = input[1..17]
            .iter()
            .skip(1)
            .step_by(2)
            .map(|x| (x & 65535) * ((x >> 16) & 63))
            .max()
            .unwrap()
            | 0x80000000;
        // SAFETY: All arrays are initialized, stable and naturally aligned.
        // Only shared inputs overlap. Every mutable region is a distinct array.
        // The two outputs with an offset have a sentinel at each end.
        let sum = unsafe {
            assert_eq!(
                mix8(
                    output[1..].as_mut_ptr(),
                    input.as_ptr(),
                    input[delta..].as_ptr(),
                    mask
                ),
                8
            );
            assert_eq!(bias7(wide[1..].as_mut_ptr(), bias), 7);
            assert_eq!(scaled24(input[1..].as_ptr()), best_scale);
            assert_eq!(priority16(input[1..].as_ptr()), best_odd);
            prefix16(cumulative.as_mut_ptr())
        };
        let mut expected = 0u32;
        for (i, word) in cumulative.into_iter().enumerate() {
            expected = expected.wrapping_add(input[i + 1]);
            assert_eq!(word, expected);
        }
        assert_eq!(sum, expected);
        for i in 0..8 {
            assert_eq!(
                output[i + 1],
                input[i].wrapping_add(input[i + delta]) ^ mask
            );
        }
        assert_eq!((output[0], output[9]), (0x5a5a5a5a, 0x5a5a5a5a));
        for i in 1..8 {
            assert_eq!(wide[i], saved[i].wrapping_add(bias));
        }
        assert_eq!((wide[0], wide[8]), (saved[0], saved[8]));
    }
}
