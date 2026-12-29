//! Same current and previous frames through flat, gathered and checked strided loans.
use std::hint::black_box;
use std::time::Instant;

type Tile = [u32; 64];
type Observation = (u32, u32, [u32; 4]);
const WIDTH: usize = 1024;
const HEIGHT: usize = 512;
const A: usize = 1056;
const B: usize = 1051;
const TILES: usize = WIDTH * HEIGHT / 64;
const SCRATCH: [u32; 4] = [0xface0000, 1, 2, 3];

fn gather(frame: &[u32], pitch: usize, x: usize, y: usize) -> Tile {
    let mut tile = [0; 64];
    for i in 0..8 {
        let start = (y + i) * pitch + x;
        tile[8 * i..8 * i + 8].copy_from_slice(&frame[start..start + 8]);
    }
    tile
}

fn reference(left: &Tile, right: &Tile) -> Observation {
    let dirty = left
        .iter()
        .zip(right)
        .fold(0, |bits, (&a, &b)| bits | (a ^ b));
    if dirty == 0 {
        return (0, 0, SCRATCH);
    }
    let a = right[0];
    let Some(&b) = right.iter().find(|&&v| v != a) else {
        return (dirty, 1, [a, SCRATCH[1], SCRATCH[2], SCRATCH[3]]);
    };
    let mut mask = 0u64;
    for (i, &word) in right.iter().enumerate() {
        if word == b {
            mask |= 1 << i;
        } else if word != a {
            return (dirty, 64, SCRATCH);
        }
    }
    (dirty, 4, [a, b, mask as u32, (mask >> 32) as u32])
}

struct Frames {
    left: Vec<u32>,
    right: Vec<u32>,
    flat_left: Vec<Tile>,
    flat_right: Vec<Tile>,
    expected: Vec<Observation>,
}

impl Frames {
    fn new(step: usize) -> Self {
        let mut left = vec![0xaaaadead; (HEIGHT - 1) * A + WIDTH];
        let mut right = vec![0xbbbbdead; (HEIGHT - 1) * B + WIDTH];
        let mut flat_left = Vec::new();
        let mut flat_right = Vec::new();
        let mut expected = Vec::new();
        for n in 0..TILES {
            let x = (n % (WIDTH / 8)) * 8;
            let y = (n / (WIDTH / 8)) * 8;
            let base = (n as u32).wrapping_mul(0x9e3779b9);
            let change = step != 0 && n % step == 0;
            for k in 0..64 {
                let row = y + k / 8;
                let col = x + k % 8;
                let a = base ^ (k as u32 * 0x01000001);
                left[row * A + col] = a;
                right[row * B + col] = if !change {
                    a
                } else {
                    match (n / step) % 3 {
                        0 => base,
                        1 => base ^ ((k as u32 & 1) * 0xff00ff00),
                        _ => a ^ 0x80000000,
                    }
                };
            }
            flat_left.push(gather(&left, A, x, y));
            flat_right.push(gather(&right, B, x, y));
            expected.push(reference(&flat_left[n], &flat_right[n]));
        }
        let counts = [0, 1, 4, 64].map(|count| expected.iter().filter(|v| v.1 == count).count());
        assert_eq!(
            counts,
            match step {
                0 => [8192, 0, 0, 0],
                8 => [7168, 342, 341, 341],
                1 => [0, 2731, 2731, 2730],
                _ => unreachable!(),
            }
        );
        Self {
            left,
            right,
            flat_left,
            flat_right,
            expected,
        }
    }
}

macro_rules! policy {
    ($name:ident,$file:literal,$diff:literal,$pack:literal) => {
        mod $name {
            include!($file);
            use super::*;
            unsafe extern "C" {
                #[link_name=$diff]
                fn diff(a: *const u32, b: *const u32) -> u32;
                #[link_name=$pack]
                fn pack(b: *const u32, data: *mut u32) -> u32;
            }

            #[inline(always)]
            fn flat(a: &Tile, b: &Tile, out: &mut [u32; 4]) -> (u32, u32) {
                // Both loan inputs have exactly 64 words and out is exclusive.
                let d = unsafe { diff(a.as_ptr(), b.as_ptr()) };
                let r = if d != 0 {
                    unsafe { pack(b.as_ptr(), out.as_mut_ptr()) }
                } else {
                    0
                };
                (d, r)
            }

            #[inline(never)]
            pub(super) fn run<const MODE: u8, const CHECK: bool>(f: &Frames) -> u64 {
                let mut sum = 0u64;
                for i in 0..TILES {
                    let x = (i % (WIDTH / 8)) * 8;
                    let y = (i / (WIDTH / 8)) * 8;
                    let mut data = SCRATCH;
                    let (d, r) = match MODE {
                        0 => flat(&f.flat_left[i], &f.flat_right[i], &mut data),
                        1 => flat(
                            &gather(&f.left, A, x, y),
                            &gather(&f.right, B, x, y),
                            &mut data,
                        ),
                        2 => {
                            let a = Window::new(&f.left, WIDTH, HEIGHT, A, x, y).unwrap();
                            let b = Window::new(&f.right, WIDTH, HEIGHT, B, x, y).unwrap();
                            let d = call_mos_diff(a, b);
                            let r = if d != 0 {
                                call_mos_pack(b, &mut data)
                            } else {
                                0
                            };
                            (d, r)
                        }
                        _ => unreachable!(),
                    };
                    if CHECK {
                        assert_eq!((d, r, data), f.expected[i]);
                    }
                    sum = sum.wrapping_add(d as u64 + r as u64);
                    for v in data {
                        sum = sum.wrapping_add(v as u64);
                    }
                }
                sum
            }
        }
    };
}

policy!(automatic, "m0.rs", "p0_mos_diff", "p0_mos_pack");
policy!(factor_four, "m1.rs", "p1_mos_diff", "p1_mos_pack");
policy!(expanded, "m2.rs", "p2_mos_diff", "p2_mos_pack");
policy!(mixed, "m3.rs", "p3_mos_diff", "p3_mos_pack");

type Scan = fn(&Frames) -> u64;
fn scans<const CHECK: bool>() -> [Scan; 12] {
    [
        automatic::run::<0, CHECK>,
        automatic::run::<1, CHECK>,
        automatic::run::<2, CHECK>,
        factor_four::run::<0, CHECK>,
        factor_four::run::<1, CHECK>,
        factor_four::run::<2, CHECK>,
        expanded::run::<0, CHECK>,
        expanded::run::<1, CHECK>,
        expanded::run::<2, CHECK>,
        mixed::run::<0, CHECK>,
        mixed::run::<1, CHECK>,
        mixed::run::<2, CHECK>,
    ]
}
fn main() {
    println!("step,round,position,index,ns,checksum");
    for step in [0, 8, 1] {
        let f = Frames::new(black_box(step));
        let check = scans::<true>();
        let expected = check[0](&f);
        for scan in &check[1..] {
            assert_eq!(scan(&f), expected);
        }
        let functions = scans::<false>();
        for scan in functions {
            assert_eq!(scan(&f), expected);
        }
        for round in 0..24 {
            for pos in 0..12 {
                let index = (5 * if round < 12 { pos } else { 11 - pos } + round * 7) % 12;
                let scan = functions[index];
                let start = Instant::now();
                let result = black_box(scan(black_box(&f)));
                let time = start.elapsed().as_nanos();
                assert_eq!(result, expected);
                println!("{step},{round},{pos},{index},{time},{result}");
            }
        }
    }
}
