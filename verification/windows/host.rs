// Compiled beside generated binding.rs without adding any unsafe code.
mod binding;
use binding::*;

fn main() {
    type Tile<'a> = Window<'a, u32, 8, 8>;
    let buf: [u32; 128] = core::array::from_fn(|i| (i as u32) ^ 0x80000000);
    let at = Tile::new(&buf, 11, 10, 13, 3, 2).unwrap();
    let mut dst = [0; 64];
    assert_eq!(call_sample(at, &mut dst), 0);
    for (i, v) in dst.iter().enumerate() {
        assert_eq!(*v, buf[29 + (i / 8) * 13 + i % 8]);
    }
    assert_eq!(dst[63], buf[127]);
    assert_eq!(call_compare(at, at), 0);
    dst[63] ^= 1 << 31;
    assert_eq!(
        call_compare(at, Tile::new(&dst, 8, 8, 8, 0, 0).unwrap()),
        1 << 31
    );
    assert!(Tile::new(&buf[..127], 11, 10, 13, 3, 2).is_none());
    for (w, h, p, x, y) in [
        (7, 10, 13, 0, 0),
        (11, 7, 13, 0, 0),
        (11, 10, 10, 0, 0),
        (11, 10, 13, 4, 0),
        (11, 10, 13, 0, 3),
        (8, usize::MAX, 9, 0, 0),
        (8, 8, usize::MAX, 0, 0),
        (11, 10, 13, usize::MAX, 0),
        (11, 10, 13, 0, usize::MAX),
    ] {
        assert!(Tile::new(&buf, w, h, p, x, y).is_none());
    }
    // Boundary at a non-padded final row and a 64-bit index with high bits set.
    let mut words = [0; 11];
    words[10] = u64::MAX;
    let wide = Window::new(&words, 4, 2, 7, 0, 0).unwrap();
    assert_eq!(call_select_word(7, wide), u64::MAX);
    assert_eq!(call_select_word((1 << 32) + 7, wide), 0);
    let pixels = [0; 129];
    let examples = std::fs::read_to_string("geometry.tsv").unwrap();
    assert_eq!(examples.lines().count(), 8400);
    for line in examples.lines() {
        let fields: Vec<usize> = line
            .split_whitespace()
            .map(|t| t.parse().unwrap())
            .collect();
        let [w, h, p, n, x, y, admit]: [usize; 7] = fields.try_into().unwrap();
        let tile = Tile::new(&pixels[..n], w, h, p, x, y);
        assert_eq!(tile.is_some(), admit == 1);
        if let Some(window) = tile {
            assert_eq!(call_compare(window, window), 0);
        }
    }
}
