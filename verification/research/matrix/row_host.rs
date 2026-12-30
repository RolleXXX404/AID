mod bindings;

macro_rules! check {
    ($word:ty, $call:ident) => {
        for pitch in 11..=42 {
            let frame: Vec<$word> = (0..(9 * pitch + 11)).map(|i| (101 + i) as $word).collect();
            let mut out = [0 as $word; 64];
            let win = bindings::Window::new(&frame, 11, 10, pitch, 3, 2).unwrap();
            assert_eq!(bindings::$call(win, &mut out), 0);
            for (i, &v) in out.iter().enumerate() {
                assert_eq!(v, frame[(2 + i % 8) * pitch + 3 + i / 8]);
            }
            type W<'a> = bindings::Window<'a, $word, 8, 8>;
            assert!(W::new(&frame[..frame.len() - 1], 11, 10, pitch, 3, 2).is_none());
            assert!(W::new(&frame, 11, 10, 10, 3, 2).is_none());
            assert!(W::new(&frame, 11, 10, pitch, 4, 2).is_none());
            assert!(W::new(&frame, 11, 10, pitch, 3, 3).is_none());
            assert!(W::new(&frame, 11, 10, usize::MAX, 3, 2).is_none());
            assert!(W::new(&frame, 11, usize::MAX, pitch, 3, 2).is_none());
        }
    };
}

fn main() {
    check!(u32, call_from_surface32);
    check!(u64, call_from_surface64);
}
