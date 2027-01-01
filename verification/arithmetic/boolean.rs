include!("flags.rs");

fn main() {
    assert!(Aid_const_ON && !Aid_const_OFF);
    for k in 0..65536u32 {
        let a = k & 1 != 0;
        let b = k & 2 != 0;
        let other = u32::MAX - k;
        // The declarations are generated for these exact scalar exports.
        unsafe {
            assert_eq!(toggle(a), !a);
            assert_eq!(same(a, b), a == b);
            assert_eq!(classify(k), k < 4);
            assert!(!classify(other));
            assert_eq!(choose(a, k, other), if a { k } else { other });
        }
    }
}
