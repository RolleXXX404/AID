// Compile this client next to the generated module.rs.
include!("module.rs");

fn main() {
    let mut state = Aid_Progress { iteration: 999, marker: 77 };
    let mut work = Aid_Work {
        src: std::array::from_fn(|i| i as u32),
        tags: [0x100000001, 0x200000002, 0x300000003],
        rows: std::array::from_fn(|_| Aid_Sample { index: 20, stamp: 0 }),
        dst: [77; 16],
    };
    assert_eq!(std::mem::size_of::<Aid_Work>(), 416);
    // SAFETY: disjoint, initialized objects with their required lifetimes.
    assert_eq!(unsafe { advance(&mut state, &mut work, 8) }, 2);
    assert_eq!(state.iteration, 999);
    assert_eq!(work.dst, [77; 16]);
    assert_eq!(unsafe { advance(&mut state, &mut work, 7) }, 0);
    assert_eq!(state.iteration, 1000);
    assert_eq!(state.marker, work.tags[0]);
    assert_eq!(unsafe { advance(&mut state, &mut work, 5) }, 1);
    for i in 0..16 {
        assert_eq!(work.dst[i], i as u32 + 8);
        assert_eq!(work.rows[i].index, i as u32);
        assert_eq!(work.rows[i].stamp, work.tags[1]);
    }
}
