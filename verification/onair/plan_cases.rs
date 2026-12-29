mod plan;
use plan::arm;

fn main() {
    let mut seed = 334111u32;
    let mut next = || {
        seed = seed.wrapping_mul(214013).wrapping_add(2531011);
        seed >> 16
    };
    // Directly compare the three calls with a 64-bit scalar formula.
    for pattern in 0..4096 {
        let mut g = [[0; 4]; 4];
        let mut samples = [[0; 4]; 4];
        let mut blank = [256u32; 4];
        for i in 0..4 {
            for j in 0..4 {
                samples[i][j] = match pattern {
                    0 => 0,
                    1 => 65535,
                    _ => next(),
                };
                if i != j {
                    let n = if pattern < 2 {
                        blank[j]
                    } else {
                        next() % (blank[j] + 1)
                    };
                    blank[j] -= n;
                    g[i][j] = n;
                }
            }
        }
        let plan = arm(&g, 0).unwrap();
        let mut wide = [[u32::MAX; 4]; 4];
        let mut out = wide;
        plan.mix(&samples, &mut wide)
            .unwrap()
            .quantize(&mut out)
            .unwrap();
        for t in 0..4 {
            for j in 0..4 {
                let mut expected = u64::from(blank[j]) * 32768;
                for i in 0..4 {
                    expected += u64::from(samples[t][i]) * u64::from(g[i][j]);
                }
                assert!(expected <= 16776960);
                assert_eq!(u64::from(wide[t][j]), expected);
                assert_eq!(u64::from(out[t][j]), (expected + 128) / 256);
            }
        }
        let before = wide;
        samples[pattern % 4][(pattern / 4) % 4] = 65536;
        assert!(matches!(plan.mix(&samples, &mut wide), Err(1)));
        assert_eq!(wide, before);
    }

    assert!(matches!(arm(&[[0; 4]; 4], 8), Err(1)));
    let mut g = [[0; 4]; 4];
    g[1][3] = 257;
    assert!(matches!(arm(&g, 0), Err(2)));
    g[1][3] = 256;
    g[2][3] = 1;
    assert!(matches!(arm(&g, 0), Err(5)));
    g[2][3] = 0;
    assert!(matches!(arm(&g, 2), Err(4)));
    g[0][0] = 42;
    assert!(matches!(arm(&g, 0), Err(3)));
    println!("PASS 4096 full mixes, 4096 rejected PCM blocks, 5 plan error statuses");
}
