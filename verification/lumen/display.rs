//! Local host adapter for the unmodified display parser and a freshly built AID packet object.
use aid_abi::{
    channel::DATA_MAX,
    display::{self, BYTES, Command, HEIGHT, WIDTH},
};
use std::io::{self, Read, Write};
include!("packet.rs");

fn agrees(msg: &[u8]) -> Option<Command<'_>> {
    let parsed = display::parse(msg);
    let Some(&op) = msg.first() else {
        assert!(parsed.is_none());
        return None;
    };
    let packed = msg
        .get(1..9)
        .map_or(0, |p| u64::from_le_bytes(p.try_into().unwrap()));
    // SAFETY: the generated declarations take only unrestricted integers.
    // The Rust slice is never passed to the AID function.
    let len = unsafe { packet_size(op as u64, packed) };
    assert_eq!(
        parsed.is_some(),
        len != 0 && len == msg.len() as u64,
        "op={op} packed={packed} size={}",
        msg.len()
    );
    if let Some(Command::Fill(r, _) | Command::Blit(r, _)) = &parsed {
        // SAFETY: all four arguments are u64, with no pointer or precondition.
        let encoded = unsafe { region(r.x as u64, r.y as u64, r.width as u64, r.height as u64) };
        assert_eq!(encoded, packed);
        assert!(encoded != 0);
    }
    parsed
}

// Test packet validity independently of the capture format and of the display state.
fn probes() {
    let mut accepted = 0usize;
    let mut refused = 0usize;
    let mut check = |bytes: &[u8], expected: bool| {
        assert_eq!(agrees(bytes).is_some(), expected);
        if expected {
            accepted += 1;
        } else {
            refused += 1;
        }
    };
    check(&[], false);
    for op in 0..=u8::MAX {
        check(&[op], matches!(op, 0 | 3 | 4));
        check(&[op, 0], false);
    }
    let mut msg = [0u8; DATA_MAX + 2];
    let mut test = |x: usize, y: usize, w: usize, h: usize| {
        for (pair, v) in msg[1..9].chunks_exact_mut(2).zip([x, y, w, h]) {
            pair.copy_from_slice(&(v as u16).to_le_bytes());
        }
        let fits = w > 0 && h > 0 && x + w <= WIDTH && y + h <= HEIGHT;
        for op in [display::FILL, display::BLIT] {
            msg[0] = op;
            let size = if op == display::FILL {
                13
            } else {
                (9 + 4 * w * h).min(DATA_MAX + 1)
            };
            check(&msg[..size], fits && size <= DATA_MAX);
            check(&msg[..size - 1], false);
            check(&msg[..size + 1], false);
        }
    };
    for w in 1..=WIDTH {
        for h in 1..=HEIGHT {
            test(WIDTH - w, HEIGHT - h, w, h);
        }
    }
    for x in [0, 1, 319, 320, 65535] {
        for y in [0, 1, 239, 240, 65535] {
            for w in [0, 1, 16, 32, 319, 320, 321, 65535] {
                for h in [0, 1, 16, 32, 239, 240, 241, 65535] {
                    test(x, y, w, h);
                }
            }
        }
    }
    println!("{accepted} {refused}");
}

fn frame(mut bytes: &[u8]) -> Option<Vec<u8>> {
    let mut pixels = vec![0u8; BYTES];
    while !bytes.is_empty() {
        let len = u16::from_le_bytes(bytes.get(..2)?.try_into().ok()?) as usize;
        let msg = bytes.get(2..2 + len)?;
        bytes = &bytes[len + 2..];
        let pixel;
        let (r, data, single) = match agrees(msg)? {
            Command::Present => return bytes.is_empty().then_some(pixels),
            Command::Fill(r, color) => {
                pixel = color;
                (r, pixel.as_slice(), true)
            }
            Command::Blit(r, row) => (r, row, false),
            _ => return None,
        };
        for i in 0..r.width * r.height {
            let at = 4 * ((r.y + i / r.width) * WIDTH + r.x + i % r.width);
            let src = if single { 0 } else { i * 4 };
            pixels[at..at + 4].copy_from_slice(&data[src..src + 4]);
        }
    }
    None
}

fn main() {
    assert_eq!(
        (aid_abi::ABI_VERSION, WIDTH, HEIGHT, BYTES, DATA_MAX),
        (2, 320, 240, 307200, 4096)
    );
    if std::env::args().nth(1).as_deref() == Some("--probes") {
        probes();
        return;
    }
    let mut bytes = Vec::new();
    io::stdin().read_to_end(&mut bytes).unwrap();
    let Some(data) = frame(&bytes) else {
        std::process::exit(2)
    };
    io::stdout().write_all(&data).unwrap();
}
