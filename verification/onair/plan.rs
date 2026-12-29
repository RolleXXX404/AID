//! Fixed-profile adapter. Only successful arm/bus calls construct the tokens.
mod raw {
    include!("arm.rs");
    include!("quantize.rs");
}
mod matrix {
    include!("bus.rs");
}

type Block = [[u32; 4]; 4];

#[repr(C)]
pub struct Armed {
    gain: Block,
    pad: [u32; 4],
}
const _: () = {
    assert!(core::mem::size_of::<Armed>() == 80);
    assert!(core::mem::align_of::<Armed>() == 4);
    assert!(core::mem::offset_of!(Armed, gain) == 0);
    assert!(core::mem::offset_of!(Armed, pad) == 64);
};

/// This borrow prevents a scratch write between the two consumers.
pub struct Bounded<'a>(&'a Block);

pub fn arm(gain: &Block, locks: u32) -> Result<Armed, u32> {
    let mut plan = Armed {
        gain: [[0; 4]; 4],
        pad: [0; 4],
    };
    // SAFETY: the initialized, padding-free 20-word output is private and
    // disjoint from the borrowed 16 words. Neither pointer escapes the call.
    let code = unsafe {
        raw::arm(
            core::ptr::from_mut(&mut plan).cast(),
            gain.as_ptr().cast(),
            locks,
        )
    };
    if code == 0 { Ok(plan) } else { Err(code) }
}

impl Armed {
    pub fn mix<'a>(&self, pcm: &Block, scratch: &'a mut Block) -> Result<Bounded<'a>, u32> {
        let code = matrix::invoke(pcm, &self.gain, &self.pad, scratch);
        if code == 0 {
            Ok(Bounded(scratch))
        } else {
            Err(code)
        }
    }
}

impl Bounded<'_> {
    pub fn quantize(&self, dst: &mut Block) -> Result<(), u32> {
        // SAFETY: the checked matrix produced every word. Rust keeps
        // the input unchanged and the output exclusive for this call.
        let code = unsafe { raw::quantize(dst.as_mut_ptr().cast(), self.0.as_ptr().cast()) };
        if code == 0 { Ok(()) } else { Err(code) }
    }
}
