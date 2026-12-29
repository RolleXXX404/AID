// This type stays inside a private module in the generated binding.
// A window borrows an initialized slice. No pointer escapes the lifetime.
#[derive(Clone, Copy)]
pub struct Window<'a, T, const R: usize, const C: usize> {
    base: &'a [T],
    pitch: usize,
}

impl<'a, T, const R: usize, const C: usize> Window<'a, T, R, C> {
    /// Width, height, pitch and coordinates count elements, not bytes.
    /// The last row need not have trailing padding.
    pub fn new(
        words: &'a [T],
        width: usize,
        height: usize,
        pitch: usize,
        x: usize,
        y: usize,
    ) -> Option<Self> {
        let bytes = core::mem::size_of::<T>();
        if bytes == 0
            || R == 0
            || C == 0
            || width < C
            || height < R
            || pitch < width
            || x > width - C
            || y > height - R
            || pitch > (isize::MAX as usize) / bytes
        {
            return None;
        }
        let length = (height - 1).checked_mul(pitch)?.checked_add(width)?;
        if length > words.len() {
            return None;
        }
        let start = y.checked_mul(pitch)?.checked_add(x)?;
        let end = start
            .checked_add((R - 1).checked_mul(pitch)?)?
            .checked_add(C)?;
        let base = words.get(start..end)?;
        Some(Self { base, pitch })
    }
}
