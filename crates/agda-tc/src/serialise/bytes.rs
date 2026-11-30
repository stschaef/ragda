//! Bounds-checked byte-level primitives for the interface format.
//!
//! Everything here is `Result`-returning and total: a [`Reader`] over an
//! arbitrary `&[u8]` — a truncated file, a file from another version, a file
//! with a flipped bit — either produces a value or an [`Error`](super::Error).
//! It never panics and it never reads past the end of the slice.
//!
//! # Why not `bytemuck::cast_slice`
//!
//! The original design proposed `mmap`ing the image and reading
//! it "through `bytemuck::cast_slice` — a safe API over a `&[u8]`".  That does
//! not work for the arena's records, and the reason is a *validity* invariant
//! rather than a layout one:
//!
//! * [`Node`](crate::syntax_internal::Node) is `#[repr(C)]` and 20 bytes, but
//!   its first field is a [`NodeTag`](crate::syntax_internal::NodeTag) — a
//!   fieldless enum with 23 inhabitants out of 256 bit patterns.  `bytemuck`
//!   deliberately refuses to derive `Pod` for enums, because a `&[Node]`
//!   obtained from arbitrary bytes could hold a tag of `200`, and matching on
//!   that is undefined behaviour.  A corrupt interface would be a miscompile,
//!   not an error message.
//! * [`TermId`](crate::syntax_internal::TermId) and its siblings wrap
//!   `NonZeroU32`, which has the same problem for the byte pattern `0`.
//! * [`Elim`](crate::syntax_internal::Elim) and
//!   [`Dom`](crate::syntax_internal::Dom) are `#[repr(Rust)]`, so their layout
//!   is not even stable across compilations of the same program.
//!
//! So the image stores plain `u32`/`u8` words — which *are* `Pod`, and could
//! be `cast_slice`d as such — and the decoder validates every tag and every
//! index as it goes.  The property that matters survives: the image is a
//! flat array of fixed-size records with no per-object allocation and no
//! pointer graph to chase.  What is given up is only the claim that "the
//! on-disk form and the in-memory form become the same bytes", which was never
//! true for any type carrying a niche.
//!
//! The standing rule is that a serialiser which silently mangles a definition
//! is a soundness bug with a long fuse, so every primitive here fails loudly.

use super::{Error, Result};

/* -------------------------------------------------------------------------- */
/* Writer                                                                     */
/* -------------------------------------------------------------------------- */

/// An append-only byte buffer.
///
/// Every large `Vec` in the serialiser uses `try_reserve`,
/// so that exhaustion is an `Err` rather than an abort; [`Writer::reserve`] is
/// that call site.
#[derive(Default)]
pub struct Writer {
    buf: Vec<u8>,
}

impl Writer {
    #[must_use]
    pub fn new() -> Writer {
        Writer { buf: Vec::new() }
    }

    /// `Vec::reserve` aborts on allocation failure, `try_reserve`
    /// returns a `Result`.
    pub fn reserve(&mut self, additional: usize) -> Result<()> {
        self.buf
            .try_reserve(additional)
            .map_err(|_| Error::OutOfMemory)
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.buf.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.buf.is_empty()
    }

    #[must_use]
    pub fn into_vec(self) -> Vec<u8> {
        self.buf
    }

    #[must_use]
    pub fn as_slice(&self) -> &[u8] {
        &self.buf
    }

    pub fn u8(&mut self, v: u8) {
        self.buf.push(v);
    }

    pub fn bool(&mut self, v: bool) {
        self.buf.push(u8::from(v));
    }

    pub fn u16(&mut self, v: u16) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub fn u32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub fn u64(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub fn raw(&mut self, bs: &[u8]) {
        self.buf.extend_from_slice(bs);
    }

    /// LEB128, unsigned.  Small indices cost one byte, which matters: the
    /// definition payloads are mostly small table indices.
    pub fn uvar(&mut self, mut v: u64) {
        loop {
            let byte = (v & 0x7f) as u8;
            v >>= 7;
            if v == 0 {
                self.buf.push(byte);
                return;
            }
            self.buf.push(byte | 0x80);
        }
    }

    /// ZigZag + LEB128, signed.
    pub fn ivar(&mut self, v: i64) {
        self.uvar(((v << 1) ^ (v >> 63)) as u64);
    }

    /// A length-prefixed byte string.
    pub fn bytes(&mut self, bs: &[u8]) {
        self.uvar(bs.len() as u64);
        self.buf.extend_from_slice(bs);
    }

    /// A length-prefixed UTF-8 string.
    pub fn str(&mut self, s: &str) {
        self.bytes(s.as_bytes());
    }

    /// Patch a `u32` written earlier; used for the section table, whose
    /// offsets are only known once the sections have been laid out.
    pub fn patch_u32(&mut self, at: usize, v: u32) -> Result<()> {
        let end = at.checked_add(4).ok_or(Error::TooLarge)?;
        if end > self.buf.len() {
            return Err(Error::Truncated {
                what: "patch",
                need: end,
                have: self.buf.len(),
            });
        }
        self.buf[at..end].copy_from_slice(&v.to_le_bytes());
        Ok(())
    }

    /// `usize` to `u32`, refusing rather than truncating.
    pub fn len32(n: usize) -> Result<u32> {
        u32::try_from(n).map_err(|_| Error::TooLarge)
    }

    /// Write an optional value, tagged `0`/`1`.
    pub fn opt<T>(&mut self, v: Option<T>, f: impl FnOnce(&mut Self, T)) {
        match v {
            None => self.bool(false),
            Some(x) => {
                self.bool(true);
                f(self, x);
            }
        }
    }

    /// Write a length-prefixed sequence.
    pub fn seq<T>(
        &mut self,
        xs: impl ExactSizeIterator<Item = T>,
        mut f: impl FnMut(&mut Self, T),
    ) {
        self.uvar(xs.len() as u64);
        for x in xs {
            f(self, x);
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Reader                                                                     */
/* -------------------------------------------------------------------------- */

/// A cursor over a byte slice.  Every accessor is bounds-checked.
pub struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
    /// What is being read, for the error message.
    pub what: &'static str,
}

impl<'a> Reader<'a> {
    #[must_use]
    pub fn new(buf: &'a [u8], what: &'static str) -> Reader<'a> {
        Reader { buf, pos: 0, what }
    }

    #[must_use]
    pub fn pos(&self) -> usize {
        self.pos
    }

    /// The bytes read since position `start` (an earlier [`Reader::pos`]).
    #[must_use]
    pub fn since(&self, start: usize) -> &'a [u8] {
        &self.buf[start.min(self.pos)..self.pos]
    }

    #[must_use]
    pub fn remaining(&self) -> usize {
        self.buf.len() - self.pos
    }

    #[must_use]
    pub fn at_end(&self) -> bool {
        self.pos == self.buf.len()
    }

    /// Fail unless the whole slice has been consumed.  A section with bytes
    /// left over is a shape mismatch, not a harmless tail: it means the writer
    /// and the reader disagree about a record size, and every later field
    /// would have been read from the wrong offset.
    pub fn finish(self) -> Result<()> {
        if self.at_end() {
            Ok(())
        } else {
            Err(Error::TrailingBytes {
                what: self.what,
                left: self.remaining(),
            })
        }
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let end = self.pos.checked_add(n).ok_or(Error::TooLarge)?;
        if end > self.buf.len() {
            return Err(Error::Truncated {
                what: self.what,
                need: end,
                have: self.buf.len(),
            });
        }
        let s = &self.buf[self.pos..end];
        self.pos = end;
        Ok(s)
    }

    pub fn u8(&mut self) -> Result<u8> {
        Ok(self.take(1)?[0])
    }

    pub fn bool(&mut self) -> Result<bool> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            t => Err(Error::BadTag {
                what: "bool",
                tag: u32::from(t),
            }),
        }
    }

    pub fn u16(&mut self) -> Result<u16> {
        let b = self.take(2)?;
        Ok(u16::from_le_bytes([b[0], b[1]]))
    }

    pub fn u32(&mut self) -> Result<u32> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    pub fn u64(&mut self) -> Result<u64> {
        let b = self.take(8)?;
        Ok(u64::from_le_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        ]))
    }

    pub fn raw(&mut self, n: usize) -> Result<&'a [u8]> {
        self.take(n)
    }

    /// LEB128, unsigned.  Over-long encodings are rejected, so that one value
    /// has exactly one representation and a hash over the image is stable.
    pub fn uvar(&mut self) -> Result<u64> {
        let mut acc: u64 = 0;
        let mut shift = 0u32;
        loop {
            let byte = self.u8()?;
            let payload = u64::from(byte & 0x7f);
            if shift >= 64 || (shift == 63 && payload > 1) {
                return Err(Error::BadVarint);
            }
            acc |= payload << shift;
            if byte & 0x80 == 0 {
                // A zero continuation-free byte after the first is an
                // over-long encoding of a shorter value.
                if shift > 0 && byte == 0 {
                    return Err(Error::BadVarint);
                }
                return Ok(acc);
            }
            shift += 7;
        }
    }

    pub fn ivar(&mut self) -> Result<i64> {
        let u = self.uvar()?;
        Ok(((u >> 1) as i64) ^ -((u & 1) as i64))
    }

    pub fn uvar32(&mut self) -> Result<u32> {
        u32::try_from(self.uvar()?).map_err(|_| Error::TooLarge)
    }

    pub fn uvar16(&mut self) -> Result<u16> {
        u16::try_from(self.uvar()?).map_err(|_| Error::TooLarge)
    }

    pub fn uvar_usize(&mut self) -> Result<usize> {
        usize::try_from(self.uvar()?).map_err(|_| Error::TooLarge)
    }

    pub fn bytes(&mut self) -> Result<&'a [u8]> {
        let n = self.uvar_usize()?;
        self.take(n)
    }

    pub fn str(&mut self) -> Result<&'a str> {
        let bs = self.bytes()?;
        std::str::from_utf8(bs).map_err(|_| Error::BadUtf8 { what: self.what })
    }

    /// Read a sequence length and check it against a budget before allocating,
    /// so that a corrupt length field cannot make us reserve gigabytes.  The
    /// budget is the number of bytes left in the section: no sequence can have
    /// more elements than that, since every element costs at least one byte.
    pub fn seq_len(&mut self) -> Result<usize> {
        let n = self.uvar_usize()?;
        if n > self.remaining() {
            return Err(Error::Truncated {
                what: self.what,
                need: self.pos.saturating_add(n),
                have: self.buf.len(),
            });
        }
        Ok(n)
    }

    /// Read a length-prefixed sequence.
    pub fn seq<T>(&mut self, mut f: impl FnMut(&mut Self) -> Result<T>) -> Result<Vec<T>> {
        let n = self.seq_len()?;
        let mut v = Vec::new();
        v.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
        for _ in 0..n {
            v.push(f(self)?);
        }
        Ok(v)
    }

    /// Read an optional value, tagged `0`/`1`.
    pub fn opt<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<Option<T>> {
        if self.bool()? {
            Ok(Some(f(self)?))
        } else {
            Ok(None)
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Checksums                                                                  */
/* -------------------------------------------------------------------------- */

/// FNV-1a, 64-bit.
///
/// Not cryptographic and not meant to be: the job is to turn "this file was
/// truncated, or a bit rotted, or two writers raced" into a loud error instead
/// of a wrong term.  A definition read back mangled would be accepted on the
/// *next* run, which is the long-fuse soundness bug the standing rule names.
#[must_use]
pub fn fnv1a(bs: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bs {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// FNV-1a over a `str`, usable in a `const` context so that the shape hash of
/// the format is computed at compile time.
#[must_use]
pub const fn fnv1a_str(s: &str) -> u64 {
    let bs = s.as_bytes();
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut i = 0;
    while i < bs.len() {
        h ^= bs[i] as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
        i += 1;
    }
    h
}
