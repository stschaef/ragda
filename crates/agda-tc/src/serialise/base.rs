//! Mirrors `Agda.Utils.Serialize` and the coding half of
//! `Agda.TypeChecking.Serialise.Base`.
//!
//! This is the byte layer: a [`Writer`] that appends little-endian scalars,
//! varints and blobs to a `Vec<u8>`, and a [`Reader`] that reads them back out
//! of a `&[u8]` with bounds checks.  On top of it sit [`Enc`] and [`Dec`],
//! which bundle the byte cursor with the interface-wide side tables, and the
//! [`Encode`]/[`Decode`] traits, which are this port's `EmbPrj`.
//!
//! # Deviation from the Haskell original
//!
//! `Agda.Utils.Serialize` writes every scalar at its machine width through
//! `GHC.Exts` primops: an `Int` is 8 bytes, a list length is 8 bytes, a `Char`
//! is 4 bytes.  A `String` therefore costs `8 + 4n` bytes on disk, and the
//! per-node length header in `Serialise/Node.hs` costs 8 bytes for a value
//! that never exceeds a few hundred.  Measured over 200 modules of
//! `cubical-categorical-logic` that header alone is 38% of the node section
//! and the node section is 94% of the image (see `docs/INTERFACE-DESIGN.md`
//! §4).  Upstream can afford it because the whole image is zstd-compressed
//! before it hits the disk; we cannot, because the point of our format is that
//! the bytes on disk *are* the bytes in memory, so a byte not written is a
//! byte of RSS not paid.
//!
//! Hence:
//!
//! * **Cold sections use LEB128 varints** for every length and every
//!   non-pointer integer.  A length below 128 costs one byte.
//! * **Hot sections use fixed-width POD records** at natural alignment, so
//!   they can be read as a slice without a decode pass at all
//!   (see [`super::image`]).
//! * Text is UTF-8, not UTF-32.
//!
//! What is preserved: the *shape* of the encoding — hash-consed side tables
//! addressed by 4-byte indices, with a root index — which is upstream's own
//! design and the reason this port can memory-map its interfaces.
//!
//! # Invariants
//!
//! * A [`Reader`] never reads past the end of its slice: every accessor is
//!   bounds-checked and returns [`Error::UnexpectedEof`] instead of panicking.
//!   A malformed interface must be a *rejected* interface, never a crash;
//!   upstream gets this from catching `ErrorCall`, we get it from `Result`.
//! * `Writer::align_to(n)` and `Reader::align_to(n)` agree: writing a record
//!   at an aligned offset and reading it back at the same alignment lands on
//!   the same byte.
//! * Varint decoding rejects over-long encodings (more than ten continuation
//!   bytes), so a hostile file cannot make the decoder loop.

use std::fmt;

/* -------------------------------------------------------------------------- */
/* Errors                                                                     */
/* -------------------------------------------------------------------------- */

/// Why an interface could not be decoded.
///
/// Upstream signals all of these by `error`-ing inside `IO` and catching
/// `ErrorCall` in `tryDecode`, which turns any failure into "no interface,
/// re-type-check".  We keep that *behaviour* — see
/// `super::invalidation::Staleness` — but carry the reason, because
/// `-v import.iface:5` is expected to print it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    /// Ran off the end of the buffer.
    UnexpectedEof { at: usize, want: usize },
    /// The first eight bytes after the hashes are not our format id.
    ///
    /// Upstream's `deserializeInterface` compares against
    /// `currentInterfaceVersion` and treats a mismatch exactly like a
    /// decompression failure.
    WrongFormat { found: u64, expected: u64 },
    /// A varint had more than ten continuation bytes, or did not fit.
    BadVarint { at: usize },
    /// A structural expectation was violated (bad tag, bad arity, ...).
    Malformed { at: usize, what: &'static str },
    /// An index into a side table was out of range.
    BadIndex {
        what: &'static str,
        index: u32,
        len: u32,
    },
    /// A blob that should have been UTF-8 was not.
    BadUtf8 { at: usize },
    /// A section offset or length was not representable, or overlapped.
    BadSection { kind: u32, what: &'static str },
    /// A value did not fit the width the format allows for it.
    TooLarge { what: &'static str },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::UnexpectedEof { at, want } => {
                write!(f, "unexpected end of input at {at} (wanted {want} bytes)")
            }
            Error::WrongFormat { found, expected } => write!(
                f,
                "wrong interface format: found {found:#018x}, expected {expected:#018x}"
            ),
            Error::BadVarint { at } => write!(f, "malformed varint at {at}"),
            Error::Malformed { at, what } => write!(f, "malformed {what} at {at}"),
            Error::BadIndex { what, index, len } => {
                write!(f, "{what} index {index} out of range (table has {len})")
            }
            Error::BadUtf8 { at } => write!(f, "invalid UTF-8 at {at}"),
            Error::BadSection { kind, what } => write!(f, "section {kind}: {what}"),
            Error::TooLarge { what } => write!(f, "{what} too large for the interface format"),
        }
    }
}

impl std::error::Error for Error {}

pub type Result<T> = std::result::Result<T, Error>;

/* -------------------------------------------------------------------------- */
/* Writer                                                                     */
/* -------------------------------------------------------------------------- */

/// An append-only byte sink.  `Put` in `Agda.Utils.Serialize`.
///
/// Upstream's `Put` computes the exact output size first (`size`) and then
/// writes into a `mallocByteString` of that length through raw `Addr#`s.  That
/// buys one allocation and no bounds checks, at the cost of every instance
/// having to implement `size` consistently with `put` — a correspondence the
/// compiler does not check and which `serialize` asserts at run time.  A
/// `Vec<u8>` with amortised growth costs a predictable branch per push and
/// removes that entire class of bug.
#[derive(Debug, Default, Clone)]
pub struct Writer {
    buf: Vec<u8>,
}

impl Writer {
    pub fn new() -> Writer {
        Writer { buf: Vec::new() }
    }

    pub fn with_capacity(n: usize) -> Writer {
        Writer {
            buf: Vec::with_capacity(n),
        }
    }

    /// The number of bytes written so far; also the offset the next write
    /// lands at.
    #[inline]
    pub fn pos(&self) -> usize {
        self.buf.len()
    }

    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        &self.buf
    }

    pub fn into_vec(self) -> Vec<u8> {
        self.buf
    }

    #[inline]
    pub fn u8(&mut self, v: u8) {
        self.buf.push(v);
    }

    #[inline]
    pub fn bool(&mut self, v: bool) {
        self.buf.push(v as u8);
    }

    #[inline]
    pub fn u16(&mut self, v: u16) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    #[inline]
    pub fn u32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    #[inline]
    pub fn u64(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    /// A `Double`, by its bit pattern.
    ///
    /// Upstream keys its `Double` hash-consing table on
    /// `castDoubleToWord64` for exactly the reason this does the same:
    /// `Eq Double` identifies `0.0` and `-0.0`, which would conflate two
    /// distinct literals (issue #8697, and the underlying inconsistency of
    /// issue #2169).
    #[inline]
    pub fn f64(&mut self, v: f64) {
        self.u64(v.to_bits());
    }

    /// LEB128, unsigned.  One byte for values below 128.
    pub fn uvarint(&mut self, mut v: u64) {
        while v >= 0x80 {
            self.buf.push((v as u8) | 0x80);
            v >>= 7;
        }
        self.buf.push(v as u8);
    }

    /// LEB128 over the zigzag encoding, so small negative numbers are small.
    #[inline]
    pub fn ivarint(&mut self, v: i64) {
        self.uvarint(((v << 1) ^ (v >> 63)) as u64);
    }

    /// A length that must fit in a `u32` index.  Interface tables are indexed
    /// by `u32` throughout, exactly as upstream's are.
    pub fn len(&mut self, n: usize) -> Result<()> {
        if u32::try_from(n).is_err() {
            return Err(Error::TooLarge { what: "table length" });
        }
        self.uvarint(n as u64);
        Ok(())
    }

    /// Raw bytes, with no length prefix.
    #[inline]
    pub fn raw(&mut self, b: &[u8]) {
        self.buf.extend_from_slice(b);
    }

    /// A length-prefixed byte blob.
    pub fn blob(&mut self, b: &[u8]) {
        self.uvarint(b.len() as u64);
        self.buf.extend_from_slice(b);
    }

    /// A length-prefixed UTF-8 string.
    ///
    /// Upstream's `String` instance is `[Char]`, four bytes per character plus
    /// an eight-byte length.  Over the 200-module `cubical-categorical-logic`
    /// sample that is 6.97 MB for 1.43 M characters, against roughly 1.6 MB of
    /// UTF-8 plus one-byte lengths: a 4.4x reduction on the string section.
    #[inline]
    pub fn str(&mut self, s: &str) {
        self.blob(s.as_bytes());
    }

    /// Pad with zeroes until the write position is a multiple of `align`.
    ///
    /// `align` must be a power of two.  Used between sections so that a
    /// memory-mapped image can hand out `&[RawNode]` without a copy.
    pub fn align_to(&mut self, align: usize) {
        debug_assert!(align.is_power_of_two());
        let pad = (align - (self.buf.len() & (align - 1))) & (align - 1);
        self.buf.resize(self.buf.len() + pad, 0);
    }

    /// Reserve four bytes and return their offset, for a length that is only
    /// known once the body has been written.
    pub fn reserve_u32(&mut self) -> usize {
        let at = self.buf.len();
        self.u32(0);
        at
    }

    /// Fill in a slot reserved by [`Writer::reserve_u32`].
    pub fn patch_u32(&mut self, at: usize, v: u32) {
        self.buf[at..at + 4].copy_from_slice(&v.to_le_bytes());
    }
}

/* -------------------------------------------------------------------------- */
/* Reader                                                                     */
/* -------------------------------------------------------------------------- */

/// A bounds-checked cursor over a byte slice.  `Get` in
/// `Agda.Utils.Serialize`.
///
/// The lifetime is the mapped file's: `take`/`blob`/`str` return borrows into
/// the buffer rather than copies, which is what makes a lazily decoded,
/// memory-mapped interface possible.
#[derive(Debug, Clone)]
pub struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    pub fn new(buf: &'a [u8]) -> Reader<'a> {
        Reader { buf, pos: 0 }
    }

    /// A reader starting at a byte offset, for section-relative decoding.
    pub fn at(buf: &'a [u8], pos: usize) -> Reader<'a> {
        Reader { buf, pos }
    }

    #[inline]
    pub fn pos(&self) -> usize {
        self.pos
    }

    #[inline]
    pub fn remaining(&self) -> usize {
        self.buf.len() - self.pos
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.pos >= self.buf.len()
    }

    /// The rest of the buffer, without advancing.
    #[inline]
    pub fn rest(&self) -> &'a [u8] {
        &self.buf[self.pos..]
    }

    #[inline]
    fn need(&self, n: usize) -> Result<()> {
        if self.remaining() < n {
            Err(Error::UnexpectedEof {
                at: self.pos,
                want: n,
            })
        } else {
            Ok(())
        }
    }

    pub fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        self.need(n)?;
        let s = &self.buf[self.pos..self.pos + n];
        self.pos += n;
        Ok(s)
    }

    pub fn skip(&mut self, n: usize) -> Result<()> {
        self.need(n)?;
        self.pos += n;
        Ok(())
    }

    #[inline]
    pub fn u8(&mut self) -> Result<u8> {
        self.need(1)?;
        let v = self.buf[self.pos];
        self.pos += 1;
        Ok(v)
    }

    #[inline]
    pub fn bool(&mut self) -> Result<bool> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(Error::Malformed {
                at: self.pos - 1,
                what: "Bool",
            }),
        }
    }

    #[inline]
    pub fn u16(&mut self) -> Result<u16> {
        Ok(u16::from_le_bytes(read_array(self.take(2)?)))
    }

    #[inline]
    pub fn u32(&mut self) -> Result<u32> {
        Ok(u32::from_le_bytes(read_array(self.take(4)?)))
    }

    #[inline]
    pub fn u64(&mut self) -> Result<u64> {
        Ok(u64::from_le_bytes(read_array(self.take(8)?)))
    }

    #[inline]
    pub fn f64(&mut self) -> Result<f64> {
        Ok(f64::from_bits(self.u64()?))
    }

    pub fn uvarint(&mut self) -> Result<u64> {
        let start = self.pos;
        let mut acc: u64 = 0;
        let mut shift = 0u32;
        loop {
            if shift > 63 {
                return Err(Error::BadVarint { at: start });
            }
            let b = self.u8()?;
            acc |= ((b & 0x7f) as u64) << shift;
            if b < 0x80 {
                return Ok(acc);
            }
            shift += 7;
        }
    }

    #[inline]
    pub fn ivarint(&mut self) -> Result<i64> {
        let u = self.uvarint()?;
        Ok(((u >> 1) as i64) ^ -((u & 1) as i64))
    }

    /// A length written by [`Writer::len`].
    pub fn len(&mut self) -> Result<usize> {
        let n = self.uvarint()?;
        usize::try_from(n).map_err(|_| Error::TooLarge { what: "table length" })
    }

    /// A length that must not exceed the bytes left, so that
    /// `Vec::with_capacity` on it cannot be turned into an allocation bomb by
    /// a corrupt file.  Every element costs at least one byte to encode.
    pub fn bounded_len(&mut self) -> Result<usize> {
        let n = self.len()?;
        if n > self.remaining() {
            return Err(Error::UnexpectedEof {
                at: self.pos,
                want: n,
            });
        }
        Ok(n)
    }

    pub fn blob(&mut self) -> Result<&'a [u8]> {
        let n = self.bounded_len()?;
        self.take(n)
    }

    pub fn str(&mut self) -> Result<&'a str> {
        let at = self.pos;
        let b = self.blob()?;
        std::str::from_utf8(b).map_err(|_| Error::BadUtf8 { at })
    }

    /// Advance to the next multiple of `align`.
    pub fn align_to(&mut self, align: usize) -> Result<()> {
        debug_assert!(align.is_power_of_two());
        let pad = (align - (self.pos & (align - 1))) & (align - 1);
        self.skip(pad)
    }

    /// Decode `n` elements into a `Vec`.
    ///
    /// Takes the count from [`Reader::bounded_len`] so the capacity is bounded
    /// by the input size.
    pub fn vec<T, F>(&mut self, mut f: F) -> Result<Vec<T>>
    where
        F: FnMut(&mut Reader<'a>) -> Result<T>,
    {
        let n = self.bounded_len()?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(f(self)?);
        }
        Ok(v)
    }
}

#[inline]
fn read_array<const N: usize>(b: &[u8]) -> [u8; N] {
    let mut a = [0u8; N];
    a.copy_from_slice(b);
    a
}

/* -------------------------------------------------------------------------- */
/* Encode / Decode                                                            */
/* -------------------------------------------------------------------------- */

/// The encoder side of an interface, i.e. upstream's `Dict` plus its `Put`.
///
/// The side tables here are the ones that are *written out*.  Upstream also
/// keeps `nameD`/`qnameD`, memo tables that exist purely to make encoding
/// faster and are not serialised; ours are subsumed by the fact that `Symbol`
/// and (after reconciliation) `QName` are already interned handles in the live
/// representation, so the "have I seen this name" question is answered by the
/// handle itself.
pub struct Enc {
    pub w: Writer,
    pub strings: super::strings::StringTableBuilder,
}

impl Default for Enc {
    fn default() -> Self {
        Enc::new()
    }
}

impl Enc {
    pub fn new() -> Enc {
        Enc {
            w: Writer::new(),
            strings: super::strings::StringTableBuilder::new(),
        }
    }

    /// Encode a value.  The mirror of `icode`.
    #[inline]
    pub fn put<T: Encode + ?Sized>(&mut self, x: &T) {
        x.encode(self);
    }

    /// Encode an optional value as a presence byte followed by the payload.
    #[inline]
    pub fn put_option<T: Encode>(&mut self, x: &Option<T>) {
        match x {
            None => self.w.u8(0),
            Some(v) => {
                self.w.u8(1);
                v.encode(self);
            }
        }
    }

    /// Encode a slice as a varint length followed by the elements.
    pub fn put_slice<T: Encode>(&mut self, xs: &[T]) {
        self.w.uvarint(xs.len() as u64);
        for x in xs {
            x.encode(self);
        }
    }

    /// Intern a string and write its 4-byte handle.
    #[inline]
    pub fn put_interned(&mut self, s: &str) {
        let ix = self.strings.intern(s);
        self.w.u32(ix);
    }
}

/// The decoder side of an interface, i.e. upstream's `Decode` plus its `Get`.
pub struct Dec<'a> {
    pub r: Reader<'a>,
    pub strings: super::strings::StringTable<'a>,
}

impl<'a> Dec<'a> {
    pub fn new(r: Reader<'a>, strings: super::strings::StringTable<'a>) -> Dec<'a> {
        Dec { r, strings }
    }

    /// Decode a value.  The mirror of `value`.
    #[inline]
    pub fn get<T: Decode>(&mut self) -> Result<T> {
        T::decode(self)
    }

    pub fn get_option<T: Decode>(&mut self) -> Result<Option<T>> {
        match self.r.u8()? {
            0 => Ok(None),
            1 => Ok(Some(T::decode(self)?)),
            _ => Err(Error::Malformed {
                at: self.r.pos() - 1,
                what: "Option tag",
            }),
        }
    }

    pub fn get_vec<T: Decode>(&mut self) -> Result<Vec<T>> {
        let n = self.r.bounded_len()?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(T::decode(self)?);
        }
        Ok(v)
    }

    /// Read a 4-byte handle and resolve it in the string table.
    pub fn get_interned(&mut self) -> Result<&'a str> {
        let ix = self.r.u32()?;
        self.strings.get(ix)
    }
}

/// This port's `EmbPrj`, encoding half.
///
/// # Deviation from the Haskell original
///
/// `EmbPrj` has three methods (`icode`, `icod_`, `value`) because encoding
/// goes through a hash-consing table keyed by the encoded *node*, so the
/// wrapper has to exist to hook statistics in.  Here the hash-consing that
/// matters happens in the term arena, before serialisation ever runs: the
/// persistent tier already holds one node per distinct subterm, so writing the
/// arena out writes the shared DAG, not a tree.  See
/// `docs/INTERFACE-DESIGN.md` §6.4.
pub trait Encode {
    fn encode(&self, e: &mut Enc);
}

/// This port's `EmbPrj`, decoding half.
pub trait Decode: Sized {
    fn decode(d: &mut Dec<'_>) -> Result<Self>;
}

macro_rules! prim_codec {
    ($t:ty, $put:ident, $get:ident) => {
        impl Encode for $t {
            #[inline]
            fn encode(&self, e: &mut Enc) {
                e.w.$put(*self);
            }
        }
        impl Decode for $t {
            #[inline]
            fn decode(d: &mut Dec<'_>) -> Result<Self> {
                d.r.$get()
            }
        }
    };
}

prim_codec!(bool, bool, bool);
prim_codec!(u8, u8, u8);
prim_codec!(u16, u16, u16);
prim_codec!(f64, f64, f64);

/// `u32` and `u64` are varint-encoded, not fixed width: they stand for
/// counts, de Bruijn indices and enumeration tags, which are almost always
/// small.  Where a *fixed* four bytes is wanted — a table handle — write it
/// with `e.w.u32` directly.
impl Encode for u32 {
    #[inline]
    fn encode(&self, e: &mut Enc) {
        e.w.uvarint(*self as u64);
    }
}

impl Decode for u32 {
    #[inline]
    fn decode(d: &mut Dec<'_>) -> Result<Self> {
        u32::try_from(d.r.uvarint()?).map_err(|_| Error::TooLarge { what: "u32" })
    }
}

impl Encode for u64 {
    #[inline]
    fn encode(&self, e: &mut Enc) {
        e.w.uvarint(*self);
    }
}

impl Decode for u64 {
    #[inline]
    fn decode(d: &mut Dec<'_>) -> Result<Self> {
        d.r.uvarint()
    }
}

impl Encode for i64 {
    #[inline]
    fn encode(&self, e: &mut Enc) {
        e.w.ivarint(*self);
    }
}

impl Decode for i64 {
    #[inline]
    fn decode(d: &mut Dec<'_>) -> Result<Self> {
        d.r.ivarint()
    }
}

impl Encode for String {
    #[inline]
    fn encode(&self, e: &mut Enc) {
        e.put_interned(self);
    }
}

impl Decode for String {
    #[inline]
    fn decode(d: &mut Dec<'_>) -> Result<Self> {
        Ok(d.get_interned()?.to_owned())
    }
}

impl<T: Encode> Encode for Option<T> {
    #[inline]
    fn encode(&self, e: &mut Enc) {
        e.put_option(self);
    }
}

impl<T: Decode> Decode for Option<T> {
    #[inline]
    fn decode(d: &mut Dec<'_>) -> Result<Self> {
        d.get_option()
    }
}

impl<T: Encode> Encode for Vec<T> {
    #[inline]
    fn encode(&self, e: &mut Enc) {
        e.put_slice(self);
    }
}

impl<T: Decode> Decode for Vec<T> {
    #[inline]
    fn decode(d: &mut Dec<'_>) -> Result<Self> {
        d.get_vec()
    }
}

impl<A: Encode, B: Encode> Encode for (A, B) {
    #[inline]
    fn encode(&self, e: &mut Enc) {
        self.0.encode(e);
        self.1.encode(e);
    }
}

impl<A: Decode, B: Decode> Decode for (A, B) {
    #[inline]
    fn decode(d: &mut Dec<'_>) -> Result<Self> {
        let a = A::decode(d)?;
        let b = B::decode(d)?;
        Ok((a, b))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalars_round_trip() {
        let mut w = Writer::new();
        w.u8(0xab);
        w.u16(0xbeef);
        w.u32(0xdead_beef);
        w.u64(0x0123_4567_89ab_cdef);
        w.f64(-0.0);
        let v = w.into_vec();
        let mut r = Reader::new(&v);
        assert_eq!(r.u8().unwrap(), 0xab);
        assert_eq!(r.u16().unwrap(), 0xbeef);
        assert_eq!(r.u32().unwrap(), 0xdead_beef);
        assert_eq!(r.u64().unwrap(), 0x0123_4567_89ab_cdef);
        // -0.0 must survive as -0.0, not as 0.0: issue #8697.
        assert!(r.f64().unwrap().is_sign_negative());
        assert!(r.is_empty());
    }

    #[test]
    fn uvarint_round_trips_and_is_short_for_small_values() {
        for v in [0u64, 1, 127, 128, 300, u32::MAX as u64, u64::MAX] {
            let mut w = Writer::new();
            w.uvarint(v);
            let bytes = w.into_vec();
            let mut r = Reader::new(&bytes);
            assert_eq!(r.uvarint().unwrap(), v, "value {v}");
            assert!(r.is_empty());
        }
        let mut w = Writer::new();
        w.uvarint(127);
        assert_eq!(w.pos(), 1);
        w = Writer::new();
        w.uvarint(128);
        assert_eq!(w.pos(), 2);
    }

    #[test]
    fn ivarint_is_short_for_small_negatives() {
        for v in [0i64, -1, 1, -64, 63, i64::MIN, i64::MAX] {
            let mut w = Writer::new();
            w.ivarint(v);
            let bytes = w.into_vec();
            let mut r = Reader::new(&bytes);
            assert_eq!(r.ivarint().unwrap(), v, "value {v}");
        }
        let mut w = Writer::new();
        w.ivarint(-1);
        assert_eq!(w.pos(), 1);
    }

    #[test]
    fn overlong_varint_is_rejected_not_looped() {
        // Eleven continuation bytes: must be an error, not an infinite loop
        // and not a silent wrap.
        let bytes = [0x80u8; 11];
        let mut r = Reader::new(&bytes);
        assert!(matches!(r.uvarint(), Err(Error::BadVarint { .. })));
    }

    #[test]
    fn truncated_input_is_an_error_not_a_panic() {
        let bytes = [1u8, 2, 3];
        let mut r = Reader::new(&bytes);
        assert!(matches!(r.u32(), Err(Error::UnexpectedEof { .. })));
        assert_eq!(r.pos(), 0, "a failed read must not advance the cursor");
    }

    #[test]
    fn bounded_len_rejects_an_allocation_bomb() {
        // A four-byte file claiming a table of four billion elements.
        let mut w = Writer::new();
        w.uvarint(4_000_000_000);
        let bytes = w.into_vec();
        let mut r = Reader::new(&bytes);
        assert!(matches!(
            r.bounded_len(),
            Err(Error::UnexpectedEof { .. })
        ));
    }

    #[test]
    fn strings_are_utf8_and_round_trip() {
        let mut w = Writer::new();
        w.str("Σ-syntax ≡ ∀ x → x");
        w.str("");
        let v = w.into_vec();
        let mut r = Reader::new(&v);
        assert_eq!(r.str().unwrap(), "Σ-syntax ≡ ∀ x → x");
        assert_eq!(r.str().unwrap(), "");
    }

    #[test]
    fn bad_utf8_is_rejected() {
        let mut w = Writer::new();
        w.blob(&[0xff, 0xfe]);
        let v = w.into_vec();
        let mut r = Reader::new(&v);
        assert!(matches!(r.str(), Err(Error::BadUtf8 { .. })));
    }

    #[test]
    fn alignment_agrees_between_writer_and_reader() {
        for pre in 0..17usize {
            let mut w = Writer::new();
            w.raw(&vec![0u8; pre]);
            w.align_to(8);
            assert_eq!(w.pos() % 8, 0);
            w.u32(0x1234_5678);
            let v = w.into_vec();
            let mut r = Reader::new(&v);
            r.skip(pre).unwrap();
            r.align_to(8).unwrap();
            assert_eq!(r.u32().unwrap(), 0x1234_5678);
        }
    }

    #[test]
    fn patch_u32_fills_a_reserved_slot() {
        let mut w = Writer::new();
        let slot = w.reserve_u32();
        w.raw(b"body");
        w.patch_u32(slot, 4);
        let v = w.into_vec();
        let mut r = Reader::new(&v);
        assert_eq!(r.u32().unwrap(), 4);
        assert_eq!(r.take(4).unwrap(), b"body");
    }

    #[test]
    fn generic_codecs_round_trip() {
        let mut e = Enc::new();
        e.put(&(7u32, true));
        e.put(&Some(-3i64));
        e.put(&None::<i64>);
        e.put(&vec![1u32, 2, 3]);
        let strings = e.strings.finish();
        let body = e.w.into_vec();
        let table = super::super::strings::StringTable::parse(&strings).unwrap();
        let mut d = Dec::new(Reader::new(&body), table);
        assert_eq!(d.get::<(u32, bool)>().unwrap(), (7, true));
        assert_eq!(d.get::<Option<i64>>().unwrap(), Some(-3));
        assert_eq!(d.get::<Option<i64>>().unwrap(), None);
        assert_eq!(d.get::<Vec<u32>>().unwrap(), vec![1, 2, 3]);
    }
}
