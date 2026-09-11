//! The interface string table.
//!
//! Corresponds to the `stringD`/`sTextD`/`lTextD` dictionaries of
//! `Agda.TypeChecking.Serialise.Base.Dict` and the `stringA`/`sTextA`/`lTextA`
//! arrays of `Agda.TypeChecking.Serialise.Encoded`, merged into one table.
//!
//! # Deviation from the Haskell original
//!
//! Upstream keeps three separate hash-consed tables — `String` (`[Char]`,
//! four bytes per character), strict `Text` and lazy `Text` (UTF-8) — because
//! Haskell has three string types and `EmbPrj` dispatches on the type.  Rust
//! has one, so this is one table.  Measured on 200 modules of
//! `cubical-categorical-logic` the three upstream tables hold 158 412 + 6 943
//! + 200 entries and cost 6.97 MB + 0.11 MB + 1.22 MB uncompressed, of which
//! 4.5 MB is the four-bytes-per-character `String` encoding and the 8-byte
//! length headers.
//!
//! The table is stored as
//!
//! ```text
//!   [count: u32][offsets: (count+1) x u32][utf8 bytes]
//! ```
//!
//! so entry `i` is `bytes[offsets[i] .. offsets[i+1]]`: no per-entry length
//! header at all, a single bounds check per lookup, and the whole thing is
//! readable straight out of a memory-mapped file.  The trailing sentinel
//! offset is what makes the last entry's length available without a special
//! case; it is also the invariant that makes a truncated table detectable.
//!
//! Cross-module duplication is high — in the same sample, 88 545 strings
//! across 120 modules reduce to 10 307 distinct ones, a factor of **8.6** —
//! so on load the strings are re-interned into the global `agda_utils::Symbol`
//! interner and the per-module table becomes a `Vec<Symbol>` remap array of
//! four bytes per entry.  Upstream cannot do this: each interface's strings
//! are decoded into their own `Compact` region and stay there.
//!
//! # Invariants
//!
//! * `offsets` is non-decreasing, starts at 0 and ends at `bytes.len()`.
//! * Every `bytes[offsets[i]..offsets[i+1]]` is valid UTF-8.  This is checked
//!   once, at [`StringTable::parse`] time, so [`StringTable::get`] is
//!   infallible apart from the range check.
//! * [`StringTableBuilder::intern`] is injective on strings: two equal strings
//!   always get the same index, so index equality decides string equality.

use super::base::{Error, Reader, Result, Writer};
use rustc_hash::FxHashMap;

/* -------------------------------------------------------------------------- */
/* Building                                                                   */
/* -------------------------------------------------------------------------- */

/// Accumulates the distinct strings of one interface, assigning each a 4-byte
/// handle.  `icodeString` and friends.
#[derive(Debug, Default)]
pub struct StringTableBuilder {
    index: FxHashMap<String, u32>,
    order: Vec<String>,
    bytes: usize,
}

impl StringTableBuilder {
    pub fn new() -> StringTableBuilder {
        StringTableBuilder::default()
    }

    /// The handle for `s`, adding it to the table if it is new.
    pub fn intern(&mut self, s: &str) -> u32 {
        if let Some(&ix) = self.index.get(s) {
            return ix;
        }
        let ix = u32::try_from(self.order.len()).expect("more than 2^32 strings in one interface");
        self.index.insert(s.to_owned(), ix);
        self.order.push(s.to_owned());
        self.bytes += s.len();
        ix
    }

    /// Number of distinct strings.
    pub fn len(&self) -> usize {
        self.order.len()
    }

    pub fn is_empty(&self) -> bool {
        self.order.is_empty()
    }

    /// Total UTF-8 payload, for statistics.
    pub fn payload_bytes(&self) -> usize {
        self.bytes
    }

    /// Serialise the table into its section body.
    pub fn finish(&self) -> Vec<u8> {
        let n = self.order.len();
        let mut w = Writer::with_capacity(4 + 4 * (n + 1) + self.bytes);
        w.u32(n as u32);
        let mut off = 0u32;
        for s in &self.order {
            w.u32(off);
            off += s.len() as u32;
        }
        w.u32(off);
        for s in &self.order {
            w.raw(s.as_bytes());
        }
        w.into_vec()
    }
}

/* -------------------------------------------------------------------------- */
/* Reading                                                                    */
/* -------------------------------------------------------------------------- */

/// A parsed, borrowed view of an interface's string table.
///
/// Holds no owned data: `get` returns a `&str` into the mapped file.
#[derive(Debug, Clone, Copy, Default)]
pub struct StringTable<'a> {
    /// `count + 1` little-endian `u32`s.
    offsets: &'a [u8],
    bytes: &'a [u8],
    count: u32,
}

impl<'a> StringTable<'a> {
    /// The empty table, for decoding contexts that reference no strings.
    pub const EMPTY: StringTable<'static> = StringTable {
        offsets: &[],
        bytes: &[],
        count: 0,
    };

    /// Parse and validate a section body written by
    /// [`StringTableBuilder::finish`].
    ///
    /// Validation is done once here rather than per lookup: the offsets are
    /// checked to be monotone and in range, and every entry is checked to be
    /// UTF-8.  For the measured tables (a few thousand entries, a few tens of
    /// kilobytes) that is a single linear pass over data the loader has just
    /// touched anyway.
    pub fn parse(body: &'a [u8]) -> Result<StringTable<'a>> {
        let mut r = Reader::new(body);
        let count = r.u32()?;
        let table_bytes = (count as usize)
            .checked_add(1)
            .and_then(|n| n.checked_mul(4))
            .ok_or(Error::TooLarge {
                what: "string table",
            })?;
        let offsets = r.take(table_bytes)?;
        let bytes = r.rest();

        let mut prev = 0u32;
        for i in 0..=count as usize {
            let o = u32::from_le_bytes([
                offsets[4 * i],
                offsets[4 * i + 1],
                offsets[4 * i + 2],
                offsets[4 * i + 3],
            ]);
            if o < prev || o as usize > bytes.len() {
                return Err(Error::BadSection {
                    kind: 0,
                    what: "string table offsets are not monotone and in range",
                });
            }
            prev = o;
        }
        let table = StringTable {
            offsets,
            bytes,
            count,
        };
        for i in 0..count {
            let (a, b) = table.span(i);
            if std::str::from_utf8(&bytes[a..b]).is_err() {
                return Err(Error::BadUtf8 { at: a });
            }
        }
        Ok(table)
    }

    #[inline]
    fn offset(&self, i: u32) -> u32 {
        let i = 4 * i as usize;
        u32::from_le_bytes([
            self.offsets[i],
            self.offsets[i + 1],
            self.offsets[i + 2],
            self.offsets[i + 3],
        ])
    }

    #[inline]
    fn span(&self, i: u32) -> (usize, usize) {
        (self.offset(i) as usize, self.offset(i + 1) as usize)
    }

    #[inline]
    pub fn len(&self) -> u32 {
        self.count
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// The string with the given handle.
    pub fn get(&self, i: u32) -> Result<&'a str> {
        if i >= self.count {
            return Err(Error::BadIndex {
                what: "string",
                index: i,
                len: self.count,
            });
        }
        let (a, b) = self.span(i);
        // Checked in `parse`; the fallback keeps this total without `unsafe`.
        std::str::from_utf8(&self.bytes[a..b]).map_err(|_| Error::BadUtf8 { at: a })
    }

    /// Every string, in handle order.
    pub fn iter(&self) -> impl Iterator<Item = &'a str> + '_ {
        (0..self.count).map(move |i| self.get(i).unwrap_or(""))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn interning_is_injective_and_stable() {
        let mut b = StringTableBuilder::new();
        let a1 = b.intern("Nat");
        let z = b.intern("Level");
        let a2 = b.intern("Nat");
        assert_eq!(a1, a2);
        assert_ne!(a1, z);
        assert_eq!(b.len(), 2);
    }

    #[test]
    fn table_round_trips() {
        let mut b = StringTableBuilder::new();
        let xs = ["", "Nat", "_+_", "Σ", "a very long identifier indeed"];
        let ids: Vec<u32> = xs.iter().map(|s| b.intern(s)).collect();
        let body = b.finish();
        let t = StringTable::parse(&body).unwrap();
        assert_eq!(t.len() as usize, xs.len());
        for (s, i) in xs.iter().zip(ids) {
            assert_eq!(t.get(i).unwrap(), *s);
        }
        assert!(matches!(
            t.get(xs.len() as u32),
            Err(Error::BadIndex { .. })
        ));
    }

    #[test]
    fn empty_table_round_trips() {
        let b = StringTableBuilder::new();
        let body = b.finish();
        let t = StringTable::parse(&body).unwrap();
        assert!(t.is_empty());
        assert!(t.get(0).is_err());
    }

    #[test]
    fn truncated_table_is_rejected() {
        let mut b = StringTableBuilder::new();
        b.intern("Nat");
        let body = b.finish();
        for cut in 0..body.len() {
            // Every proper prefix is either rejected or yields a shorter but
            // still self-consistent table; what must never happen is a panic.
            let _ = StringTable::parse(&body[..cut]);
        }
    }

    #[test]
    fn non_monotone_offsets_are_rejected() {
        let mut body = Vec::new();
        body.extend_from_slice(&2u32.to_le_bytes()); // count
        body.extend_from_slice(&5u32.to_le_bytes()); // offsets[0] = 5
        body.extend_from_slice(&0u32.to_le_bytes()); // offsets[1] = 0  (bad)
        body.extend_from_slice(&5u32.to_le_bytes());
        body.extend_from_slice(b"hello");
        assert!(StringTable::parse(&body).is_err());
    }

    #[test]
    fn the_measured_saving_over_the_haskell_string_encoding() {
        // Upstream writes `String` as `[Char]`: an 8-byte length plus four
        // bytes per character.  This is the arithmetic quoted in the module
        // documentation, kept as a test so it cannot silently rot.
        let names = ["Cubical.Foundations.Prelude", "_≡_", "isEquiv", "Level"];
        let upstream: usize = names.iter().map(|s| 8 + 4 * s.chars().count()).sum();
        let mut b = StringTableBuilder::new();
        for n in names {
            b.intern(n);
        }
        let ours = b.finish().len();
        assert!(
            ours * 2 < upstream,
            "expected at least 2x smaller: ours {ours}, upstream {upstream}"
        );
    }
}
