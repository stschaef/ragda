//! The 24-byte interface prefix: the part of an `.agdai` file that can be read
//! without decoding anything.
//!
//! Mirrors `InterfacePrefix`, `ifacePrefixSize`, `getInterfacePrefix`,
//! `deserializeHashes` and the version check in `deserializeInterface`
//! (`Agda.TypeChecking.Serialise`).
//!
//! ```text
//!   offset  size  field
//!   0       8     source_hash : u64   iSourceHash
//!   8       8     full_hash   : u64   iFullHash
//!   16      8     format_id   : u64   currentInterfaceVersion
//! ```
//!
//! The layout is byte-for-byte upstream's, deliberately.  `getStoredInterface`
//! opens the interface file, reads the first sixteen bytes and closes it again
//! (`getInterfaceFileHashes`) in order to decide, for every module in the
//! dependency cone, whether the cached interface is still current.  On a warm
//! run of a large development that probe happens hundreds of times and must
//! not touch the body.  Keeping the layout identical means the probe is one
//! 16-byte read at offset 0, exactly as upstream, and that a tool written for
//! one implementation can at least tell the two apart.
//!
//! # Deviation from the Haskell original
//!
//! `currentInterfaceVersion` is a hand-bumped decimal date stamp:
//!
//! ```haskell
//! currentInterfaceVersion :: Word64
//! currentInterfaceVersion = 20260829 * 10 + 0
//! ```
//!
//! There is no hash of the compiler version, of the option set, or of the
//! serialisation instances — the invariant is maintained by the banner comment
//! at the top of `Serialise.hs` telling the developer to bump it in the same
//! patch.  Consequently upstream's format has no cross-version stability
//! whatsoever; the `.agdai` files in this machine's library checkouts carry
//! `202603220` while the current master source says `202608290`, five months
//! and one incompatible format apart.
//!
//! [`FORMAT_ID`] therefore lives in a numeric range upstream's date stamps
//! cannot reach (they are bounded by `99991231 * 10 + 9 < 2^30`), so:
//!
//! * upstream Agda reading one of our files sees an unknown version and treats
//!   it exactly as a corrupt file — `Nothing`, re-type-check — which is the
//!   already-tested path it takes for any older Agda's interfaces;
//! * we do the same with theirs.
//!
//! The two implementations can therefore share a source tree and a `_build`
//! directory without either of them ever misreading the other's bytes.  Each
//! simply overwrites the other's interface for a module when it checks it.
//!
//! # Invariants
//!
//! * The prefix is written *uncompressed*, whatever the body does.  Upstream
//!   relies on this in `serializeEncodedInterface`; so does the cheap probe.
//! * `full_hash` in the prefix equals
//!   [`super::hash::full_hash`]`(source_hash, imported module hashes)` of the
//!   interface in the body.  `writeInterface` computes it from the interface
//!   it is about to write, so the file is self-consistent by construction; a
//!   file where they disagree is corrupt and must be rejected.

use super::base::{Error, Reader, Result, Writer};
use super::hash::{Hash, HASH_SIZE};

/// `ifaceVersionSize`.
pub const FORMAT_ID_SIZE: usize = std::mem::size_of::<u64>();

/// `ifacePrefixSize`.
pub const PREFIX_SIZE: usize = 2 * HASH_SIZE + FORMAT_ID_SIZE;

/// The number of leading bytes [`probe_hashes`] needs.
pub const HASH_PROBE_SIZE: usize = 2 * HASH_SIZE;

/// This port's `currentInterfaceVersion`.
///
/// The high 32 bits spell `RAGD` (this port's interfaces), the low 32 bits are
/// the format revision.  **Bump the low half in the same commit as any change
/// to the on-disk layout**, exactly as the banner in `Serialise.hs` demands;
/// every existing interface then reads as stale and is rebuilt, which is the
/// only safe response to a layout change.
pub const FORMAT_ID: u64 = 0x5241_4744_0000_0008;

/// The largest value upstream's date-stamp scheme can produce, `99991231*10+9`.
/// Kept as a named constant so the disjointness argument above is checkable.
pub const UPSTREAM_VERSION_CEILING: u64 = 999_912_319;

/// `InterfacePrefix`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InterfacePrefix {
    /// `iSourceHash`: the hash of the module's own source text.
    pub source_hash: Hash,
    /// `iFullHash`: the hash of the module's whole dependency cone.
    pub full_hash: Hash,
    /// [`FORMAT_ID`] at the time the file was written.
    pub format_id: u64,
}

impl InterfacePrefix {
    /// `getInterfacePrefix`.
    pub fn new(source_hash: Hash, full_hash: Hash) -> InterfacePrefix {
        InterfacePrefix {
            source_hash,
            full_hash,
            format_id: FORMAT_ID,
        }
    }

    pub fn write(&self, w: &mut Writer) {
        debug_assert_eq!(w.pos(), 0, "the prefix must be at offset 0");
        w.u64(self.source_hash);
        w.u64(self.full_hash);
        w.u64(self.format_id);
    }

    pub fn to_bytes(&self) -> [u8; PREFIX_SIZE] {
        let mut out = [0u8; PREFIX_SIZE];
        out[0..8].copy_from_slice(&self.source_hash.to_le_bytes());
        out[8..16].copy_from_slice(&self.full_hash.to_le_bytes());
        out[16..24].copy_from_slice(&self.format_id.to_le_bytes());
        out
    }

    /// Read the prefix without checking the format id.
    pub fn read(r: &mut Reader<'_>) -> Result<InterfacePrefix> {
        Ok(InterfacePrefix {
            source_hash: r.u64()?,
            full_hash: r.u64()?,
            format_id: r.u64()?,
        })
    }

    /// Read the prefix and reject a foreign or outdated format.
    ///
    /// This is the check `deserializeInterface` makes before it will even try
    /// to decompress:
    ///
    /// ```haskell
    /// if ver /= currentInterfaceVersion then decompressionError else ...
    /// ```
    pub fn read_checked(r: &mut Reader<'_>) -> Result<InterfacePrefix> {
        let p = InterfacePrefix::read(r)?;
        if p.format_id != FORMAT_ID {
            return Err(Error::WrongFormat {
                found: p.format_id,
                expected: FORMAT_ID,
            });
        }
        Ok(p)
    }

    /// Was this file written by an upstream Haskell Agda?
    ///
    /// Only used to make the `-v import.iface:5` message say so instead of
    /// "corrupt"; the decision is the same either way.
    pub fn looks_like_upstream(&self) -> bool {
        self.format_id > 0 && self.format_id <= UPSTREAM_VERSION_CEILING
    }
}

/// `deserializeHashes`: read `(iSourceHash, iFullHash)` from the first sixteen
/// bytes of an interface file, without a format check and without touching the
/// body.
///
/// Upstream does not check the version here either, and for the same reason:
/// the caller is going to compare these against hashes it already has, and a
/// mismatch — including the mismatch caused by garbage from a foreign format —
/// leads to a reload, which *does* check the format.  Returning `None` for a
/// short file mirrors `deserializeHashes` catching the `ErrorCall`.
pub fn probe_hashes(head: &[u8]) -> Option<(Hash, Hash)> {
    if head.len() < HASH_PROBE_SIZE {
        return None;
    }
    let mut r = Reader::new(&head[..HASH_PROBE_SIZE]);
    Some((r.u64().ok()?, r.u64().ok()?))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prefix_round_trips() {
        let p = InterfacePrefix::new(0xdead_beef_1234_5678, 0x0102_0304_0506_0708);
        let mut w = Writer::new();
        p.write(&mut w);
        let bytes = w.into_vec();
        assert_eq!(bytes.len(), PREFIX_SIZE);
        assert_eq!(bytes, p.to_bytes());
        let mut r = Reader::new(&bytes);
        assert_eq!(InterfacePrefix::read_checked(&mut r).unwrap(), p);
    }

    #[test]
    fn probe_reads_only_the_hashes() {
        let p = InterfacePrefix::new(11, 22);
        let bytes = p.to_bytes();
        // Deliberately hand the probe *only* the sixteen bytes an
        // `openBinaryFile`/`hGetSome` would have read.
        assert_eq!(probe_hashes(&bytes[..HASH_PROBE_SIZE]), Some((11, 22)));
        assert_eq!(probe_hashes(&bytes[..8]), None);
        assert_eq!(probe_hashes(&[]), None);
    }

    #[test]
    fn a_foreign_format_is_rejected_not_misread() {
        // An upstream file: two hashes then `20260829 * 10 + 0`.
        let mut w = Writer::new();
        w.u64(1);
        w.u64(2);
        w.u64(20_260_829 * 10);
        let bytes = w.into_vec();
        let mut r = Reader::new(&bytes);
        let err = InterfacePrefix::read_checked(&mut r).unwrap_err();
        assert!(matches!(err, Error::WrongFormat { .. }));
        // ... but the cheap probe still yields the hashes, as upstream's does.
        assert_eq!(probe_hashes(&bytes), Some((1, 2)));
        let mut r = Reader::new(&bytes);
        assert!(InterfacePrefix::read(&mut r).unwrap().looks_like_upstream());
    }

    #[test]
    fn our_format_id_cannot_collide_with_an_upstream_date_stamp() {
        // Upstream's scheme is `YYYYMMDD * 10 + n` with n < 10, so it is
        // bounded by 99991231 * 10 + 9.  Ours must be above that forever.
        assert!(FORMAT_ID > UPSTREAM_VERSION_CEILING);
        assert!(!InterfacePrefix::new(0, 0).looks_like_upstream());
    }

    #[test]
    fn a_truncated_prefix_is_an_error() {
        let mut r = Reader::new(&[0u8; 17]);
        assert!(InterfacePrefix::read(&mut r).is_err());
    }
}
