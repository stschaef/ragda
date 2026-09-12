//! Mirrors `Agda.Utils.Hash`.
//!
//! Interfaces are invalidated by content hash, not by time stamp — the module
//! header in the Haskell sources says so in as many words:
//!
//! > Instead of checking time-stamps we compute a hash of the module source
//! > and store it in the interface file.
//!
//! Three hashes matter, and they are the whole of interface invalidation
//! apart from the options check:
//!
//! * [`hash_text`] of the source text is `iSourceHash`;
//! * [`combine_hashes`] of `iSourceHash : map snd iImportedModules` is
//!   `iFullHash`, which is therefore a hash of the module's whole dependency
//!   cone;
//! * [`hash_string`] of a dotted module name is `ModuleNameHash`, which
//!   participates in `NameId` and so in the identity of every definition.
//!
//! # Deviation from the Haskell original
//!
//! Upstream's `hashByteString` is a byte-at-a-time fold of `Data.Hash`'s
//! `combine`, and `hashString` is `Data.Digest.Murmur64`.  We keep the *types*
//! (`Hash = Word64`) and the *algebra* (`combineHashes` is an ordered fold
//! starting from the hash of a zero byte, so permuting the imports changes the
//! full hash), but not the bit-level algorithm, for three reasons:
//!
//! 1. Nothing compares these hashes across implementations.  They appear only
//!    inside our own `.agdai` files, which upstream rejects on the format word
//!    anyway (see `agda_tc::serialise::prefix`).
//! 2. A byte-at-a-time fold is both slower and weaker than a block hash on the
//!    multi-megabyte source texts that `hashText` is applied to.
//! 3. A collision here is not a wrong answer, it is a *silently stale
//!    interface* — the worst failure mode this subsystem has.  It is worth a
//!    hash with real avalanche.
//!
//! The mixing primitive is the same folded 128-bit multiply that upstream's
//! own `Agda.Utils.Hash.combineWord` uses:
//!
//! ```haskell
//! combineWord x y = foldedMul (xor x y) factor where
//!   foldedMul (W# x) (W# y) = case timesWord2# x y of (# hi, lo #) -> W# (xor# hi lo)
//! ```
//!
//! so this is upstream's primitive with a block loop and a finaliser around
//! it rather than a different idea.
//!
//! # Invariants
//!
//! * [`hash_text`] is a pure function of the byte content: same bytes, same
//!   hash, on every platform and in every build.  If this ever stops holding,
//!   every interface in existence becomes stale — which is *safe* (they get
//!   re-checked) but expensive, so treat a change here as a format change and
//!   bump `agda_tc::serialise::prefix::FORMAT_ID`.
//! * [`combine_hashes`] is order-sensitive.  `iImportedModules` is built from
//!   `Set.toAscList`, so the order is canonical and the full hash is stable
//!   across runs.

/// `type Hash = Word64`.
pub type Hash = u64;

/// `hashSize`.
pub const HASH_SIZE: usize = std::mem::size_of::<Hash>();

/// The multiplier from `Agda.Utils.Hash.factor` (64-bit branch): the odd
/// 64-bit approximation of the golden ratio.
const FACTOR: u64 = 11_400_714_819_323_198_549;

/// Two further odd constants, used to keep the block loop's two lanes from
/// being symmetric.  Any odd values would do; these are the 64-bit truncations
/// of the fractional parts of sqrt(2) and sqrt(3).
const SECRET1: u64 = 0x6a09_e667_f3bc_c908;
const SECRET2: u64 = 0xbb67_ae85_84ca_a73b;

/// `foldedMul (xor x y) factor` from `Agda.Utils.Hash.combineWord`,
/// generalised to take the multiplier as an argument.
#[inline]
fn folded_mul(a: u64, b: u64) -> u64 {
    let r = (a as u128).wrapping_mul(b as u128);
    (r as u64) ^ ((r >> 64) as u64)
}

/// `combineWord`, verbatim.
#[inline]
pub fn combine_word(x: u64, y: u64) -> u64 {
    folded_mul(x ^ y, FACTOR)
}

/// Final avalanche: without it, `folded_mul` leaves the low bits of short
/// inputs under-mixed and the hash table degenerates on structured keys.
#[inline]
fn finish(mut h: u64, len: u64) -> u64 {
    h = folded_mul(h ^ len, SECRET1);
    folded_mul(h, SECRET2)
}

#[inline]
fn read_u64(b: &[u8]) -> u64 {
    let mut a = [0u8; 8];
    a.copy_from_slice(&b[..8]);
    u64::from_le_bytes(a)
}

/// `hashByteString`.
pub fn hash_bytes(bytes: &[u8]) -> Hash {
    let mut h = SECRET1 ^ FACTOR;
    let mut rest = bytes;
    while rest.len() >= 16 {
        let a = read_u64(rest);
        let b = read_u64(&rest[8..]);
        h = folded_mul(a ^ SECRET2, b ^ h);
        rest = &rest[16..];
    }
    if !rest.is_empty() {
        // Zero-pad the tail into a fixed buffer.  Padding is unambiguous
        // because the length is folded in by `finish`.
        let mut tail = [0u8; 16];
        tail[..rest.len()].copy_from_slice(rest);
        let a = read_u64(&tail);
        let b = read_u64(&tail[8..]);
        h = folded_mul(a ^ SECRET2, b ^ h);
    }
    finish(h, bytes.len() as u64)
}

/// `hashText`: the hash of a module's source, stored as `iSourceHash`.
#[inline]
pub fn hash_text(text: &str) -> Hash {
    hash_bytes(text.as_bytes())
}

/// `hashString`: the hash used for `ModuleNameHash`, i.e. for the module
/// component of every `NameId`.
#[inline]
pub fn hash_string(s: &str) -> Hash {
    hash_bytes(s.as_bytes())
}

/// `combineHashes`.
///
/// An ordered left fold, starting — as upstream does — from the hash of a
/// single zero byte rather than from zero, so that `combineHashes []` is not
/// `0` and an empty import list is distinguishable from a missing one.
pub fn combine_hashes(hs: &[Hash]) -> Hash {
    let mut acc = hash_bytes(&[0u8]);
    for &h in hs {
        acc = combine_word(acc, folded_mul(h, FACTOR));
    }
    acc
}

/// `iFullHash i = combineHashes $ iSourceHash i : map snd (iImportedModules i)`.
///
/// This is the hash an importer checks: it changes if the module's own source
/// changes *or* if anything in its dependency cone changes, because each
/// import contributes its own full hash.
pub fn full_hash(source_hash: Hash, imported: impl IntoIterator<Item = Hash>) -> Hash {
    let mut v = Vec::new();
    v.push(source_hash);
    v.extend(imported);
    combine_hashes(&v)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hashing_is_deterministic() {
        assert_eq!(hash_text("module M where"), hash_text("module M where"));
        assert_eq!(hash_bytes(&[]), hash_bytes(&[]));
    }

    #[test]
    fn distinct_inputs_get_distinct_hashes() {
        // A corpus shaped like the strings this is actually applied to.
        let mut seen = std::collections::HashSet::new();
        let mut n = 0;
        for a in ["Cubical", "Data", "Agda", "Relation", "Algebra"] {
            for b in ["Foundations", "List", "Base", "Properties", "Core"] {
                for c in ["Prelude", "Everything", "Id", "Sigma", "Univalence"] {
                    for suffix in ["", "'", "₁", ".Base"] {
                        let s = format!("{a}.{b}.{c}{suffix}");
                        assert!(seen.insert(hash_string(&s)), "collision on {s}");
                        n += 1;
                    }
                }
            }
        }
        assert_eq!(n, 500);
    }

    #[test]
    fn single_byte_changes_avalanche() {
        // Flip one bit of a realistic source text; at least a quarter of the
        // output bits should change.  A byte-at-a-time `combine` fold does not
        // pass this for a flip near the end of a long input, which is the
        // reason for the deviation documented above.
        let base = "module M where\n  data Nat : Set where\n    zero : Nat\n    suc : Nat -> Nat\n";
        let h0 = hash_text(base);
        let mut worst = 64;
        for i in 0..base.len() {
            let mut bytes = base.as_bytes().to_vec();
            bytes[i] ^= 1;
            let h1 = hash_bytes(&bytes);
            let d = (h0 ^ h1).count_ones();
            worst = worst.min(d);
        }
        assert!(worst >= 16, "worst-case avalanche was only {worst} bits");
    }

    #[test]
    fn length_is_folded_in_so_zero_padding_is_unambiguous() {
        assert_ne!(hash_bytes(b"a"), hash_bytes(b"a\0"));
        assert_ne!(hash_bytes(b""), hash_bytes(b"\0"));
    }

    #[test]
    fn combine_hashes_is_order_sensitive() {
        let a = hash_text("A");
        let b = hash_text("B");
        assert_ne!(combine_hashes(&[a, b]), combine_hashes(&[b, a]));
        assert_ne!(combine_hashes(&[]), 0);
        assert_ne!(combine_hashes(&[a]), a);
    }

    #[test]
    fn full_hash_tracks_the_whole_cone() {
        let src = hash_text("module M where");
        let dep1 = 0x1234_5678_9abc_def0;
        let dep2 = 0x0fed_cba9_8765_4321;
        let h = full_hash(src, [dep1, dep2]);
        // Changing the source changes it.
        assert_ne!(h, full_hash(hash_text("module M where "), [dep1, dep2]));
        // Changing any dependency changes it: this is what makes a stale
        // transitive import detectable without re-reading the whole cone.
        assert_ne!(h, full_hash(src, [dep1 + 1, dep2]));
        assert_ne!(h, full_hash(src, [dep1, dep2 + 1]));
        // Dropping a dependency changes it.
        assert_ne!(h, full_hash(src, [dep1]));
    }

    #[test]
    fn long_inputs_are_handled() {
        // `hashText` is applied to whole source files; the biggest module in
        // the measured corpus is a few hundred kilobytes.
        let big: String = std::iter::repeat("open import Cubical.Foundations.Prelude\n")
            .take(20_000)
            .collect();
        let h = hash_text(&big);
        let mut other = big.clone();
        other.push('x');
        assert_ne!(h, hash_text(&other));
    }
}
