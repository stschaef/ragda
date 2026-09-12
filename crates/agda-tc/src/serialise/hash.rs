//! `Agda.Utils.Hash`, re-exported.
//!
//! The implementation moved to [`agda_utils::hash`] because
//! `Agda.Utils.Hash` is an `Agda.Utils.*` module (PORTING.md rule 2) and
//! because `agda-cli`'s import resolver has to hash a module's source text in
//! a build configuration that does not link `agda-tc` at all: `mod imports` is
//! gated on the `scope` feature, `agda-tc` on `typecheck`, and
//! `Imported::source_hash` is a plain field, which rule 3 forbids putting a
//! `#[cfg]` on.  Two copies of a hash function would have been the other way
//! out, and a *second* hash of the same source text that disagreed with the
//! first is precisely the silently-stale-interface failure the module
//! documentation over there calls the worst one this subsystem has.
//!
//! The path `agda_tc::serialise::hash` is kept because the format
//! documentation, `agda-driver`'s invalidation policy and the tests all name
//! it.

pub use agda_utils::hash::{
    combine_hashes, combine_word, full_hash, hash_bytes, hash_string, hash_text, Hash, HASH_SIZE,
};
