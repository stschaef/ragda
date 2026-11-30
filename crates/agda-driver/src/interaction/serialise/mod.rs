//! Interface files: the container lives in `agda_tc::serialise`, the *policy*
//! lives here.
//!
//! # Where the format lives, and why it is not here
//!
//! Two halves of this subsystem were written in parallel: the container
//! (prefix, section directory, string table, hashing, arena images) under
//! `Agda.Interaction.*`, and the payload (`Definition`/`Signature` encoding,
//! the shared-region layout, the refusals) under
//! `Agda.TypeChecking.Serialise`.  They are now one format, and it lives in
//! `agda_tc::serialise`, for two reasons:
//!
//! 1. **The module tree is mirrored.** `Agda.TypeChecking.Serialise.Base` and
//!    `Agda.TypeChecking.Serialise.Instances.Common` are `Agda.TypeChecking.*`
//!    modules; they belong in `agda-tc`.  Only the *decision procedure* —
//!    `Agda.Interaction.Imports.getStoredInterface` and friends — is an
//!    `Agda.Interaction.*` module, and that is [`invalidation`].
//! 2. **The dependency direction.** `agda-driver` depends on `agda-tc`, not
//!    the other way round, and the encoder has to reach the term arena.  A
//!    container above the arena cannot be used by the code that serialises it.
//!
//! The container modules are re-exported here so that the paths this crate
//! already used keep working.

pub use agda_tc::serialise::{base, hash, image, instances, prefix, section, strings};

pub mod invalidation;
