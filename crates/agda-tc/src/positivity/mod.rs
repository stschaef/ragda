//! `Agda.TypeChecking.Positivity.*`: the strict-positivity and polarity
//! checker.
//!
//! Only [`occurrence`] — the lattice of subterm occurrences and the occurrence
//! graph's nodes and edges — is ported so far. `Agda.TypeChecking.Positivity`
//! itself (the checker that builds and closes the graph) is Wave 4.
//!
//! # Dialect note
//!
//! Mikan deletes polarity wholesale (`docs/TYPECHECKER-DESIGN.md` §7), so this
//! subtree is meant to be gateable behind a Cargo feature: nothing in
//! [`occurrence`] depends on any other `agda_tc` module, so
//! `#[cfg(feature = "polarity")] pub mod positivity;` in `lib.rs` is a
//! one-line change that compiles.
//!
//! One caveat for whoever adds that feature: [`occurrence::Occurrence`] itself
//! must stay *ungated*, because `Definition`'s `defArgOccurrences` in
//! `monad::base` holds a list of them, and `PORTING.md` rule 3 forbids a
//! `#[cfg]` on a struct field. So the gate belongs on the checker
//! (`Rules/Positivity`), and `Occurrence` should be re-exported unconditionally
//! if the rest of the subtree is cut. Everything else here — [`occurrence::OccursPath`],
//! [`occurrence::OccursWhere`], [`occurrence::Node`], [`occurrence::Edge`] —
//! is used only by the checker and can go with it.

pub mod occurrence;
