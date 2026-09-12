//! `Agda.Termination.*`: the size-change termination checker.
//!
//! The pipeline, and the module that owns each stage:
//!
//! | stage | module | upstream |
//! |---|---|---|
//! | how deep we may count | [`cut_off`] | `Agda.Termination.CutOff` |
//! | the semiring *value* the matrices live over | [`semiring`] | `Agda.Termination.Semiring` |
//! | the abstract domain of relative sizes | [`order`] | `Agda.Termination.Order` |
//! | sparse matrices over that domain | [`sparse_matrix`] | `Agda.Termination.SparseMatrix` |
//! | call matrices, and antichains of them | [`call_matrix`] | `Agda.Termination.CallMatrix` |
//! | the call graph and its completion | [`call_graph`] | `Agda.Termination.CallGraph` |
//! | the termination criterion | [`termination`] | `Agda.Termination.Termination` |
//!
//! Everything here is a pure data structure over types that already exist:
//! it can be built and tested on hand-written call graphs without a type
//! checker, which is why it lands before the code that produces those call
//! graphs.
//!
//! # Not yet ported
//!
//! * `Agda.Termination.TermCheck` — extracts call matrices from clause
//!   left-hand sides.  Needs `Agda.TypeChecking.Rules.LHS` (patterns,
//!   `DeBruijnPattern`, `Telescope`) and `Agda.Termination.Monad`'s `TerM`
//!   reader/writer stack.  When it lands it should produce
//!   [`termination::Undecided::CallMatrixNotComputable`] rather than a
//!   made-up matrix for any clause it cannot analyse.
//! * `Agda.Termination.Monad` — the `TerM` monad; it is `TCM` plus a reader
//!   environment, so it belongs with the monad stack, not here.
//! * `Agda.Termination.RecCheck` — deciding which formally-mutual functions
//!   are actually recursive.  Its graph half is here already
//!   ([`call_graph::Graph::sccs`], [`call_graph::Graph::cyclic_sccs`]); the
//!   rest reads and mutates the signature (`getConstInfo`, `clauseRecursive`,
//!   `funTerminates`) and needs `monad::*`.
//!
//! # Soundness
//!
//! Reporting a program terminating when it does not is unsound, and upstream
//! treats a termination failure as a fatal error.  The bias throughout is
//! therefore towards `Unknown`/"no information", which can only *reject* more
//! programs:  [`order::Order::Unknown`] is the zero of the semiring, an
//! unanalysable clause contributes `Unknown`s, and "we ran out of budget" is
//! its own variant of [`termination::TerminationResult`] rather than a
//! silent pass.  See that type's docs.

pub mod call_graph;
pub mod call_matrix;
pub mod cut_off;
pub mod monad;
pub mod order;
pub mod rec_check;
pub mod semiring;
pub mod sparse_matrix;
pub mod term_check;
#[allow(clippy::module_inception)]
pub mod termination;

pub use cut_off::{CutOff, DEFAULT_CUT_OFF};
pub use order::Order;
pub use term_check::{BlockVerdict, TerminationError, TerminationPolicy, term_mutual};
pub use termination::{GuardednessHelps, TerminationResult, Terminates, Undecided, terminates};

/// A tiny deterministic generator, standing in for QuickCheck's `Arbitrary`.
///
/// The workspace has no property-testing dependency (no `proptest`, no
/// `quickcheck`), and adding one to `Cargo.toml` is outside this module's
/// ownership.  The upstream QuickCheck properties in
/// `test/Internal/Termination/*` are ported as loops over this generator
/// instead: fixed seeds, so a failure is reproducible without a shrinking
/// framework, and enough iterations that the search space of the relevant
/// properties (which are all over `Order`, a 3-to-11 element domain, and
/// matrices of dimension < 5) is covered many times over.
#[cfg(test)]
pub(crate) mod tests_support {
    /// xorshift64; not cryptographic, and deliberately not seeded from the
    /// clock — a flaky property test that cannot be reproduced is worse than
    /// no property test.
    pub(crate) struct Rng(u64);

    impl Rng {
        pub(crate) fn new(seed: u64) -> Rng {
            // The constant keeps `Rng::new(0)` from producing the fixed point
            // of xorshift.
            Rng(seed ^ 0x9E37_79B9_7F4A_7C15)
        }

        fn next_u64(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }

        /// Uniform-ish in `0..n`; `0` for `n == 0`.
        pub(crate) fn u32_below(&mut self, n: u32) -> u32 {
            if n == 0 { 0 } else { (self.next_u64() % u64::from(n)) as u32 }
        }

        /// Uniform-ish in `lo..=hi`.
        pub(crate) fn i64_in(&mut self, lo: i64, hi: i64) -> i64 {
            debug_assert!(lo <= hi);
            let span = (hi - lo + 1) as u64;
            lo + (self.next_u64() % span) as i64
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn the_generator_is_deterministic_and_in_range() {
            let a: Vec<u32> = (0..20).scan(Rng::new(4), |r, _| Some(r.u32_below(10))).collect();
            let b: Vec<u32> = (0..20).scan(Rng::new(4), |r, _| Some(r.u32_below(10))).collect();
            assert_eq!(a, b);
            assert!(a.iter().all(|x| *x < 10));
            assert!(a.iter().any(|x| *x != a[0]), "generator is constant");
            let mut r = Rng::new(0);
            for _ in 0..100 {
                let x = r.i64_in(-3, 3);
                assert!((-3..=3).contains(&x));
            }
        }
    }
}
