//! Mirrors `Agda.Utils.SemiRing`.
//!
//! Semirings (<https://en.wikipedia.org/wiki/Semiring>) — the algebraic
//! structure the termination checker's call matrices are built on: `oplus`
//! combines two possible call behaviours (take the worse), `otimes`
//! sequences them along a call chain, and `ostar` (via [`StarSemiRing`]) is
//! the transitive closure used to detect a call graph reaching a fixed
//! point.
//!
//! # Deviation from the Haskell original
//!
//! Method names keep their Haskell spelling (`ozero`, `oone`, `oplus`,
//! `otimes`, `ostar`) rather than being translated to `zero`/`one`/`add`/
//! `mul`/`star`: this crate does not otherwise define a ring-like trait for
//! numeric types, so there is no name clash to avoid, and keeping the exact
//! spelling lets a reader grep across the two trees.

/// `Agda.Utils.SemiRing.SemiRing`.
pub trait SemiRing: Sized {
    /// `ozero`.
    fn ozero() -> Self;
    /// `oone`.
    fn oone() -> Self;
    /// `oplus`.
    fn oplus(&self, other: &Self) -> Self;
    /// `otimes`.
    fn otimes(&self, other: &Self) -> Self;
}

impl SemiRing for () {
    fn ozero() -> Self {}
    fn oone() -> Self {}
    fn oplus(&self, _other: &Self) -> Self {}
    fn otimes(&self, _other: &Self) -> Self {}
}

impl<A: SemiRing + Clone> SemiRing for Option<A> {
    fn ozero() -> Self {
        None
    }
    fn oone() -> Self {
        Some(A::oone())
    }
    fn oplus(&self, other: &Self) -> Self {
        match (self, other) {
            (None, y) => y.clone(),
            (x, None) => x.clone(),
            (Some(x), Some(y)) => Some(x.oplus(y)),
        }
    }
    fn otimes(&self, other: &Self) -> Self {
        match (self, other) {
            (Some(x), Some(y)) => Some(x.otimes(y)),
            _ => None,
        }
    }
}

/// Star semirings (<https://en.wikipedia.org/wiki/Semiring#Star_semirings>):
/// `Agda.Utils.SemiRing.StarSemiRing`.
pub trait StarSemiRing: SemiRing {
    /// `ostar`.
    fn ostar(&self) -> Self;
}

impl StarSemiRing for () {
    fn ostar(&self) -> Self {}
}

impl<A: StarSemiRing + Clone> StarSemiRing for Option<A> {
    fn ostar(&self) -> Self {
        match self {
            None => Self::oone(),
            Some(x) => Some(x.ostar()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unit_semiring_collapses_everything() {
        assert_eq!((), {
            let _: () = <()>::ozero();
            ().oplus(&<()>::oone())
        });
        assert_eq!((), ().otimes(&()));
        assert_eq!((), ().ostar());
    }

    #[test]
    fn option_otimes_is_none_if_either_side_is_none() {
        assert_eq!(Some(()).otimes(&None), None);
        assert_eq!(None::<()>.otimes(&Some(())), None);
        assert_eq!(Some(()).otimes(&Some(())), Some(()));
    }

    #[test]
    fn option_ostar_of_none_is_oone() {
        assert_eq!(Option::<()>::None.ostar(), Some(()));
    }
}
