//! Mirrors `Agda.Termination.CutOff`.
//!
//! How deep the termination checker is allowed to count.  The abstract domain
//! of [`super::order::Order`] records a *relative size* as an integer, and
//! without a bound on that integer the domain is infinite — which would make
//! the call-graph completion in [`super::call_graph`] a fixed-point iteration
//! over an infinite lattice, i.e. not obviously terminating.  Cutting off at
//! depth `c` collapses everything below `-c` to `Unknown` and everything above
//! `c` to `c + 1`, leaving `2c + 3` possible orders and hence finitely many
//! call matrices of a given size.
//!
//! # Deviation from the Haskell original
//!
//! The payload of `CutOff` is a `u32`, not an `Int`.  Upstream enforces
//! non-negativity dynamically, in `fromInteger` (`n >= 0` or
//! `__IMPOSSIBLE__`); `u32` makes the bad value unrepresentable instead,
//! per the rule to port the invariants, not just the types.  [`CutOff::depth`]
//! hands back the `i32` the comparisons in `Order` actually want.
//!
//! The `Num` instance is not reproduced as operator overloading: only
//! `fromInteger` and `(+)` are real (`(*)`, `abs`, `signum`, `negate` are all
//! `__IMPOSSIBLE__` upstream), so they are the inherent methods
//! [`CutOff::new`] and [`CutOff::add`].  Implementing `std::ops::Add` while
//! four sibling operators panic would be a worse API than not implementing
//! the trait at all.

use std::fmt;

/// `Agda.Termination.CutOff.CutOff`.
///
/// Note the variant order: `CutOff c < DontCutOff` for every `c`, matching
/// upstream's derived `Ord`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CutOff {
    /// `CutOff c`, `c >= 0`: record decrease up to and including `c + 1`.
    CutOff(u32),
    /// Do not cut off at all.  The order domain is then infinite; see the
    /// module docs and [`super::call_graph::complete`].
    DontCutOff,
}

/// `defaultCutOff`: termination depth 3.
pub const DEFAULT_CUT_OFF: CutOff = CutOff::CutOff(2);

impl CutOff {
    /// `fromInteger`: `n < 0` is `__IMPOSSIBLE__` upstream, and `None` here.
    pub fn new(n: i64) -> Option<CutOff> {
        u32::try_from(n).ok().map(CutOff::CutOff)
    }

    /// The cut-off depth as a signed integer, for the `-c <= k <= c + 1`
    /// comparisons in [`super::order`].  `None` for [`CutOff::DontCutOff`].
    pub fn depth(self) -> Option<i32> {
        match self {
            CutOff::CutOff(c) => Some(c as i32),
            CutOff::DontCutOff => None,
        }
    }

    /// The `(+)` of upstream's `Num` instance: `DontCutOff` is absorbing.
    ///
    /// Deliberately not `std::ops::Add`; see the module deviation note.
    #[allow(clippy::should_implement_trait)]
    pub fn add(self, other: CutOff) -> CutOff {
        match (self, other) {
            (CutOff::DontCutOff, _) | (_, CutOff::DontCutOff) => CutOff::DontCutOff,
            (CutOff::CutOff(m), CutOff::CutOff(n)) => CutOff::CutOff(m.saturating_add(n)),
        }
    }
}

impl Default for CutOff {
    fn default() -> Self {
        DEFAULT_CUT_OFF
    }
}

impl fmt::Display for CutOff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CutOff::CutOff(k) => write!(f, "{k}"),
            CutOff::DontCutOff => write!(f, "∞"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn negative_cut_offs_are_unrepresentable() {
        assert_eq!(CutOff::new(-1), None);
        assert_eq!(CutOff::new(0), Some(CutOff::CutOff(0)));
    }

    #[test]
    fn dont_cut_off_is_absorbing_for_addition() {
        assert_eq!(CutOff::CutOff(2).add(CutOff::DontCutOff), CutOff::DontCutOff);
        assert_eq!(CutOff::DontCutOff.add(CutOff::CutOff(2)), CutOff::DontCutOff);
        assert_eq!(CutOff::CutOff(2).add(CutOff::CutOff(3)), CutOff::CutOff(5));
    }

    #[test]
    fn cut_off_orders_below_dont_cut_off() {
        assert!(CutOff::CutOff(u32::MAX) < CutOff::DontCutOff);
        assert!(CutOff::CutOff(1) < CutOff::CutOff(2));
    }

    #[test]
    fn the_default_is_termination_depth_three() {
        assert_eq!(DEFAULT_CUT_OFF.depth(), Some(2));
        assert_eq!(CutOff::DontCutOff.depth(), None);
        assert_eq!(DEFAULT_CUT_OFF.to_string(), "2");
        assert_eq!(CutOff::DontCutOff.to_string(), "∞");
    }
}
