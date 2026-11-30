//! Free-variable annotations on argument info.

use super::basics::Nat;
use super::support::Null;
use crate::position::KillRange;
use std::collections::BTreeSet;

/// The de Bruijn indices occurring free in a term, when known.
///
/// # Deviation from the Haskell original
///
/// `KnownFVs` upstream holds an `Agda.Utils.VarSet` (an `IntSet`).  That module
/// is not ported yet, so the payload is a `BTreeSet<Nat>`, which has the same
/// interface for the operations used here (union, singleton, null) and the same
/// ordered semantics.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum FreeVariables {
    UnknownFVs,
    KnownFVs(BTreeSet<Nat>),
}

impl FreeVariables {
    /// `UnknownFVs` is absorbing; known sets are unioned.
    pub fn append(self, other: FreeVariables) -> FreeVariables {
        match (self, other) {
            (FreeVariables::UnknownFVs, _) | (_, FreeVariables::UnknownFVs) => {
                FreeVariables::UnknownFVs
            }
            (FreeVariables::KnownFVs(a), FreeVariables::KnownFVs(b)) => {
                FreeVariables::KnownFVs(a.union(&b).copied().collect())
            }
        }
    }
}

/// `mempty`: no free variables at all.
impl Default for FreeVariables {
    fn default() -> Self {
        FreeVariables::KnownFVs(BTreeSet::new())
    }
}

impl Null for FreeVariables {
    fn null(&self) -> bool {
        match self {
            FreeVariables::UnknownFVs => false,
            FreeVariables::KnownFVs(s) => s.is_empty(),
        }
    }
}

impl KillRange for FreeVariables {
    fn kill_range(self) -> Self {
        self
    }
}

/// `unknownFreeVariables`.
pub fn unknown_free_variables() -> FreeVariables {
    FreeVariables::UnknownFVs
}

/// `noFreeVariables`.
pub fn no_free_variables() -> FreeVariables {
    FreeVariables::default()
}

/// `oneFreeVariable`.
pub fn one_free_variable(i: Nat) -> FreeVariables {
    FreeVariables::KnownFVs(BTreeSet::from([i]))
}

/// `freeVariablesFromList`.
pub fn free_variables_from_list(xs: impl IntoIterator<Item = Nat>) -> FreeVariables {
    FreeVariables::KnownFVs(xs.into_iter().collect())
}

/// A lens to access the `FreeVariables` attribute in data structures.
pub trait LensFreeVariables {
    fn get_free_variables(&self) -> FreeVariables;

    fn map_free_variables(&mut self, f: impl FnOnce(FreeVariables) -> FreeVariables);

    fn set_free_variables(&mut self, fv: FreeVariables) {
        self.map_free_variables(|_| fv);
    }
}

impl LensFreeVariables for FreeVariables {
    fn get_free_variables(&self) -> FreeVariables {
        self.clone()
    }
    fn map_free_variables(&mut self, f: impl FnOnce(FreeVariables) -> FreeVariables) {
        *self = f(self.clone());
    }
}

/// `hasNoFreeVariables`: note that this is *false* when the free variables are
/// unknown.
pub fn has_no_free_variables<A: LensFreeVariables>(x: &A) -> bool {
    match x.get_free_variables() {
        FreeVariables::UnknownFVs => false,
        FreeVariables::KnownFVs(fv) => fv.is_empty(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unknown_is_absorbing_and_the_empty_set_is_the_unit() {
        let one = one_free_variable(1);
        assert_eq!(
            unknown_free_variables().append(one.clone()),
            FreeVariables::UnknownFVs
        );
        assert_eq!(
            one.clone().append(unknown_free_variables()),
            FreeVariables::UnknownFVs
        );
        assert_eq!(no_free_variables().append(one.clone()), one);
        assert_eq!(one.clone().append(no_free_variables()), one);
    }

    #[test]
    fn union_of_known_variables() {
        let a = free_variables_from_list([0, 2]);
        let b = free_variables_from_list([2, 5]);
        assert_eq!(a.append(b), free_variables_from_list([0, 2, 5]));
    }

    #[test]
    fn unknown_free_variables_are_not_no_free_variables() {
        assert!(has_no_free_variables(&no_free_variables()));
        assert!(!has_no_free_variables(&unknown_free_variables()));
        assert!(!has_no_free_variables(&one_free_variable(0)));
        assert!(no_free_variables().null());
        assert!(!unknown_free_variables().null());
    }
}
