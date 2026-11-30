//! The unique identifiers: names, metas, problems, opaque blocks and
//! interaction points.

use super::basics::Nat;
use super::pretty::{text_non_empty, Doc, Pretty};
use super::support::Null;
use crate::position::KillRange;
use crate::top_level_module_name::boot::ModuleNameHash;

/* -------------------------------------------------------------------------- */
/* NameId                                                                     */
/* -------------------------------------------------------------------------- */

/// The unique identifier of a name, together with the top-level module it was
/// created in.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct NameId(pub u64, pub ModuleNameHash);

impl NameId {
    /// `NameId n h`, spelled as a function for call sites that read better.
    pub const fn new(id: u64, module: ModuleNameHash) -> NameId {
        NameId(id, module)
    }

    /// `empty` of the `Null` instance: counter 0 in the absent module.
    pub const EMPTY: NameId = NameId(0, ModuleNameHash::NONE);

    /// The per-module counter.
    #[inline]
    pub const fn id(self) -> u64 {
        self.0
    }

    /// The identifier of the top-level module that minted this name.
    #[inline]
    pub const fn module(self) -> ModuleNameHash {
        self.1
    }

    /// `succ`.
    pub fn succ(self) -> NameId {
        NameId(self.0 + 1, self.1)
    }
    /// `pred`.
    pub fn pred(self) -> NameId {
        NameId(self.0 - 1, self.1)
    }
    /// `fromEnum`: the counter, ignoring the module.
    pub fn from_enum(self) -> u64 {
        self.0
    }
}

impl Null for NameId {
    fn null(&self) -> bool {
        self.0 == 0 && self.1.is_none()
    }
}

impl KillRange for NameId {
    fn kill_range(self) -> Self {
        self
    }
}

impl std::fmt::Display for NameId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}@{}", self.0, self.1 .0)
    }
}

/* -------------------------------------------------------------------------- */
/* MetaId                                                                     */
/* -------------------------------------------------------------------------- */

/// Meta-variable identifiers use the same structure as [`NameId`]s.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct MetaId {
    pub id: u64,
    pub module: ModuleNameHash,
}

impl MetaId {
    pub fn new(id: u64, module: ModuleNameHash) -> MetaId {
        MetaId { id, module }
    }
    /// `succ`.
    pub fn succ(self) -> MetaId {
        MetaId {
            id: self.id + 1,
            ..self
        }
    }
    /// `pred`.
    pub fn pred(self) -> MetaId {
        MetaId {
            id: self.id - 1,
            ..self
        }
    }
}

impl std::fmt::Display for MetaId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "_{}@{}", self.id, self.module.0)
    }
}

/// The record selectors are not included in the resulting string, as upstream.
impl std::fmt::Debug for MetaId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "MetaId {} {:?}", self.id, self.module)
    }
}

/// A one-field wrapper used upstream to give a type a different set of
/// instances.
pub struct Constr<A>(pub A);

/* -------------------------------------------------------------------------- */
/* ProblemId                                                                  */
/* -------------------------------------------------------------------------- */

/// A "problem" consists of a set of constraints; the same constraint can be
/// part of multiple problems.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct ProblemId(pub u64);

impl ProblemId {
    /// `succ`.
    pub fn succ(self) -> ProblemId {
        ProblemId(self.0 + 1)
    }
    /// `pred`.
    pub fn pred(self) -> ProblemId {
        ProblemId(self.0 - 1)
    }
}

/// Upstream's `Show` prints the bare number, because of the `Num` instance.
impl std::fmt::Debug for ProblemId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl std::fmt::Display for ProblemId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)
    }
}

/* -------------------------------------------------------------------------- */
/* OpaqueId                                                                   */
/* -------------------------------------------------------------------------- */

/// The unique identifier of an opaque block, together with the top-level module
/// it was created in.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct OpaqueId(pub u64, pub ModuleNameHash);

impl OpaqueId {
    /// `succ`.
    pub fn succ(self) -> OpaqueId {
        OpaqueId(self.0 + 1, self.1)
    }
    /// `pred`.
    pub fn pred(self) -> OpaqueId {
        OpaqueId(self.0 - 1, self.1)
    }
    /// `fromEnum`: the counter, ignoring the module.
    pub fn from_enum(self) -> u64 {
        self.0
    }
}

impl KillRange for OpaqueId {
    fn kill_range(self) -> Self {
        self
    }
}

impl std::fmt::Display for OpaqueId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}@{}", self.0, self.1 .0)
    }
}

/* -------------------------------------------------------------------------- */
/* InteractionId                                                              */
/* -------------------------------------------------------------------------- */

/// The identifier of an interaction point (a hole).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct InteractionId(pub Nat);

impl InteractionId {
    /// `interactionId`.
    pub fn interaction_id(self) -> Nat {
        self.0
    }
    /// `succ`.
    pub fn succ(self) -> InteractionId {
        InteractionId(self.0 + 1)
    }
    /// `pred`.
    pub fn pred(self) -> InteractionId {
        InteractionId(self.0 - 1)
    }
}

impl std::fmt::Display for InteractionId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "?{}", self.0)
    }
}

impl KillRange for InteractionId {
    fn kill_range(self) -> Self {
        self
    }
}

macro_rules! pretty_via_display {
    ($($t:ty),* $(,)?) => {$(
        impl Pretty for $t {
            fn pretty(&self) -> Doc {
                text_non_empty(&self.to_string())
            }
        }
    )*};
}

pretty_via_display!(NameId, MetaId, ProblemId, OpaqueId, InteractionId);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ids_print_as_agda_does() {
        let m = ModuleNameHash(7);
        assert_eq!(NameId(3, m).to_string(), "3@7");
        assert_eq!(MetaId::new(3, m).to_string(), "_3@7");
        assert_eq!(OpaqueId(3, m).to_string(), "3@7");
        assert_eq!(InteractionId(3).to_string(), "?3");
        assert_eq!(ProblemId(3).to_string(), "3");
    }

    #[test]
    fn succ_and_pred_only_move_the_counter() {
        let m = ModuleNameHash(7);
        assert_eq!(NameId(3, m).succ(), NameId(4, m));
        assert_eq!(NameId(3, m).pred(), NameId(2, m));
        assert_eq!(MetaId::new(3, m).succ().module, m);
        assert_eq!(MetaId::new(3, m).succ().id, 4);
        assert_eq!(OpaqueId(3, m).succ(), OpaqueId(4, m));
        assert_eq!(InteractionId(3).succ(), InteractionId(4));
        assert_eq!(ProblemId(3).pred(), ProblemId(2));
    }

    #[test]
    fn the_empty_name_id_is_null() {
        assert!(NameId::default().null());
        assert!(!NameId(1, ModuleNameHash::NONE).null());
        assert!(!NameId(0, ModuleNameHash(1)).null());
    }
}
