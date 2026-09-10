//! Declaration modifiers: `private`, `abstract`, `instance`, `macro`,
//! `opaque`.

use super::ids::OpaqueId;
use super::keyword_range::KwRange;
use super::origin::Origin;
use super::pretty::{text_non_empty, Doc, Pretty};
use super::support::{Boolean, IsBool, Null};
use crate::position::{HasRange, KillRange, Range};
use rustc_hash::FxHashSet;

/* -------------------------------------------------------------------------- */
/* Private blocks, public imports                                             */
/* -------------------------------------------------------------------------- */

/// Access modifier.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub enum Access {
    /// The `Origin` of the private block that led to this qualifier, which is
    /// needed for more faithful printing of declarations, and the range of the
    /// `private` keyword.
    PrivateAccess(KwRange, Origin),
    #[default]
    PublicAccess,
}

/// `privateAccessInserted`.
pub fn private_access_inserted() -> Access {
    Access::PrivateAccess(KwRange::empty(), Origin::Inserted)
}

impl Pretty for Access {
    fn pretty(&self) -> Doc {
        text_non_empty(&self.to_string())
    }
}

impl std::fmt::Display for Access {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Access::PrivateAccess(_, _) => "private",
            Access::PublicAccess => "public",
        })
    }
}

/// Note that this is `noRange`, not the range of the keyword: upstream does not
/// want the `private` keyword to widen the range of the declaration.
impl HasRange for Access {
    fn range(&self) -> Range {
        Range::None
    }
}

impl KillRange for Access {
    fn kill_range(self) -> Self {
        self
    }
}

/* -------------------------------------------------------------------------- */
/* Abstract blocks                                                            */
/* -------------------------------------------------------------------------- */

/// Abstract or concrete.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum IsAbstract {
    AbstractDef,
    #[default]
    ConcreteDef,
}

impl IsAbstract {
    /// Computes whether any of several is an `AbstractDef`.
    pub fn append(self, other: IsAbstract) -> IsAbstract {
        match self {
            IsAbstract::AbstractDef => IsAbstract::AbstractDef,
            IsAbstract::ConcreteDef => other,
        }
    }
}

impl Boolean for IsAbstract {
    fn from_bool(b: bool) -> Self {
        if b {
            IsAbstract::AbstractDef
        } else {
            IsAbstract::ConcreteDef
        }
    }
}

impl IsBool for IsAbstract {
    fn to_bool(&self) -> bool {
        matches!(self, IsAbstract::AbstractDef)
    }
}

impl KillRange for IsAbstract {
    fn kill_range(self) -> Self {
        self
    }
}

/// A lens onto the `IsAbstract` of a declaration.
pub trait LensIsAbstract {
    fn get_is_abstract(&self) -> IsAbstract;
    fn set_is_abstract(&mut self, a: IsAbstract);
}

impl LensIsAbstract for IsAbstract {
    fn get_is_abstract(&self) -> IsAbstract {
        *self
    }
    fn set_is_abstract(&mut self, a: IsAbstract) {
        *self = a;
    }
}

/// Is any element of a collection an `AbstractDef`?
pub trait AnyIsAbstract {
    fn any_is_abstract(&self) -> IsAbstract;
}

impl AnyIsAbstract for IsAbstract {
    fn any_is_abstract(&self) -> IsAbstract {
        *self
    }
}

impl<A: AnyIsAbstract> AnyIsAbstract for [A] {
    fn any_is_abstract(&self) -> IsAbstract {
        self.iter().fold(IsAbstract::default(), |acc, x| {
            acc.append(x.any_is_abstract())
        })
    }
}

impl<A: AnyIsAbstract> AnyIsAbstract for Vec<A> {
    fn any_is_abstract(&self) -> IsAbstract {
        self.as_slice().any_is_abstract()
    }
}

impl<A: AnyIsAbstract> AnyIsAbstract for Option<A> {
    fn any_is_abstract(&self) -> IsAbstract {
        match self {
            None => IsAbstract::default(),
            Some(x) => x.any_is_abstract(),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Instance blocks                                                            */
/* -------------------------------------------------------------------------- */

/// Is this definition eligible for instance search?
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub enum IsInstance {
    /// The range of the `instance` keyword.
    InstanceDef(KwRange),
    #[default]
    NotInstanceDef,
}

impl Null for IsInstance {
    fn null(&self) -> bool {
        matches!(self, IsInstance::NotInstanceDef)
    }
}

impl KillRange for IsInstance {
    fn kill_range(self) -> Self {
        match self {
            IsInstance::InstanceDef(_) => IsInstance::InstanceDef(KwRange::empty()),
            i @ IsInstance::NotInstanceDef => i,
        }
    }
}

impl HasRange for IsInstance {
    fn range(&self) -> Range {
        match self {
            IsInstance::InstanceDef(r) => r.range(),
            IsInstance::NotInstanceDef => Range::None,
        }
    }
}

/// Things that may carry an `instance` keyword.
pub trait IsInstanceDef {
    fn is_instance_def(&self) -> Option<KwRange>;
}

impl IsInstanceDef for IsInstance {
    fn is_instance_def(&self) -> Option<KwRange> {
        match self {
            IsInstance::InstanceDef(r) => Some(r.clone()),
            IsInstance::NotInstanceDef => None,
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Macro blocks                                                               */
/* -------------------------------------------------------------------------- */

/// Is this a macro definition?
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum IsMacro {
    MacroDef,
    #[default]
    NotMacroDef,
}

impl KillRange for IsMacro {
    fn kill_range(self) -> Self {
        self
    }
}

impl HasRange for IsMacro {
    fn range(&self) -> Range {
        Range::None
    }
}

/* -------------------------------------------------------------------------- */
/* Opaque blocks                                                              */
/* -------------------------------------------------------------------------- */

/// Opaque or transparent.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum IsOpaque {
    /// This definition is opaque, and it is guarded by the given opaque block.
    OpaqueDef(OpaqueId),
    #[default]
    TransparentDef,
}

impl KillRange for IsOpaque {
    fn kill_range(self) -> Self {
        self
    }
}

/// A lens onto the `IsOpaque` of a declaration.
pub trait LensIsOpaque {
    fn get_is_opaque(&self) -> IsOpaque;
    fn set_is_opaque(&mut self, o: IsOpaque);
}

impl LensIsOpaque for IsOpaque {
    fn get_is_opaque(&self) -> IsOpaque {
        *self
    }
    fn set_is_opaque(&mut self, o: IsOpaque) {
        *self = o;
    }
}

/// The combined opaque blocks of a collection of possibly-opaque declarations.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub enum JointOpacity {
    /// Every definition agrees on which opaque block it belongs to.
    UniqueOpaque(OpaqueId),
    /// More than one opaque block was found.
    DifferentOpaque(FxHashSet<OpaqueId>),
    /// Nothing here is opaque.
    #[default]
    NoOpaque,
}

impl JointOpacity {
    /// `mappend`.
    pub fn append(self, other: JointOpacity) -> JointOpacity {
        use JointOpacity::*;
        match (self, other) {
            (NoOpaque, x) => x,
            (x, NoOpaque) => x,
            (UniqueOpaque(i), UniqueOpaque(j)) => {
                if i == j {
                    UniqueOpaque(i)
                } else {
                    DifferentOpaque(FxHashSet::from_iter([i, j]))
                }
            }
            (DifferentOpaque(mut is), UniqueOpaque(j)) => {
                is.insert(j);
                DifferentOpaque(is)
            }
            (UniqueOpaque(i), DifferentOpaque(mut js)) => {
                js.insert(i);
                DifferentOpaque(js)
            }
            (DifferentOpaque(is), DifferentOpaque(js)) => {
                DifferentOpaque(is.union(&js).copied().collect())
            }
        }
    }
}

/// Collections of declarations that all belong to one opaque block.
pub trait AllAreOpaque {
    fn joint_opacity(&self) -> JointOpacity;
}

impl AllAreOpaque for IsOpaque {
    fn joint_opacity(&self) -> JointOpacity {
        match self {
            IsOpaque::TransparentDef => JointOpacity::NoOpaque,
            IsOpaque::OpaqueDef(i) => JointOpacity::UniqueOpaque(*i),
        }
    }
}

impl<A: AllAreOpaque> AllAreOpaque for [A] {
    fn joint_opacity(&self) -> JointOpacity {
        self.iter()
            .fold(JointOpacity::NoOpaque, |acc, x| acc.append(x.joint_opacity()))
    }
}

impl<A: AllAreOpaque> AllAreOpaque for Vec<A> {
    fn joint_opacity(&self) -> JointOpacity {
        self.as_slice().joint_opacity()
    }
}

impl<A: AllAreOpaque> AllAreOpaque for Option<A> {
    fn joint_opacity(&self) -> JointOpacity {
        match self {
            None => JointOpacity::NoOpaque,
            Some(x) => x.joint_opacity(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::top_level_module_name::boot::ModuleNameHash;

    fn opaque(n: u64) -> OpaqueId {
        OpaqueId(n, ModuleNameHash(1))
    }

    #[test]
    fn abstractness_is_a_disjunction_with_unit_concrete() {
        assert_eq!(
            IsAbstract::ConcreteDef.append(IsAbstract::AbstractDef),
            IsAbstract::AbstractDef
        );
        assert_eq!(
            IsAbstract::AbstractDef.append(IsAbstract::ConcreteDef),
            IsAbstract::AbstractDef
        );
        assert_eq!(IsAbstract::default(), IsAbstract::ConcreteDef);
        assert_eq!(
            vec![IsAbstract::ConcreteDef, IsAbstract::AbstractDef].any_is_abstract(),
            IsAbstract::AbstractDef
        );
        assert_eq!(
            Vec::<IsAbstract>::new().any_is_abstract(),
            IsAbstract::ConcreteDef
        );
        assert_eq!(None::<IsAbstract>.any_is_abstract(), IsAbstract::ConcreteDef);
        assert!(IsAbstract::AbstractDef.to_bool());
        assert_eq!(IsAbstract::from_bool(false), IsAbstract::ConcreteDef);
    }

    #[test]
    fn joint_opacity_collects_the_blocks() {
        let a = IsOpaque::OpaqueDef(opaque(1));
        let b = IsOpaque::OpaqueDef(opaque(2));
        assert_eq!(
            vec![a, a].joint_opacity(),
            JointOpacity::UniqueOpaque(opaque(1))
        );
        assert_eq!(
            vec![IsOpaque::TransparentDef, a].joint_opacity(),
            JointOpacity::UniqueOpaque(opaque(1))
        );
        match vec![a, b, a].joint_opacity() {
            JointOpacity::DifferentOpaque(s) => assert_eq!(s.len(), 2),
            other => panic!("expected DifferentOpaque, got {other:?}"),
        }
        assert_eq!(
            Vec::<IsOpaque>::new().joint_opacity(),
            JointOpacity::NoOpaque
        );
    }

    #[test]
    fn killing_an_instance_range_keeps_the_flag() {
        let i = IsInstance::InstanceDef(KwRange::empty());
        assert_eq!(i.clone().kill_range(), i);
        assert!(i.is_instance_def().is_some());
        assert!(IsInstance::NotInstanceDef.is_instance_def().is_none());
        assert!(IsInstance::NotInstanceDef.null());
        assert!(!i.null());
    }

    #[test]
    fn inserted_private_access_carries_no_keyword_range() {
        match private_access_inserted() {
            Access::PrivateAccess(r, o) => {
                assert!(r.null());
                assert_eq!(o, Origin::Inserted);
            }
            _ => panic!("expected PrivateAccess"),
        }
        assert_eq!(Access::PublicAccess.to_string(), "public");
        assert_eq!(private_access_inserted().to_string(), "private");
    }
}
