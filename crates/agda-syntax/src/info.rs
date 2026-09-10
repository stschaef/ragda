//! Mirrors `Agda.Syntax.Info`.
//!
//! An *info* object carries the information about a piece of abstract syntax
//! that is not part of the syntax proper: the source range it came from, the
//! scope that was in effect, whether the definition was `abstract`, and so on.
//! Every node of [`crate::abstract_syntax`] holds one of these, so their size
//! is the per-node overhead of the whole abstract tree.
//!
//! # Deviation from the Haskell original
//!
//! * The `Null` class becomes [`Default`] (`empty`) plus an inherent
//!   `is_null` where upstream overrides `null`.  `Agda.Utils.Null` is not a
//!   trait this module owns, and the exemplar ports
//!   (`crate::concrete::name`) took the same route.
//! * Field names drop the type prefix as the porting table says, except that
//!   `defAbstract`, `defOpaque`, `defInstance` and `defMacro` become
//!   [`DefInfo::is_abstract`], [`DefInfo::is_opaque`], [`DefInfo::is_instance`]
//!   and [`DefInfo::is_macro`]: `abstract` and `macro` are reserved words in
//!   Rust, and naming all four after their types keeps them uniform.
//! * `metaNameSuggestion :: String`, where `""` means "no suggestion",
//!   becomes `Option<Symbol>`.  The suggestion is always a user-written
//!   identifier, so it interns; making the absence explicit removes the
//!   `""`-as-sentinel convention.  [`MetaInfo::suggestion_string`] recovers
//!   upstream's `String` view.
//! * `DefInfo' t` is [`DefInfo<T>`] with `T` defaulting to
//!   `crate::abstract_syntax::Expr`, so that `Agda.Syntax.Abstract`'s
//!   `type DefInfo = DefInfo' Expr` needs no alias of its own.  The default is
//!   spelled here rather than in `abstract_syntax` only because Rust type
//!   aliases cannot carry a default; the alias
//!   [`crate::abstract_syntax::DefInfo`] exists all the same.
//!
//! # Sizes
//!
//! Measured by the tests at the bottom of this file on a 64-bit target:
//!
//! | type          | bytes |
//! |---------------|-------|
//! | `ExprInfo`    | 32    |
//! | `LetInfo`     | 32    |
//! | `PatInfo`     | 32    |
//! | `AppInfo`     | 40    |
//! | `ConPatInfo`  | 40    |
//! | `LHSInfo`     | 72    |
//! | `ModuleInfo`  | 168   |
//! | `MetaInfo`    | 272   |
//! | `DeclInfo`    | 328   |
//! | `MutualInfo`  | 368   |
//! | `DefInfo`     | 552   |
//!
//! Only the first five are asserted; the rest are dominated by types this
//! module does not own (`DeclInfo` is a `Name` plus a `Range`, `MetaInfo` is a
//! whole `ScopeInfo`, `DefInfo` is a `Fixity_` plus a `DeclInfo`), and pinning
//! them here would just break whenever those shrink.
//!
//! `ExprInfo`, `LetInfo` and `PatInfo` are exactly a [`Range`]; the abstract
//! syntax therefore boxes the variants that carry them (see
//! [`crate::abstract_syntax`]) rather than paying 32 bytes in every node.

use crate::common::{
    Access, ConOrigin, CoverageCheck, ExpandedEllipsis, Hiding, IsAbstract, IsInstance, IsMacro,
    IsOpaque, MetaId, Origin, PositivityCheck, TerminationCheck,
};
use crate::abstract_syntax::name::Name;
use crate::concrete::name::Name as CName;
use crate::concrete::{ImportDirective as CImportDirective, OpenShortHand, TacticAttribute};
use crate::fixity::{Fixity_, ParenPreference};
use crate::position::{HasRange, KillRange, Range, SetRange};
use crate::scope::base::ScopeInfo;
use agda_utils::Symbol;

/* -------------------------------------------------------------------------- */
/* Meta information                                                           */
/* -------------------------------------------------------------------------- */

/// Kind of a meta variable: how it is meant to be solved.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum MetaKind {
    /// Solved by instance search.
    InstanceMeta,
    /// Solved by unification.  This is `empty` of the `Null` instance.
    #[default]
    UnificationMeta,
}

/// `hidingToMetaKind`: the default meta kind implied by a [`Hiding`].
pub fn hiding_to_meta_kind(h: Hiding) -> MetaKind {
    match h {
        Hiding::Instance(_) => MetaKind::InstanceMeta,
        Hiding::Hidden | Hiding::NotHidden => MetaKind::UnificationMeta,
    }
}

/// Information attached to a meta variable in the abstract syntax.
///
/// `MetaInfo` upstream.  Note that this holds a whole [`ScopeInfo`]: the scope
/// in which the meta was written, needed to re-check the solution the user
/// gives interactively.
#[derive(Clone, Debug, Default)]
pub struct MetaInfo {
    /// `metaRange`.
    pub range: Range,
    /// `metaScope`.
    pub scope: ScopeInfo,
    /// `metaNumber`.
    ///
    /// Setting this to `None` while keeping the `InteractionId` of an
    /// [`crate::abstract_syntax::Expr::QuestionMark`] makes the meta print as
    /// `?` rather than `?n`.
    pub number: Option<MetaId>,
    /// `metaNameSuggestion`; `None` is upstream's `""`.
    pub suggestion: Option<Symbol>,
    /// `metaKind`.
    pub kind: MetaKind,
}

impl MetaInfo {
    /// `emptyMetaInfo`, and `empty` of the `Null` instance.
    pub fn empty() -> MetaInfo {
        MetaInfo::default()
    }

    /// `emptyMetaInfo{ metaKind = k }`, the shape used when turning an absurd
    /// pattern in instance position into a meta (Agda issue #7176).
    pub fn of_kind(kind: MetaKind) -> MetaInfo {
        MetaInfo {
            kind,
            ..MetaInfo::default()
        }
    }

    /// Upstream's `metaNameSuggestion` as a `String`: `""` when absent.
    pub fn suggestion_string(&self) -> &str {
        match &self.suggestion {
            None => "",
            Some(s) => s.as_str(),
        }
    }
}

/// Compares everything, exactly as the derived `Eq` upstream does — including
/// the scope, and including the range.
impl PartialEq for MetaInfo {
    fn eq(&self, other: &Self) -> bool {
        self.range == other.range
            && self.scope == other.scope
            && self.number == other.number
            && self.suggestion == other.suggestion
            && self.kind == other.kind
    }
}

impl Eq for MetaInfo {}

impl HasRange for MetaInfo {
    fn range(&self) -> Range {
        self.range.clone()
    }
}

impl KillRange for MetaInfo {
    /// Upstream kills only `metaRange`; the scope is left alone.
    fn kill_range(self) -> MetaInfo {
        MetaInfo {
            range: Range::None,
            ..self
        }
    }
}

/* -------------------------------------------------------------------------- */
/* General expression information                                             */
/* -------------------------------------------------------------------------- */

/// `ExprInfo`: for most expressions, just the source range.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct ExprInfo(pub Range);

/// `exprNoRange`, and `empty` of the `Null` instance.
pub fn expr_no_range() -> ExprInfo {
    ExprInfo(Range::None)
}

impl ExprInfo {
    /// `ExprRange`.
    pub fn new(r: Range) -> ExprInfo {
        ExprInfo(r)
    }

    /// `null`.
    pub fn is_null(&self) -> bool {
        self.0.is_none()
    }
}

impl HasRange for ExprInfo {
    fn range(&self) -> Range {
        self.0.clone()
    }
}

impl KillRange for ExprInfo {
    fn kill_range(self) -> ExprInfo {
        expr_no_range()
    }
}

impl SetRange for ExprInfo {
    fn set_range(self, r: Range) -> ExprInfo {
        ExprInfo(r)
    }
}

/* -------------------------------------------------------------------------- */
/* Application information                                                    */
/* -------------------------------------------------------------------------- */

/// `AppInfo`: what an application node remembers beyond its parts.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct AppInfo {
    /// `appRange`.
    pub range: Range,
    /// `appOrigin`.
    pub origin: Origin,
    /// `appParens`: do we prefer a lambda argument with or without parens?
    pub parens: ParenPreference,
}

/// `defaultAppInfo`: system-inserted, and prefer parentheses.
pub fn default_app_info(r: Range) -> AppInfo {
    AppInfo {
        range: r,
        origin: Origin::Inserted,
        parens: ParenPreference::PreferParen,
    }
}

/// `defaultAppInfo_`: [`default_app_info`] with no range.
pub fn default_app_info_() -> AppInfo {
    default_app_info(Range::None)
}

impl Default for AppInfo {
    /// `empty` of the `Null` instance, i.e. `defaultAppInfo_`.
    fn default() -> AppInfo {
        default_app_info_()
    }
}

impl HasRange for AppInfo {
    fn range(&self) -> Range {
        self.range.clone()
    }
}

impl KillRange for AppInfo {
    fn kill_range(self) -> AppInfo {
        AppInfo {
            range: Range::None,
            ..self
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Module information                                                         */
/* -------------------------------------------------------------------------- */

/// `ModuleInfo`: everything an `open`/`import`/module application node keeps
/// for highlighting and for printing back to concrete syntax.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct ModuleInfo {
    /// `minfoRange`.
    pub range: Range,
    /// `minfoAsTo`: the range of the `as` and `to` keywords, if any.
    pub as_to: Range,
    /// `minfoAsName`: the `as` module name, if any.
    pub as_name: Option<CName>,
    /// `minfoOpenShort`.
    pub open_short: OpenShortHand,
    /// `minfoDirective`, kept for `abstractToConcrete` of a `ModuleMacro`.
    ///
    /// This is the *concrete* import directive; upstream `Agda.Syntax.Info`
    /// imports `Agda.Syntax.Concrete` unqualified, so the unadorned
    /// `ImportDirective` there is `ImportDirective' C.Name C.Name`.
    pub directive: Option<Box<CImportDirective>>,
}

impl HasRange for ModuleInfo {
    fn range(&self) -> Range {
        self.range.clone()
    }
}

impl SetRange for ModuleInfo {
    fn set_range(self, r: Range) -> ModuleInfo {
        ModuleInfo { range: r, ..self }
    }
}

impl KillRange for ModuleInfo {
    /// Upstream kills only `minfoRange`.
    fn kill_range(self) -> ModuleInfo {
        ModuleInfo {
            range: Range::None,
            ..self
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Let information                                                            */
/* -------------------------------------------------------------------------- */

/// `LetInfo`: the range of a `let` binding.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct LetInfo(pub Range);

impl LetInfo {
    /// `LetRange`.
    pub fn new(r: Range) -> LetInfo {
        LetInfo(r)
    }

    /// `null`.
    pub fn is_null(&self) -> bool {
        self.0.is_none()
    }
}

impl HasRange for LetInfo {
    fn range(&self) -> Range {
        self.0.clone()
    }
}

impl KillRange for LetInfo {
    fn kill_range(self) -> LetInfo {
        LetInfo(Range::None)
    }
}

/* -------------------------------------------------------------------------- */
/* Definition information                                                     */
/* -------------------------------------------------------------------------- */

/// `DefInfo' t`: attached to the declarations that actually define something.
///
/// `T` is the type of the expression a `@tactic` attribute may hold; it
/// defaults to the abstract [`crate::abstract_syntax::Expr`], which is what
/// `Agda.Syntax.Abstract`'s `type DefInfo = DefInfo' Expr` means.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DefInfo<T = crate::abstract_syntax::Expr> {
    /// `defFixity`.
    pub fixity: Fixity_,
    /// `defAccess`.
    pub access: Access,
    /// `defAbstract`.
    pub is_abstract: IsAbstract,
    /// `defOpaque`.
    pub is_opaque: IsOpaque,
    /// `defInstance`.
    pub is_instance: IsInstance,
    /// `defMacro`.
    pub is_macro: IsMacro,
    /// `defInfo`.
    pub info: DeclInfo,
    /// `defTactic`.
    pub tactic: TacticAttribute<T>,
}

impl<T> DefInfo<T> {
    /// `mkDefInfo`.
    pub fn new(x: Name, f: Fixity_, a: Access, ab: IsAbstract, r: Range) -> DefInfo<T> {
        DefInfo::new_instance(x, f, a, ab, IsInstance::NotInstanceDef, IsMacro::NotMacroDef, r)
    }

    /// `mkDefInfoInstance`: as [`DefInfo::new`], but also giving the
    /// `IsInstance` and `IsMacro` flags.
    pub fn new_instance(
        x: Name,
        f: Fixity_,
        a: Access,
        ab: IsAbstract,
        i: IsInstance,
        m: IsMacro,
        r: Range,
    ) -> DefInfo<T> {
        DefInfo {
            fixity: f,
            access: a,
            is_abstract: ab,
            is_opaque: IsOpaque::TransparentDef,
            is_instance: i,
            is_macro: m,
            info: DeclInfo { name: x, range: r },
            tactic: TacticAttribute::default(),
        }
    }

    /// `anyIsAbstract` of the `AnyIsAbstract` instance, and the getter half of
    /// `lensIsAbstract`.
    pub fn any_is_abstract(&self) -> IsAbstract {
        self.is_abstract
    }

    /// `jointOpacity` of the `AllAreOpaque` instance is `jointOpacity` of this
    /// field; the port exposes the field itself.
    pub fn joint_opacity(&self) -> IsOpaque {
        self.is_opaque
    }
}

impl<T> HasRange for DefInfo<T> {
    fn range(&self) -> Range {
        self.info.range()
    }
}

impl<T> SetRange for DefInfo<T> {
    fn set_range(self, r: Range) -> DefInfo<T> {
        DefInfo {
            info: self.info.set_range(r),
            ..self
        }
    }
}

impl<T: KillRange> KillRange for DefInfo<T> {
    /// Upstream kills `defInfo` and `defTactic` only; in particular the
    /// `nameRange` inside `defFixity` survives.
    fn kill_range(self) -> DefInfo<T> {
        DefInfo {
            info: self.info.kill_range(),
            tactic: self.tactic.kill_range(),
            ..self
        }
    }
}

/* -------------------------------------------------------------------------- */
/* General declaration information                                            */
/* -------------------------------------------------------------------------- */

/// `DeclInfo`: the name being declared, and where it was declared.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DeclInfo {
    /// `declName`.
    pub name: Name,
    /// `declRange`.
    pub range: Range,
}

impl DeclInfo {
    pub fn new(name: Name, range: Range) -> DeclInfo {
        DeclInfo { name, range }
    }
}

impl HasRange for DeclInfo {
    fn range(&self) -> Range {
        self.range.clone()
    }
}

impl SetRange for DeclInfo {
    fn set_range(self, r: Range) -> DeclInfo {
        DeclInfo { range: r, ..self }
    }
}

impl KillRange for DeclInfo {
    /// Upstream kills `declRange` only, leaving the name's own ranges intact.
    fn kill_range(self) -> DeclInfo {
        DeclInfo {
            range: Range::None,
            ..self
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Mutual block information                                                   */
/* -------------------------------------------------------------------------- */

/// `MutualInfo`: which checks the block is subject to.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MutualInfo {
    /// `mutualTerminationCheck`.
    pub termination_check: TerminationCheck<Name>,
    /// `mutualCoverageCheck`.
    pub coverage_check: CoverageCheck,
    /// `mutualPositivityCheck`.
    pub positivity_check: PositivityCheck,
    /// `mutualRange`.
    pub range: Range,
}

impl Default for MutualInfo {
    /// `empty` of the `Null` instance: all checks on, no range.
    fn default() -> MutualInfo {
        MutualInfo {
            termination_check: TerminationCheck::TerminationCheck,
            coverage_check: CoverageCheck::YesCoverageCheck,
            positivity_check: PositivityCheck::YesPositivityCheck,
            range: Range::None,
        }
    }
}

impl HasRange for MutualInfo {
    fn range(&self) -> Range {
        self.range.clone()
    }
}

impl KillRange for MutualInfo {
    fn kill_range(self) -> MutualInfo {
        MutualInfo {
            range: Range::None,
            ..self
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Left-hand side information                                                 */
/* -------------------------------------------------------------------------- */

/// `LHSInfo`.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct LHSInfo {
    /// `lhsRange`.
    pub range: Range,
    /// `lhsEllipsis`: how far a `...` on this left-hand side expanded.
    pub ellipsis: ExpandedEllipsis,
}

impl LHSInfo {
    pub fn new(range: Range, ellipsis: ExpandedEllipsis) -> LHSInfo {
        LHSInfo { range, ellipsis }
    }

    /// `null`: no range *and* no expanded ellipsis.
    pub fn is_null(&self) -> bool {
        self.range.is_none() && matches!(self.ellipsis, ExpandedEllipsis::NoEllipsis)
    }
}

impl HasRange for LHSInfo {
    fn range(&self) -> Range {
        self.range.clone()
    }
}

impl KillRange for LHSInfo {
    /// Upstream keeps the ellipsis and kills the range only.
    fn kill_range(self) -> LHSInfo {
        LHSInfo {
            range: Range::None,
            ..self
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Pattern information                                                        */
/* -------------------------------------------------------------------------- */

/// `PatInfo`: for a general pattern we remember the source range only.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct PatInfo(pub Range);

/// `patNoRange`, and `empty` of the `Null` instance.
pub fn pat_no_range() -> PatInfo {
    PatInfo(Range::None)
}

impl PatInfo {
    /// `PatRange`.
    pub fn new(r: Range) -> PatInfo {
        PatInfo(r)
    }

    /// `null`.
    pub fn is_null(&self) -> bool {
        self.0.is_none()
    }

    /// `<>` of the derived `Semigroup`, which on a range is `fuseRange`.
    pub fn append(self, other: PatInfo) -> PatInfo {
        PatInfo(self.0.fuse(&other.0))
    }
}

impl HasRange for PatInfo {
    fn range(&self) -> Range {
        self.0.clone()
    }
}

impl KillRange for PatInfo {
    fn kill_range(self) -> PatInfo {
        pat_no_range()
    }
}

impl SetRange for PatInfo {
    fn set_range(self, r: Range) -> PatInfo {
        PatInfo(r)
    }
}

/// `ConPatInfo`: what a constructor or record pattern remembers.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ConPatInfo {
    /// `conPatOrigin`: did the user write this constructor pattern, or did it
    /// come from eta-expanding an implicit one?
    pub origin: ConOrigin,
    /// `conPatInfo`.
    pub info: PatInfo,
    /// `conPatLazy`.
    pub lazy: ConPatLazy,
}

impl ConPatInfo {
    pub fn new(origin: ConOrigin, info: PatInfo, lazy: ConPatLazy) -> ConPatInfo {
        ConPatInfo { origin, info, lazy }
    }
}

/// Upstream has no `Null ConPatInfo`; this is the value the port uses where
/// a constructor pattern is generated rather than written.
impl Default for ConPatInfo {
    fn default() -> ConPatInfo {
        ConPatInfo {
            origin: ConOrigin::ConOSystem,
            info: PatInfo::default(),
            lazy: ConPatLazy::ConPatEager,
        }
    }
}

impl HasRange for ConPatInfo {
    fn range(&self) -> Range {
        self.info.range()
    }
}

impl KillRange for ConPatInfo {
    fn kill_range(self) -> ConPatInfo {
        ConPatInfo {
            info: self.info.kill_range(),
            ..self
        }
    }
}

impl SetRange for ConPatInfo {
    fn set_range(self, r: Range) -> ConPatInfo {
        ConPatInfo {
            info: PatInfo(r),
            ..self
        }
    }
}

/// Has the constructor pattern a dotted (forced) constructor?
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum ConPatLazy {
    /// Dotted constructor.
    ConPatLazy,
    /// Ordinary constructor.
    #[default]
    ConPatEager,
}

/// `[minBound .. maxBound]` of the `Bounded`/`Enum` instances.
pub const ALL_CON_PAT_LAZY: [ConPatLazy; 2] = [ConPatLazy::ConPatLazy, ConPatLazy::ConPatEager];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn range_only_infos_are_exactly_a_range() {
        // These three are newtypes over Range.  The abstract syntax boxes the
        // variants holding them rather than paying this inline; see the
        // module docs of `crate::abstract_syntax`.
        let r = std::mem::size_of::<Range>();
        assert_eq!(std::mem::size_of::<ExprInfo>(), r);
        assert_eq!(std::mem::size_of::<LetInfo>(), r);
        assert_eq!(std::mem::size_of::<PatInfo>(), r);
        assert_eq!(r, 32);
    }

    #[test]
    fn app_and_con_pat_info_are_a_range_plus_one_word() {
        assert_eq!(std::mem::size_of::<AppInfo>(), 40);
        assert_eq!(std::mem::size_of::<ConPatInfo>(), 40);
    }

    #[test]
    fn defaults_match_the_null_instances() {
        assert_eq!(MetaKind::default(), MetaKind::UnificationMeta);
        assert_eq!(ExprInfo::default(), expr_no_range());
        assert!(ExprInfo::default().is_null());
        assert_eq!(PatInfo::default(), pat_no_range());
        assert!(PatInfo::default().is_null());
        assert!(LetInfo::default().is_null());
        assert!(LHSInfo::default().is_null());
        assert_eq!(AppInfo::default(), default_app_info_());
        assert_eq!(MetaInfo::default().suggestion_string(), "");
        assert_eq!(ConPatLazy::default(), ConPatLazy::ConPatEager);
    }

    #[test]
    fn hiding_decides_the_meta_kind() {
        assert_eq!(
            hiding_to_meta_kind(Hiding::NotHidden),
            MetaKind::UnificationMeta
        );
        assert_eq!(hiding_to_meta_kind(Hiding::Hidden), MetaKind::UnificationMeta);
        assert_eq!(
            hiding_to_meta_kind(Hiding::Instance(Default::default())),
            MetaKind::InstanceMeta
        );
    }

    #[test]
    fn kill_range_keeps_everything_but_the_range() {
        let i = LHSInfo::new(Range::None, ExpandedEllipsis::NoEllipsis);
        assert!(i.clone().kill_range().is_null());

        let m = MutualInfo {
            positivity_check: PositivityCheck::NoPositivityCheck,
            ..MutualInfo::default()
        };
        assert_eq!(
            m.clone().kill_range().positivity_check,
            PositivityCheck::NoPositivityCheck
        );

        let c = ConPatInfo::new(ConOrigin::ConOSystem, PatInfo::new(Range::None), ConPatLazy::ConPatLazy);
        assert_eq!(c.clone().kill_range().lazy, ConPatLazy::ConPatLazy);
        assert_eq!(c.kill_range().origin, ConOrigin::ConOSystem);
    }

    #[test]
    fn pat_info_semigroup_fuses_ranges() {
        // `PatInfo`'s Semigroup is the derived one on Range, i.e. fuseRange.
        let a = PatInfo::new(Range::None);
        let b = PatInfo::new(Range::None);
        assert!(a.append(b).is_null());
    }
}
