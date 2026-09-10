//! Numbers, file types, Agda variants, and the small enumerations at the top of
//! `Agda.Syntax.Common`.

use super::pretty::{text_non_empty, Doc, Pretty};
use super::support::{Boolean, IsBool, Null};
use agda_utils::Symbol;

/* -------------------------------------------------------------------------- */
/* Numbers                                                                    */
/* -------------------------------------------------------------------------- */

/// Number `>= 0`.
///
/// # Deviation from the Haskell original
///
/// Upstream `Nat` is `Int`, i.e. 64 bits.  These count syntactic entities —
/// de Bruijn indices, arities, hole numbers, problem identifiers — none of
/// which can exceed 2^31 in a program that a machine can hold, so 32 bits is
/// used instead and every such field halves in size.
pub type Nat = i32;

/// The number of arguments a function takes.
pub type Arity = Nat;

/// Number `>= 1`.
pub type Nat1 = Nat;

/* -------------------------------------------------------------------------- */
/* IsMain                                                                     */
/* -------------------------------------------------------------------------- */

/// Are we compiling the main module?
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IsMain {
    IsMain,
    NotMain,
}

impl IsMain {
    /// Conjunctive semigroup (`NotMain` is absorbing).
    pub fn append(self, other: IsMain) -> IsMain {
        match (self, other) {
            (IsMain::NotMain, _) | (_, IsMain::NotMain) => IsMain::NotMain,
            (IsMain::IsMain, IsMain::IsMain) => IsMain::IsMain,
        }
    }
}

/// `mempty = IsMain`.
impl Default for IsMain {
    fn default() -> Self {
        IsMain::IsMain
    }
}

/* -------------------------------------------------------------------------- */
/* File                                                                       */
/* -------------------------------------------------------------------------- */

/// The kind of source file, which decides how the lexer strips non-code.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum FileType {
    AgdaFileType,
    MdFileType,
    RstFileType,
    TexFileType,
    OrgFileType,
    TypstFileType,
    TreeFileType,
}

impl Pretty for FileType {
    fn pretty(&self) -> Doc {
        text_non_empty(&self.to_string())
    }
}

impl std::fmt::Display for FileType {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            FileType::AgdaFileType => "Agda",
            FileType::MdFileType => "Markdown",
            FileType::RstFileType => "ReStructedText",
            FileType::TexFileType => "LaTeX",
            FileType::OrgFileType => "org-mode",
            FileType::TypstFileType => "Typst",
            FileType::TreeFileType => "Forester",
        })
    }
}

/* -------------------------------------------------------------------------- */
/* Agda variants                                                              */
/* -------------------------------------------------------------------------- */

/// Variants of Cubical Agda.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cubical {
    CWithoutGlue,
    CErased,
    CFull,
}

/// The command-line option that selects this variant.
pub fn cubical_option_string(c: Cubical) -> &'static str {
    match c {
        Cubical::CWithoutGlue => "--cubical=no-glue",
        Cubical::CErased => "--cubical=erased",
        Cubical::CFull => "--cubical[=full]",
    }
}

/// Agda variants.  Only some variants are tracked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Language {
    WithoutK,
    WithK,
    Cubical(Cubical),
}

impl crate::position::KillRange for Language {
    fn kill_range(self) -> Self {
        self
    }
}

/* -------------------------------------------------------------------------- */
/* Backends                                                                   */
/* -------------------------------------------------------------------------- */

/// The name of a compiler backend, e.g. `GHC` or `JS`.
///
/// # Deviation from the Haskell original
///
/// Upstream this is `Text`; here it is an interned [`Symbol`], since backend
/// names are matched for equality against a fixed set.
pub type BackendName = Symbol;

/* -------------------------------------------------------------------------- */
/* Some enums                                                                 */
/* -------------------------------------------------------------------------- */

/// Distinguish constructors from pattern synonyms.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ConstructorOrPatternSynonym {
    IsConstructor,
    IsPatternSynonym,
}

impl ConstructorOrPatternSynonym {
    /// `[minBound..maxBound]`.
    pub const ALL: [ConstructorOrPatternSynonym; 2] = [
        ConstructorOrPatternSynonym::IsConstructor,
        ConstructorOrPatternSynonym::IsPatternSynonym,
    ];
}

impl Pretty for ConstructorOrPatternSynonym {
    fn pretty(&self) -> Doc {
        text_non_empty(&self.to_string())
    }
}

impl std::fmt::Display for ConstructorOrPatternSynonym {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            ConstructorOrPatternSynonym::IsConstructor => "constructor",
            ConstructorOrPatternSynonym::IsPatternSynonym => "pattern synonym",
        })
    }
}

/// Distinguish parsing a `DISPLAY` pragma from an ordinary left-hand side.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DisplayLHS {
    YesDisplayLHS,
    NoDisplayLHS,
}

impl DisplayLHS {
    pub const ALL: [DisplayLHS; 2] = [DisplayLHS::YesDisplayLHS, DisplayLHS::NoDisplayLHS];
}

impl Boolean for DisplayLHS {
    fn from_bool(b: bool) -> Self {
        if b {
            DisplayLHS::YesDisplayLHS
        } else {
            DisplayLHS::NoDisplayLHS
        }
    }
}

impl IsBool for DisplayLHS {
    fn to_bool(&self) -> bool {
        matches!(self, DisplayLHS::YesDisplayLHS)
    }
}

/// Expression kinds: expressions or patterns.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ExprKind {
    IsExpr,
    IsPattern(DisplayLHS),
}

/// `isKindPattern`.
pub fn is_kind_pattern(k: ExprKind) -> bool {
    matches!(k, ExprKind::IsPattern(_))
}

/* -------------------------------------------------------------------------- */
/* Infix or prefix definition                                                 */
/* -------------------------------------------------------------------------- */

/// Functions can be defined in both infix and prefix style.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum IsInfix {
    InfixDef,
    PrefixDef,
}

/* -------------------------------------------------------------------------- */
/* Underscore                                                                 */
/* -------------------------------------------------------------------------- */

/// Types with a distinguished underscore, used for wildcards.
pub trait Underscore: Eq + Sized {
    /// `underscore`.
    fn underscore() -> Self;

    /// `isUnderscore`.
    fn is_underscore(&self) -> bool {
        *self == Self::underscore()
    }
}

impl Underscore for String {
    fn underscore() -> Self {
        "_".to_string()
    }
}

/// # Deviation from the Haskell original
///
/// Upstream also has instances for `ByteString` (used by the lexer) and `Doc`.
/// Identifiers are interned [`Symbol`]s here, so this instance covers both the
/// lexer's and the pretty-printer's use.
impl Underscore for Symbol {
    fn underscore() -> Self {
        agda_utils::intern("_")
    }
}

/* -------------------------------------------------------------------------- */
/* Positivity, universe, coverage and termination checking                    */
/* -------------------------------------------------------------------------- */

/// Termination check? (Default = `TerminationCheck`.)
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum TerminationCheck<M> {
    /// Run the termination checker.
    TerminationCheck,
    /// Skip termination checking (unsafe).
    NoTerminationCheck,
    /// Treat as non-terminating.
    NonTerminating,
    /// Treat as terminating (unsafe).  Same effect as `NoTerminationCheck`.
    Terminating,
    /// Skip termination checking but use the given measure instead.
    TerminationMeasure(crate::position::Range, M),
}

impl<M> TerminationCheck<M> {
    /// `fmap`.
    pub fn map<N>(self, f: impl FnOnce(M) -> N) -> TerminationCheck<N> {
        match self {
            TerminationCheck::TerminationCheck => TerminationCheck::TerminationCheck,
            TerminationCheck::NoTerminationCheck => TerminationCheck::NoTerminationCheck,
            TerminationCheck::NonTerminating => TerminationCheck::NonTerminating,
            TerminationCheck::Terminating => TerminationCheck::Terminating,
            TerminationCheck::TerminationMeasure(r, m) => {
                TerminationCheck::TerminationMeasure(r, f(m))
            }
        }
    }
}

impl<M: crate::position::KillRange> crate::position::KillRange for TerminationCheck<M> {
    fn kill_range(self) -> Self {
        match self {
            TerminationCheck::TerminationMeasure(_, m) => {
                TerminationCheck::TerminationMeasure(crate::position::Range::None, m.kill_range())
            }
            t => t,
        }
    }
}

/// Positivity check? (Default is yes.)
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum PositivityCheck {
    YesPositivityCheck,
    NoPositivityCheck,
}

impl PositivityCheck {
    pub const ALL: [PositivityCheck; 2] = [
        PositivityCheck::YesPositivityCheck,
        PositivityCheck::NoPositivityCheck,
    ];

    /// Conjunction.
    pub fn append(self, other: PositivityCheck) -> PositivityCheck {
        match (self, other) {
            (PositivityCheck::NoPositivityCheck, _) | (_, PositivityCheck::NoPositivityCheck) => {
                PositivityCheck::NoPositivityCheck
            }
            _ => PositivityCheck::YesPositivityCheck,
        }
    }
}

impl Default for PositivityCheck {
    fn default() -> Self {
        PositivityCheck::YesPositivityCheck
    }
}

impl Null for PositivityCheck {
    fn null(&self) -> bool {
        matches!(self, PositivityCheck::YesPositivityCheck)
    }
}

impl crate::position::KillRange for PositivityCheck {
    fn kill_range(self) -> Self {
        self
    }
}

/// Universe check? (Default is yes.)
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum UniverseCheck {
    YesUniverseCheck,
    NoUniverseCheck,
}

impl UniverseCheck {
    pub const ALL: [UniverseCheck; 2] = [
        UniverseCheck::YesUniverseCheck,
        UniverseCheck::NoUniverseCheck,
    ];

    /// Conjunction; left-biased on `NoUniverseCheck`.
    pub fn append(self, other: UniverseCheck) -> UniverseCheck {
        match self {
            UniverseCheck::NoUniverseCheck => UniverseCheck::NoUniverseCheck,
            UniverseCheck::YesUniverseCheck => other,
        }
    }
}

impl Default for UniverseCheck {
    fn default() -> Self {
        UniverseCheck::YesUniverseCheck
    }
}

impl Null for UniverseCheck {
    fn null(&self) -> bool {
        matches!(self, UniverseCheck::YesUniverseCheck)
    }
}

impl crate::position::KillRange for UniverseCheck {
    fn kill_range(self) -> Self {
        self
    }
}

/// Coverage check? (Default is yes.)
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum CoverageCheck {
    YesCoverageCheck,
    NoCoverageCheck,
}

impl CoverageCheck {
    pub const ALL: [CoverageCheck; 2] = [
        CoverageCheck::YesCoverageCheck,
        CoverageCheck::NoCoverageCheck,
    ];

    /// Conjunction.
    pub fn append(self, other: CoverageCheck) -> CoverageCheck {
        match (self, other) {
            (CoverageCheck::NoCoverageCheck, _) | (_, CoverageCheck::NoCoverageCheck) => {
                CoverageCheck::NoCoverageCheck
            }
            _ => CoverageCheck::YesCoverageCheck,
        }
    }
}

impl Default for CoverageCheck {
    fn default() -> Self {
        CoverageCheck::YesCoverageCheck
    }
}

impl crate::position::KillRange for CoverageCheck {
    fn kill_range(self) -> Self {
        self
    }
}

/// `Range` of the `CATCHALL` pragma for a clause, if any.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub enum Catchall {
    YesCatchall(crate::position::Range),
    #[default]
    NoCatchall,
}

impl Catchall {
    /// Composition is left-biased, taking the left `Range` if both have one.
    pub fn append(self, other: Catchall) -> Catchall {
        match (self, other) {
            (Catchall::NoCatchall, c) => c,
            (c, Catchall::NoCatchall) => c,
            (Catchall::YesCatchall(r), c2) => {
                if r.is_none() {
                    c2
                } else {
                    Catchall::YesCatchall(r)
                }
            }
        }
    }
}

impl Null for Catchall {
    fn null(&self) -> bool {
        matches!(self, Catchall::NoCatchall)
    }
}

impl crate::position::KillRange for Catchall {
    fn kill_range(self) -> Self {
        match self {
            Catchall::YesCatchall(_) => Catchall::YesCatchall(crate::position::Range::None),
            Catchall::NoCatchall => Catchall::NoCatchall,
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Expanded ellipsis                                                          */
/* -------------------------------------------------------------------------- */

/// When the ellipsis in a clause is expanded, we remember that we did so,
/// together with the number of with-arguments included in the expansion.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub enum ExpandedEllipsis {
    ExpandedEllipsis {
        range: crate::position::Range,
        with_args: i32,
    },
    #[default]
    NoEllipsis,
}

impl ExpandedEllipsis {
    /// Fuse the ranges and add the with-argument counts.
    pub fn append(self, other: ExpandedEllipsis) -> ExpandedEllipsis {
        match (self, other) {
            (ExpandedEllipsis::NoEllipsis, e) => e,
            (e, ExpandedEllipsis::NoEllipsis) => e,
            (
                ExpandedEllipsis::ExpandedEllipsis {
                    range: r1,
                    with_args: k1,
                },
                ExpandedEllipsis::ExpandedEllipsis {
                    range: r2,
                    with_args: k2,
                },
            ) => ExpandedEllipsis::ExpandedEllipsis {
                range: r1.fuse(&r2),
                with_args: k1 + k2,
            },
        }
    }
}

impl Null for ExpandedEllipsis {
    fn null(&self) -> bool {
        matches!(self, ExpandedEllipsis::NoEllipsis)
    }
}

impl crate::position::KillRange for ExpandedEllipsis {
    fn kill_range(self) -> Self {
        match self {
            ExpandedEllipsis::ExpandedEllipsis { with_args, .. } => {
                ExpandedEllipsis::ExpandedEllipsis {
                    range: crate::position::Range::None,
                    with_args,
                }
            }
            ExpandedEllipsis::NoEllipsis => ExpandedEllipsis::NoEllipsis,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::position::{Interval, KillRange, Position, Range, SrcFile};

    fn range(a: u32, b: u32) -> Range {
        Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(a, 1, a), Position::new(b, 1, b)),
        )
    }

    #[test]
    fn is_main_is_conjunctive_with_unit_is_main() {
        assert_eq!(IsMain::IsMain.append(IsMain::IsMain), IsMain::IsMain);
        assert_eq!(IsMain::IsMain.append(IsMain::NotMain), IsMain::NotMain);
        assert_eq!(IsMain::NotMain.append(IsMain::IsMain), IsMain::NotMain);
        assert_eq!(IsMain::default(), IsMain::IsMain);
    }

    #[test]
    fn display_lhs_round_trips_through_bool() {
        for b in [true, false] {
            assert_eq!(DisplayLHS::from_bool(b).to_bool(), b);
        }
    }

    #[test]
    fn catchall_keeps_the_first_real_range() {
        let r = range(1, 4);
        let c = Catchall::YesCatchall(r.clone()).append(Catchall::YesCatchall(range(7, 9)));
        assert_eq!(c, Catchall::YesCatchall(r));
        // A `YesCatchall` with no range loses to one that has a range.
        let c = Catchall::YesCatchall(Range::None).append(Catchall::YesCatchall(range(7, 9)));
        assert_eq!(c, Catchall::YesCatchall(range(7, 9)));
        assert!(Catchall::NoCatchall.null());
        assert_eq!(Catchall::YesCatchall(range(1, 2)).kill_range(), Catchall::YesCatchall(Range::None));
    }

    #[test]
    fn expanded_ellipsis_adds_with_args_and_fuses_ranges() {
        let e1 = ExpandedEllipsis::ExpandedEllipsis {
            range: range(1, 2),
            with_args: 1,
        };
        let e2 = ExpandedEllipsis::ExpandedEllipsis {
            range: range(5, 6),
            with_args: 2,
        };
        match e1.append(e2) {
            ExpandedEllipsis::ExpandedEllipsis { range: r, with_args } => {
                assert_eq!(with_args, 3);
                assert_eq!(r.intervals().len(), 2);
            }
            _ => panic!("expected an expanded ellipsis"),
        }
        assert!(ExpandedEllipsis::NoEllipsis.null());
    }

    #[test]
    fn checks_are_conjunctive() {
        use CoverageCheck::*;
        assert_eq!(YesCoverageCheck.append(YesCoverageCheck), YesCoverageCheck);
        assert_eq!(YesCoverageCheck.append(NoCoverageCheck), NoCoverageCheck);
        use PositivityCheck::*;
        assert_eq!(NoPositivityCheck.append(YesPositivityCheck), NoPositivityCheck);
        use UniverseCheck::*;
        assert_eq!(YesUniverseCheck.append(NoUniverseCheck), NoUniverseCheck);
        assert_eq!(NoUniverseCheck.append(YesUniverseCheck), NoUniverseCheck);
    }

    #[test]
    fn underscore_recognises_itself() {
        assert!(String::underscore().is_underscore());
        assert!(Symbol::underscore().is_underscore());
        assert!(!agda_utils::intern("x").is_underscore());
    }
}
