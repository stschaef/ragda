//! Mirrors `Agda.Syntax.Abstract`: the syntax after desugaring and scope
//! checking.  This is what the type checker consumes, and it is the interface
//! between the front end and the back end.
//!
//! Named `abstract_syntax` rather than `abstract` because `abstract` is a
//! reserved word in Rust.
//!
//! # Deviation from the Haskell original
//!
//! ## Node size: every variant is boxed
//!
//! The abstract tree for a library is fully live during type checking, so the
//! per-node cost is the dominant memory cost of the middle end.
//!
//! Unlike the concrete syntax — where an inline [`Range`] plus one word is the
//! natural shape — *every* abstract variant needs at least an info object, and
//! the cheapest of those ([`ExprInfo`], [`LetInfo`], [`PatInfo`]) is already a
//! whole 32-byte [`Range`].  Storing any of them inline would make every
//! [`Expr`] slot 40 bytes.  So instead each variant's entire payload lives in
//! one boxed struct named after the constructor, and the enums themselves are
//! **a tag plus a pointer**:
//!
//! | type                  | bytes |
//! |-----------------------|-------|
//! | [`Expr`]              | 16    |
//! | [`Declaration`]       | 16    |
//! | [`Pattern`]           | 16    |
//! | [`Pattern<Void>`]     | 16    |
//! | [`LetBinding`]        | 16    |
//! | [`TypedBinding`]      | 16    |
//! | [`LamBinding`]        | 16    |
//! | [`RHS`]               | 16    |
//! | [`ModuleApplication`] | 16    |
//!
//! This is a strict win over the inline-`Range` shape whenever a node occupies
//! a slot in a parent — which is every node but the root: a boxed `App` costs
//! 16 bytes in the parent plus one allocation for the payload, against 40
//! bytes in the parent plus one allocation for the same payload.  It also
//! makes a `Box<[NamedArg<Expr>]>` argument list 2.5x denser.  The sizes are
//! asserted in the tests at the bottom of this file so that a later change
//! that inflates a variant fails loudly.
//!
//! What is *not* at the floor is the record types that embed a name by value.
//! Measured alongside the above (x86-64, `agda_syntax` as of this port):
//! [`BindName`] 296, `QName` 320, `NamedArg<Expr>` 248, [`Binder`] 312,
//! [`LHSCore`] 344, [`LHS`] 416, [`SpineLHS`] 408, [`Clause`] 504,
//! [`ProblemEq`] 24, [`WhereDeclarations`] 24.  Every one
//! of those is dominated by `abstract_syntax::name::Name` (296 bytes, two
//! `concrete::Name`s and a `Fixity_` inline) and by `common::ArgInfo`; none of
//! it is this module's to fix, and boxing around it here would only hide the
//! problem from whoever shrinks `Name`.  The enums above stay 16 bytes
//! whatever happens to `Name`.
//!
//! The payload structs are an artifact of the boxing — they have no upstream
//! counterpart — and several of their natural names would collide (upstream's
//! `Pragma` is both a `Declaration` constructor and a type; `Field` is both a
//! `Declaration` constructor and a type alias).  They therefore live in the
//! nested modules [`expr`], [`decl`], [`pat`], [`rhs`] and [`binding`], named
//! after the enum they belong to.  Nothing else moves.
//!
//! ## Lists
//!
//! Finished child lists are `Box<[T]>` (16 bytes), not `Vec<T>` (24 plus
//! slack): the abstract tree is built once by the scope checker and thereafter
//! only read.  The exception is [`LHSCore`], which is a transient builder that
//! `lhsCoreApp` appends to.
//!
//! ## Other deviations
//!
//! * `Data.Void` is [`Void`] = [`std::convert::Infallible`].
//! * `Map`/`Set` become `BTreeMap`/`BTreeSet`.  Upstream's `Data.Map` is
//!   ordered, and the abstract syntax's maps ([`ScopeCopyInfo`],
//!   [`GeneralizeTelescope`]) are iterated in key order in places where the
//!   order is observable in generated names.
//! * `Set1 QName` in [`Expr::Generalized`] is a [`List1<QName>`] kept sorted
//!   and duplicate-free, matching the alias `crate::concrete::Set1`.  Build it
//!   with [`generalized`], which enforces the invariant.
//! * The `Null` class becomes [`Default`] plus inherent `is_null`; the
//!   `Foldable`-derived classes (`AnyAbstract`, `SubstExpr`, ...) become
//!   traits with explicit per-type impls.
//! * `Clause' lhs` is [`Clause<Lhs>`] with `Lhs` defaulting to [`LHS`].
//!
//! # Invariants
//!
//! * A [`WhereDeclarations::decls`], when present, is a
//!   [`Declaration::Section`]; [`WhereDeclarations::invariant`] checks it.
//! * [`RHS::RewriteRHS`]'s `rhs` field is never itself a `RewriteRHS`;
//!   [`RHS::invariant`] checks it.
//! * [`Expr::Generalized`]'s name set is non-empty, sorted and duplicate-free.

pub mod name;
pub mod pattern;
pub mod pattern_synonyms;
pub mod used_names;
pub mod views;

use crate::common::{
    Arg, ArgInfo, BackendName, BinderNameOrigin, Catchall, Erased, ForceRecordEta,
    Hiding, ImportDirective as CommonImportDirective, ImportedName as CommonImportedName,
    InteractionId, KwRange, LensHiding, Named, NamedArg, OverlapMode, PositivityCheck,
    ProjOrigin, RString, Ranged, Renaming as CommonRenaming, RecordDirectives as CommonRecordDirectives,
    RewriteEqn as CommonRewriteEqn, UniverseCheck, WithHiding,
};
use crate::common::aspect::Aspects;
use crate::concrete::fixity::PragmaPolarities;
use crate::concrete::{self as c, FieldAssignment, TacticAttribute as CTacticAttribute};
use crate::info::{
    default_app_info_, expr_no_range, AppInfo, ConPatInfo, DefInfo as DefInfo_, ExprInfo, LHSInfo,
    LetInfo, MetaInfo, ModuleInfo, MutualInfo, PatInfo,
};
use crate::literal::Literal;
use crate::position::{fuse_range, fuse_ranges, HasRange, KillRange, Range, SetRange};
use crate::scope::base::{ResolvedName, ScopeInfo};
use agda_utils::List1;
use std::collections::{BTreeMap, BTreeSet};

pub use name::{
    AbstractName, AmbiguousQName, KindOfName, ModuleName, Name, NameId, QName, QNamed, Suffix,
};

/// `Data.Void`.
pub type Void = std::convert::Infallible;

/// `killRange` on the uninhabited type, needed by `KillRange (Pattern' Void)`.
impl KillRange for Void {
    fn kill_range(self) -> Void {
        match self {}
    }
}

impl KillRange for RecordAssign {
    fn kill_range(self) -> RecordAssign {
        match self {
            RecordAssign::Field(a) => RecordAssign::Field(a.kill_range()),
            RecordAssign::Module(m, xs) => RecordAssign::Module(m.kill_range(), xs),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Small helpers                                                              */
/* -------------------------------------------------------------------------- */

/// `killRange` over a finished child list.
///
/// `KillRange` consumes its receiver, so there is no blanket impl for
/// `Box<[T]>` in `crate::position` to lean on.
pub(crate) fn kill_slice<T: KillRange>(xs: Box<[T]>) -> Box<[T]> {
    xs.into_vec().into_iter().map(KillRange::kill_range).collect()
}

/// `killRange` over a non-empty child list.
pub(crate) fn kill_list1<T: KillRange>(xs: List1<T>) -> List1<T> {
    xs.map(KillRange::kill_range)
}

/// `killRange` over an optional boxed child.
pub(crate) fn kill_opt_box<T: KillRange>(x: Option<Box<T>>) -> Option<Box<T>> {
    x.map(|b| Box::new((*b).kill_range()))
}

/* -------------------------------------------------------------------------- */
/* Binding names                                                              */
/* -------------------------------------------------------------------------- */

/// A [`Name`] in a *binding* position.
///
/// The point of the newtype is its `Eq`/`Ord`: they also compare
/// `nameConcrete`, whereas [`Name`]'s compare the [`NameId`] alone.  With
/// `--caching` Agda compares abstract syntax to decide whether it may reuse an
/// earlier type-checking result, and there two binders can share a `NameId`
/// yet mean different things — `{_ : A} -> ..` against `{r : A} -> ..`.
#[derive(Clone, Debug)]
pub struct BindName(pub Name);

/// `mkBindName`.
pub fn mk_bind_name(x: Name) -> BindName {
    BindName(x)
}

impl BindName {
    /// `unBind`.
    pub fn un_bind(&self) -> &Name {
        &self.0
    }

    /// `unBind`, by value.
    pub fn into_un_bind(self) -> Name {
        self.0
    }
}

impl PartialEq for BindName {
    fn eq(&self, other: &Self) -> bool {
        self.0.id == other.0.id && self.0.concrete == other.0.concrete
    }
}

impl Eq for BindName {}

impl PartialOrd for BindName {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for BindName {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0
            .id
            .cmp(&other.0.id)
            .then_with(|| self.0.concrete.cmp(&other.0.concrete))
    }
}

impl HasRange for BindName {
    fn range(&self) -> Range {
        self.0.range()
    }
}

impl KillRange for BindName {
    fn kill_range(self) -> BindName {
        BindName(self.0.kill_range())
    }
}

impl SetRange for BindName {
    fn set_range(self, r: Range) -> BindName {
        BindName(self.0.set_range(r))
    }
}

/* -------------------------------------------------------------------------- */
/* Expressions                                                                */
/* -------------------------------------------------------------------------- */

/// `type Args = [NamedArg Expr]`.
pub type Args = Box<[NamedArg<Expr>]>;

/// Types are just expressions.  Use this alias to hint that an expression is
/// meant to be a type.
pub type Type = Expr;

/// `type DefInfo = DefInfo' Expr`.
pub type DefInfo = DefInfo_<Expr>;

/// `type TacticAttribute = TacticAttribute' Expr`.
pub type TacticAttribute = CTacticAttribute<Expr>;

/// `type ImportDirective = ImportDirective' QName ModuleName`.
pub type ImportDirective = CommonImportDirective<QName, ModuleName>;
/// `type Renaming = Renaming' QName ModuleName`.
pub type Renaming = CommonRenaming<QName, ModuleName>;
/// `type ImportedName = ImportedName' QName ModuleName`.
pub type ImportedName = CommonImportedName<QName, ModuleName>;

/// `type Assign = FieldAssignment' Expr`.
pub type Assign = FieldAssignment<Expr>;
/// `type Assigns = [Assign]`.
pub type Assigns = Box<[Assign]>;

/// `type RecordAssign = Either Assign ModuleName`.
///
/// Deviation: a named enum rather than `Either`, matching
/// `crate::concrete::RecordAssignment`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecordAssign {
    /// `Left`: an ordinary field assignment `x = e`.
    Field(Assign),
    /// `Right`: a module part.
    ///
    /// Deviation: upstream carries only the `ModuleName`, and
    /// `expandModuleAssigns` (`Rules/Term.hs:1085`) reads the module's
    /// exported names back out of the scope with `getNamedScope m` at type
    /// checking time.  This port's batch type checker carries no scope, so the
    /// scope checker takes the same `exportedNamesInScope` snapshot when it
    /// builds the node (see [`ModuleExports`]).
    Module(ModuleName, ModuleExports),
}

/// `exportedNamesInScope <$> getNamedScope m`, taken by the scope checker for
/// a module part of a record expression.
///
/// The map is an `im::OrdMap`, so the snapshot is a refcount bump.  Equality
/// compares names and kinds only (`AbstractName` has no `Eq` of its own).
#[derive(Clone, Debug, Default)]
pub struct ModuleExports(pub crate::scope::base::NamesInScope);

impl PartialEq for ModuleExports {
    fn eq(&self, other: &Self) -> bool {
        self.0.len() == other.0.len()
            && self.0.iter().zip(other.0.iter()).all(|((x, ns), (y, ms))| {
                x == y
                    && ns.len() == ms.len()
                    && ns.iter().zip(ms.iter()).all(|(n, m)| n.name == m.name && n.kind == m.kind)
            })
    }
}
impl Eq for ModuleExports {}

/// `type RecordAssigns = [RecordAssign]`.
pub type RecordAssigns = Box<[RecordAssign]>;

/// Boxed payloads of the [`Expr`] variants.
///
/// These types have no upstream counterpart; see the module documentation.
pub mod expr {
    use super::*;

    /// Payload of [`Expr::Def_`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Def_ {
        pub name: QName,
        pub suffix: Suffix,
    }

    /// Payload of [`Expr::Proj`].
    #[derive(Clone, Debug)]
    pub struct Proj {
        pub origin: ProjOrigin,
        pub name: AmbiguousQName,
    }

    /// Payload of [`Expr::Lit`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Lit {
        pub info: ExprInfo,
        pub literal: Literal,
    }

    /// Payload of [`Expr::QuestionMark`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct QuestionMark {
        pub info: MetaInfo,
        /// Usually the same as `info.number`; see [`MetaInfo::number`].
        pub id: InteractionId,
    }

    /// Payload of [`Expr::Dot`]: `.e`, for a postfix projection.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Dot {
        pub info: ExprInfo,
        pub expr: Expr,
    }

    /// Payload of [`Expr::App`]: ordinary binary application.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct App {
        pub info: AppInfo,
        pub fun: Expr,
        pub arg: NamedArg<Expr>,
    }

    /// Payload of [`Expr::WithApp`]: `e | e1 | .. | en`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct WithApp {
        pub info: ExprInfo,
        pub fun: Expr,
        pub args: List1<Expr>,
    }

    /// Payload of [`Expr::Lam`]: `λ b → e`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Lam {
        pub info: ExprInfo,
        pub binding: LamBinding,
        pub body: Expr,
    }

    /// Payload of [`Expr::AbsurdLam`]: `λ()` or `λ{}`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct AbsurdLam {
        pub info: ExprInfo,
        pub hiding: Hiding,
    }

    /// Payload of [`Expr::ExtendedLam`]: `λ where`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct ExtendedLam {
        pub info: ExprInfo,
        pub def_info: DefInfo,
        pub erased: Erased,
        pub name: QName,
        pub clauses: List1<Clause>,
    }

    /// Payload of [`Expr::Pi`]: the dependent function space `Γ → A`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Pi {
        pub info: ExprInfo,
        pub telescope: Telescope1,
        pub body: Type,
    }

    /// Payload of [`Expr::Generalized`]: like a `Pi`, but the order of the
    /// generalised variables is not yet known.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Generalized {
        /// Non-empty, sorted, duplicate-free; see [`super::generalized`].
        pub names: List1<QName>,
        pub body: Type,
    }

    /// Payload of [`Expr::Fun`]: the non-dependent function space.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Fun {
        pub info: ExprInfo,
        pub domain: Arg<Type>,
        pub codomain: Type,
    }

    /// Payload of [`Expr::Let`]: `let bs in e`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Let {
        pub info: ExprInfo,
        pub bindings: List1<LetBinding>,
        pub body: Expr,
    }

    /// Payload of [`Expr::Rec`]: record construction.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Rec {
        /// Range of the `record` keyword.
        pub kw: KwRange,
        pub info: ExprInfo,
        pub assigns: RecordAssigns,
    }

    /// Payload of [`Expr::RecUpdate`]: record update.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct RecUpdate {
        /// Range of the `record` keyword.
        pub kw: KwRange,
        pub info: ExprInfo,
        pub expr: Expr,
        pub assigns: Assigns,
    }

    /// Payload of [`Expr::RecWhere`]: a `record where` expression.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct RecWhere {
        /// Range of the `record` keyword.
        pub kw: KwRange,
        pub info: ExprInfo,
        pub bindings: Box<[LetBinding]>,
        pub assigns: Assigns,
    }

    /// Payload of [`Expr::RecUpdateWhere`]: a `record e where` expression.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct RecUpdateWhere {
        /// Range of the `record` keyword.
        pub kw: KwRange,
        pub info: ExprInfo,
        pub expr: Expr,
        pub bindings: Box<[LetBinding]>,
        pub assigns: Assigns,
    }

    /// Payload of [`Expr::ScopedExpr`]: a scope annotation left by the scope
    /// checker.
    #[derive(Clone, Debug)]
    pub struct ScopedExpr {
        pub scope: ScopeInfo,
        pub expr: Expr,
    }

    /// Payload of [`Expr::Qualified`]: remembers the module name of a
    /// qualified `do` block.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Qualified {
        pub module: ModuleName,
        pub expr: Expr,
    }

    /// Payload of [`Expr::Highlighted`]: for printing annotated terms produced
    /// by the type checker.
    #[derive(Clone, Debug)]
    pub struct Highlighted {
        pub aspects: Aspects,
        pub expr: Expr,
    }
}

/// Expressions after scope checking: operators are parsed and names resolved.
///
/// `size_of::<Expr>() == 16`; see the module documentation.
#[derive(Debug)]
pub enum Expr {
    /// Bound variable.
    Var(Box<Name>),
    /// `Def'`: a constant — axiom, function, data or record type — with a
    /// possible suffix.  Use [`Expr::def`] for the suffix-free case, which
    /// upstream spells with the `Def` pattern synonym.
    Def_(Box<expr::Def_>),
    /// Projection (possibly overloaded).
    Proj(Box<expr::Proj>),
    /// Constructor (possibly overloaded).
    Con(Box<AmbiguousQName>),
    /// Pattern synonym.
    PatternSyn(Box<AmbiguousQName>),
    /// Macro.
    Macro(Box<QName>),
    /// Literal.
    Lit(Box<expr::Lit>),
    /// Meta variable for interaction, `?n`.
    QuestionMark(Box<expr::QuestionMark>),
    /// Meta variable for a hidden argument; must be inferred locally.
    Underscore(Box<MetaInfo>),
    /// `.e`, for a postfix projection.
    Dot(Box<expr::Dot>),
    /// Ordinary (binary) application.
    App(Box<expr::App>),
    /// With application.
    WithApp(Box<expr::WithApp>),
    /// `λ bs → e`.
    Lam(Box<expr::Lam>),
    /// `λ()` or `λ{}`.
    AbsurdLam(Box<expr::AbsurdLam>),
    /// `λ where { ... }`, desugared to a top-level function.
    ExtendedLam(Box<expr::ExtendedLam>),
    /// Dependent function space `Γ → A`.
    Pi(Box<expr::Pi>),
    /// Like a `Pi`, but the ordering of the variables is not known.
    Generalized(Box<expr::Generalized>),
    /// Non-dependent function space.
    Fun(Box<expr::Fun>),
    /// `let bs in e`.
    Let(Box<expr::Let>),
    /// Record construction.
    Rec(Box<expr::Rec>),
    /// Record update.
    RecUpdate(Box<expr::RecUpdate>),
    /// `record where` expression.
    RecWhere(Box<expr::RecWhere>),
    /// `record e where` expression.
    RecUpdateWhere(Box<expr::RecUpdateWhere>),
    /// Quote an identifier.
    Quote(Box<ExprInfo>),
    /// Quote a term.
    QuoteTerm(Box<ExprInfo>),
    /// The splicing construct.
    Unquote(Box<ExprInfo>),
    /// Scope annotation left by the scope checker.
    ScopedExpr(Box<expr::ScopedExpr>),
    /// Remembers the module name of a qualified `do` block.
    Qualified(Box<expr::Qualified>),
    /// For printing annotated terms produced by the type checker.
    Highlighted(Box<expr::Highlighted>),
    /// For printing `DontCare` from `Agda.Syntax.Internal`.
    DontCare(Box<Expr>),
}

/// Derived-equivalent `Clone`, run through
/// [`agda_utils::stack::ensure_sufficient_stack`]: the tree is as deep as the
/// user's source nests, and a derived `clone` would recurse on the stack.
impl Clone for Expr {
    fn clone(&self) -> Self {
        agda_utils::stack::ensure_sufficient_stack(|| match self {
            Self::Var(x0) => Self::Var(x0.clone()),
            Self::Def_(x0) => Self::Def_(x0.clone()),
            Self::Proj(x0) => Self::Proj(x0.clone()),
            Self::Con(x0) => Self::Con(x0.clone()),
            Self::PatternSyn(x0) => Self::PatternSyn(x0.clone()),
            Self::Macro(x0) => Self::Macro(x0.clone()),
            Self::Lit(x0) => Self::Lit(x0.clone()),
            Self::QuestionMark(x0) => Self::QuestionMark(x0.clone()),
            Self::Underscore(x0) => Self::Underscore(x0.clone()),
            Self::Dot(x0) => Self::Dot(x0.clone()),
            Self::App(x0) => Self::App(x0.clone()),
            Self::WithApp(x0) => Self::WithApp(x0.clone()),
            Self::Lam(x0) => Self::Lam(x0.clone()),
            Self::AbsurdLam(x0) => Self::AbsurdLam(x0.clone()),
            Self::ExtendedLam(x0) => Self::ExtendedLam(x0.clone()),
            Self::Pi(x0) => Self::Pi(x0.clone()),
            Self::Generalized(x0) => Self::Generalized(x0.clone()),
            Self::Fun(x0) => Self::Fun(x0.clone()),
            Self::Let(x0) => Self::Let(x0.clone()),
            Self::Rec(x0) => Self::Rec(x0.clone()),
            Self::RecUpdate(x0) => Self::RecUpdate(x0.clone()),
            Self::RecWhere(x0) => Self::RecWhere(x0.clone()),
            Self::RecUpdateWhere(x0) => Self::RecUpdateWhere(x0.clone()),
            Self::Quote(x0) => Self::Quote(x0.clone()),
            Self::QuoteTerm(x0) => Self::QuoteTerm(x0.clone()),
            Self::Unquote(x0) => Self::Unquote(x0.clone()),
            Self::ScopedExpr(x0) => Self::ScopedExpr(x0.clone()),
            Self::Qualified(x0) => Self::Qualified(x0.clone()),
            Self::Highlighted(x0) => Self::Highlighted(x0.clone()),
            Self::DontCare(x0) => Self::DontCare(x0.clone()),
        })
    }
}

/// Upstream's `CannotQuote` sub-error (`Options/Errors.hs`), which is the
/// *whole* of what `quote` can fail with.
///
/// It is spelled here, in `agda-syntax`, rather than in either of the two
/// crates that raise it, because both do: `quote` in a term is a
/// `TypeError` from `agda_tc::rules::term` and `quote` in a pattern is a
/// `ScopeError` from `translation::concrete_to_abstract`, and upstream's
/// `errorNameString` gives them the same five dotted tags.  A golden says
/// `error: [CannotQuote.Expression]` whichever side raised it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CannotQuote {
    /// `CannotQuoteNothing`: a bare `quote`, applied to nothing.
    Nothing,
    /// `CannotQuoteHidden`: `quote {x}` — the argument is not visible.
    Hidden,
    /// `CannotQuoteAmbiguous`: the argument is a name with more than one
    /// alternative.
    Ambiguous,
    /// `CannotQuoteExpression`: the argument is not a defined name.
    Expression,
    /// `CannotQuotePattern`: in a pattern, the argument is not even an
    /// identifier (a wildcard, a literal, an absurd pattern).  Upstream has no
    /// such case on the *term* side, where the argument is always an `A.Expr`
    /// and [`CannotQuote::Expression`] covers it.
    Pattern,
}

impl CannotQuote {
    /// `errorNameString`: the tag a `test/Fail` golden carries in
    /// `error: [...]`.
    pub fn error_name(self) -> &'static str {
        match self {
            CannotQuote::Nothing => "CannotQuote.Nothing",
            CannotQuote::Hidden => "CannotQuote.Hidden",
            CannotQuote::Ambiguous => "CannotQuote.Ambiguous",
            CannotQuote::Expression => "CannotQuote.Expression",
            CannotQuote::Pattern => "CannotQuote.Pattern",
        }
    }
}

/// The answer [`Expr::quoted_name`] gives, split the way upstream's
/// `CannotQuote` sub-error is split (`Options/Errors.hs`: `CannotQuote.Ambiguous`
/// and `CannotQuote.Expression`) so that each caller can report the case it is
/// in rather than collapsing both into one message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuotedName<'a> {
    /// `return x`.
    Name(&'a QName),
    /// `CannotQuoteAmbiguous`: a `Proj` or `Con` with more than one
    /// alternative.  **Not** the same as [`QuotedName::NotAName`]: the
    /// expression *is* a name, the scope checker just does not know which.
    Ambiguous,
    /// `CannotQuoteExpression`: anything else, including a variable, a
    /// literal, an application, and a `Def'` carrying a suffix.
    NotAName,
}

impl Expr {
    /// The `Def` pattern synonym: `Def' x NoSuffix`.
    pub fn def(x: QName) -> Expr {
        Expr::Def_(Box::new(expr::Def_ {
            name: x,
            suffix: Suffix::NoSuffix,
        }))
    }

    /// Match the `Def` pattern synonym.
    pub fn as_def(&self) -> Option<&QName> {
        match self {
            Expr::Def_(d) if d.suffix == Suffix::NoSuffix => Some(&d.name),
            _ => None,
        }
    }

    /// `quotedName` (`TypeChecking/Quote.hs:32`): which `QName` a `quote`
    /// argument names, or why it names none.
    ///
    /// ```haskell
    /// quotedName = \case
    ///   A.Def' x NoSuffix -> return x
    ///   A.Macro x         -> return x
    ///   A.Proj _o p       -> unambiguous p
    ///   A.Con c           -> unambiguous c
    ///   A.ScopedExpr _ e  -> quotedName e
    ///   e -> typeError $ CannotQuote $ CannotQuoteExpression e
    /// ```
    ///
    /// It lives here rather than in `agda_tc` because upstream calls it from
    /// *both* sides of the port's crate split: `Rules/Term.hs`'s `A.Quote`
    /// arm (the type checker) and `ConcreteToAbstract.hs`'s
    /// `AppP (QuoteP _) p` arm (the scope checker), which turns `quote x` in
    /// a pattern into `A.LitP (LitQName x)`.  Two transcriptions of one
    /// six-line function is exactly how the two sides drift apart.
    ///
    /// The `NoSuffix` guard is upstream's and is load-bearing: `A.Def' x s`
    /// with a suffix is `Set₁` written as the *name* `Set` plus the subscript,
    /// and `quote Set₁` is a `CannotQuote` upstream (issue #7514) because the
    /// name `Set₁` is not in the signature.  [`Expr::as_def`] already carries
    /// that guard, so this reuses it rather than matching `Def_` again.
    pub fn quoted_name(&self) -> QuotedName<'_> {
        let mut e = self;
        loop {
            // `A.ScopedExpr _ e -> quotedName e`.  `Qualified` is this port's
            // own wrapper for the module name of a qualified `do` block and is
            // transparent everywhere else too (`rules::term::scoped_expr`).
            match e {
                Expr::ScopedExpr(s) => e = &s.expr,
                Expr::Qualified(q) => e = &q.expr,
                _ => break,
            }
        }
        match e {
            Expr::Macro(x) => QuotedName::Name(x),
            Expr::Proj(p) => match p.name.get_unambiguous() {
                Some(x) => QuotedName::Name(x),
                None => QuotedName::Ambiguous,
            },
            Expr::Con(c) => match c.get_unambiguous() {
                Some(x) => QuotedName::Name(x),
                None => QuotedName::Ambiguous,
            },
            _ => match e.as_def() {
                Some(x) => QuotedName::Name(x),
                None => QuotedName::NotAName,
            },
        }
    }

    /// `Def' x s`.
    pub fn def_(x: QName, s: Suffix) -> Expr {
        Expr::Def_(Box::new(expr::Def_ {
            name: x,
            suffix: s,
        }))
    }

    /// `underscore` of the `Underscore` instance.
    pub fn underscore() -> Expr {
        Expr::Underscore(Box::new(MetaInfo::empty()))
    }

    /// `isUnderscore` of the `Underscore` instance.
    pub fn is_underscore(&self) -> bool {
        matches!(self, Expr::Underscore(_))
    }

    /// `app`: apply an expression to a spine of arguments.
    pub fn app(self, args: impl IntoIterator<Item = NamedArg<Expr>>) -> Expr {
        args.into_iter().fold(self, |f, a| {
            Expr::App(Box::new(expr::App {
                info: default_app_info_(),
                fun: f,
                arg: a,
            }))
        })
    }
}

/// `generalized`: the smart constructor for [`Expr::Generalized`].
///
/// With an empty set of names there is nothing to generalise, so the body is
/// returned unchanged — that is upstream's `Set1.ifNull`.  The names are
/// sorted and de-duplicated, which is what makes the `List1` stand in for a
/// `Set1`.
pub fn generalized(names: BTreeSet<QName>, body: Type) -> Type {
    match List1::from_vec(names.into_iter().collect()) {
        None => body,
        Some(names) => Expr::Generalized(Box::new(expr::Generalized { names, body })),
    }
}

/// `mkPi`: `Pi` unless the telescope is empty.
pub fn mk_pi(info: ExprInfo, tel: Telescope, body: Type) -> Type {
    match List1::from_vec(tel.into_vec()) {
        None => body,
        Some(telescope) => Expr::Pi(Box::new(expr::Pi {
            info,
            telescope,
            body,
        })),
    }
}

/// `mkLet`: `Let` unless there are no bindings.
pub fn mk_let(info: ExprInfo, ds: Vec<LetBinding>, body: Expr) -> Expr {
    match List1::from_vec(ds) {
        None => body,
        Some(bindings) => Expr::Let(Box::new(expr::Let {
            info,
            bindings,
            body,
        })),
    }
}

/// `lambdaLiftExpr`: wrap an expression in one `λ` per name, outermost first.
pub fn lambda_lift_expr(ns: &[WithHiding<Name>], e: Expr) -> Expr {
    ns.iter().rev().fold(e, |body, n| {
        let mut b = crate::common::default_named_arg(mk_binder_(n.thing.clone()));
        b.set_hiding(n.hiding);
        Expr::Lam(Box::new(expr::Lam {
            info: expr_no_range(),
            binding: mk_domain_free(b),
            body,
        }))
    })
}

impl HasRange for Expr {
    fn range(&self) -> Range {
        match self {
            Expr::Var(x) => x.range(),
            Expr::Def_(d) => d.name.range(),
            Expr::Proj(p) => p.name.range(),
            Expr::Con(x) => x.range(),
            Expr::PatternSyn(x) => x.range(),
            Expr::Macro(x) => x.range(),
            Expr::Lit(l) => l.info.range(),
            Expr::QuestionMark(q) => q.info.range(),
            Expr::Underscore(i) => i.range(),
            Expr::Dot(d) => d.info.range(),
            Expr::App(a) => a.info.range(),
            Expr::WithApp(a) => a.info.range(),
            Expr::Lam(l) => l.info.range(),
            Expr::AbsurdLam(l) => l.info.range(),
            Expr::ExtendedLam(l) => l.info.range(),
            Expr::Pi(p) => p.info.range(),
            Expr::Generalized(g) => g.body.range(),
            Expr::Fun(f) => f.info.range(),
            Expr::Let(l) => l.info.range(),
            Expr::Rec(r) => r.info.range(),
            Expr::RecUpdate(r) => r.info.range(),
            Expr::RecWhere(r) => r.info.range(),
            Expr::RecUpdateWhere(r) => r.info.range(),
            Expr::Quote(i) | Expr::QuoteTerm(i) | Expr::Unquote(i) => i.range(),
            Expr::ScopedExpr(s) => s.expr.range(),
            Expr::Qualified(q) => q.expr.range(),
            Expr::Highlighted(h) => h.expr.range(),
            // Upstream: `getRange (DontCare{}) = noRange`.
            Expr::DontCare(_) => Range::None,
        }
    }
}

impl KillRange for Expr {
    fn kill_range(self) -> Expr {
        match self {
            Expr::Var(x) => Expr::Var(x.kill_range()),
            Expr::Def_(d) => Expr::Def_(Box::new(expr::Def_ {
                name: d.name.kill_range(),
                // `instance KillRange Suffix where killRange = id`.
                suffix: d.suffix,
            })),
            Expr::Proj(p) => Expr::Proj(Box::new(expr::Proj {
                origin: p.origin,
                name: p.name.kill_range(),
            })),
            Expr::Con(x) => Expr::Con(x.kill_range()),
            Expr::PatternSyn(x) => Expr::PatternSyn(x.kill_range()),
            Expr::Macro(x) => Expr::Macro(x.kill_range()),
            Expr::Lit(l) => Expr::Lit(Box::new(expr::Lit {
                info: l.info.kill_range(),
                literal: l.literal.kill_range(),
            })),
            Expr::QuestionMark(q) => Expr::QuestionMark(Box::new(expr::QuestionMark {
                info: q.info.kill_range(),
                id: q.id,
            })),
            Expr::Underscore(i) => Expr::Underscore(i.kill_range()),
            Expr::Dot(d) => Expr::Dot(Box::new(expr::Dot {
                info: d.info.kill_range(),
                expr: d.expr.kill_range(),
            })),
            Expr::App(a) => Expr::App(Box::new(expr::App {
                info: a.info.kill_range(),
                fun: a.fun.kill_range(),
                arg: a.arg.kill_range(),
            })),
            Expr::WithApp(a) => Expr::WithApp(Box::new(expr::WithApp {
                info: a.info.kill_range(),
                fun: a.fun.kill_range(),
                args: kill_list1(a.args),
            })),
            Expr::Lam(l) => Expr::Lam(Box::new(expr::Lam {
                info: l.info.kill_range(),
                binding: l.binding.kill_range(),
                body: l.body.kill_range(),
            })),
            Expr::AbsurdLam(l) => Expr::AbsurdLam(Box::new(expr::AbsurdLam {
                info: l.info.kill_range(),
                hiding: l.hiding.kill_range(),
            })),
            Expr::ExtendedLam(l) => Expr::ExtendedLam(Box::new(expr::ExtendedLam {
                info: l.info.kill_range(),
                def_info: l.def_info.kill_range(),
                erased: l.erased.kill_range(),
                name: l.name.kill_range(),
                clauses: kill_list1(l.clauses),
            })),
            Expr::Pi(p) => Expr::Pi(Box::new(expr::Pi {
                info: p.info.kill_range(),
                telescope: kill_list1(p.telescope),
                body: p.body.kill_range(),
            })),
            Expr::Generalized(g) => Expr::Generalized(Box::new(expr::Generalized {
                // Upstream: `killRangeN (Generalized s) x` — the set survives.
                names: g.names,
                body: g.body.kill_range(),
            })),
            Expr::Fun(f) => Expr::Fun(Box::new(expr::Fun {
                info: f.info.kill_range(),
                domain: f.domain.kill_range(),
                codomain: f.codomain.kill_range(),
            })),
            Expr::Let(l) => Expr::Let(Box::new(expr::Let {
                info: l.info.kill_range(),
                bindings: kill_list1(l.bindings),
                body: l.body.kill_range(),
            })),
            Expr::Rec(r) => Expr::Rec(Box::new(expr::Rec {
                kw: r.kw.kill_range(),
                info: r.info.kill_range(),
                assigns: kill_slice(r.assigns),
            })),
            Expr::RecUpdate(r) => Expr::RecUpdate(Box::new(expr::RecUpdate {
                kw: r.kw.kill_range(),
                info: r.info.kill_range(),
                expr: r.expr.kill_range(),
                assigns: kill_slice(r.assigns),
            })),
            Expr::RecWhere(r) => Expr::RecWhere(Box::new(expr::RecWhere {
                kw: r.kw.kill_range(),
                info: r.info.kill_range(),
                bindings: kill_slice(r.bindings),
                assigns: kill_slice(r.assigns),
            })),
            Expr::RecUpdateWhere(r) => Expr::RecUpdateWhere(Box::new(expr::RecUpdateWhere {
                kw: r.kw.kill_range(),
                info: r.info.kill_range(),
                expr: r.expr.kill_range(),
                bindings: kill_slice(r.bindings),
                assigns: kill_slice(r.assigns),
            })),
            Expr::Quote(i) => Expr::Quote(i.kill_range()),
            Expr::QuoteTerm(i) => Expr::QuoteTerm(i.kill_range()),
            Expr::Unquote(i) => Expr::Unquote(i.kill_range()),
            Expr::ScopedExpr(s) => Expr::ScopedExpr(Box::new(expr::ScopedExpr {
                // Upstream: `killRangeN (ScopedExpr s) e` — the scope survives.
                scope: s.scope,
                expr: s.expr.kill_range(),
            })),
            Expr::Qualified(q) => Expr::Qualified(Box::new(expr::Qualified {
                module: q.module.kill_range(),
                expr: q.expr.kill_range(),
            })),
            Expr::Highlighted(h) => Expr::Highlighted(Box::new(expr::Highlighted {
                aspects: h.aspects,
                expr: h.expr.kill_range(),
            })),
            Expr::DontCare(e) => Expr::DontCare(e.kill_range()),
        }
    }
}

/// Does not compare [`ScopeInfo`] fields, and does not distinguish prefix from
/// postfix projections.
///
/// Ported literally, including the shape of upstream's fall-through: the
/// `RecWhere`, `RecUpdateWhere`, `Qualified` and `Highlighted` constructors
/// have no clause of their own in `instance Eq Expr`, so two of them always
/// compare unequal.  `Eq Expr` is only used to decide whether a cached
/// type-checking result may be *reused*, so a spurious inequality costs a
/// re-check and nothing else; changing it here would be a behaviour change.
impl PartialEq for Expr {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Expr::ScopedExpr(a), Expr::ScopedExpr(b)) => a.expr == b.expr,
            (Expr::Var(a), Expr::Var(b)) => a == b,
            (Expr::Def_(a), Expr::Def_(b)) => a == b,
            (Expr::Proj(a), Expr::Proj(b)) => a.name == b.name,
            (Expr::Con(a), Expr::Con(b)) => a == b,
            (Expr::PatternSyn(a), Expr::PatternSyn(b)) => a == b,
            (Expr::Macro(a), Expr::Macro(b)) => a == b,
            (Expr::Lit(a), Expr::Lit(b)) => a == b,
            (Expr::QuestionMark(a), Expr::QuestionMark(b)) => a == b,
            (Expr::Underscore(a), Expr::Underscore(b)) => a == b,
            (Expr::Dot(a), Expr::Dot(b)) => a == b,
            (Expr::App(a), Expr::App(b)) => a == b,
            (Expr::WithApp(a), Expr::WithApp(b)) => a == b,
            (Expr::Lam(a), Expr::Lam(b)) => a == b,
            (Expr::AbsurdLam(a), Expr::AbsurdLam(b)) => a == b,
            (Expr::ExtendedLam(a), Expr::ExtendedLam(b)) => a == b,
            (Expr::Pi(a), Expr::Pi(b)) => a == b,
            (Expr::Generalized(a), Expr::Generalized(b)) => a == b,
            (Expr::Fun(a), Expr::Fun(b)) => a == b,
            (Expr::Let(a), Expr::Let(b)) => a == b,
            (Expr::Rec(a), Expr::Rec(b)) => a == b,
            (Expr::RecUpdate(a), Expr::RecUpdate(b)) => a == b,
            (Expr::Quote(a), Expr::Quote(b)) => a == b,
            (Expr::QuoteTerm(a), Expr::QuoteTerm(b)) => a == b,
            (Expr::Unquote(a), Expr::Unquote(b)) => a == b,
            (Expr::DontCare(a), Expr::DontCare(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for Expr {}

impl crate::abstract_syntax::name::IsProjP for Expr {
    fn is_proj_p(&self) -> Option<(ProjOrigin, AmbiguousQName)> {
        match self {
            Expr::Proj(p) => Some((p.origin, p.name.clone())),
            Expr::ScopedExpr(s) => s.expr.is_proj_p(),
            _ => None,
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Declarations                                                               */
/* -------------------------------------------------------------------------- */

/// A renaming: each name is mapped to a non-empty list of copies.
///
/// Deviation: `Data.Map` becomes `BTreeMap`, so that iteration order is the
/// key order upstream also has.
pub type Ren<A> = BTreeMap<A, List1<A>>;

/// `renamingSize`: the size of the *range* of a renaming.
pub fn renaming_size<A>(r: &Ren<A>) -> usize {
    r.values().map(List1::len).sum()
}

/// What the scope checker computed for type-checking a module copy.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct ScopeCopyInfo {
    /// `renModules`: for each original module name, the copies to create.
    pub modules: Ren<ModuleName>,
    /// `renNames`: the same, for definitions.
    pub names: Ren<QName>,
}

impl KillRange for ScopeCopyInfo {
    fn kill_range(self) -> ScopeCopyInfo {
        fn kill_ren<A: KillRange + Ord>(r: Ren<A>) -> Ren<A> {
            r.into_iter()
                .map(|(k, v)| (k.kill_range(), kill_list1(v)))
                .collect()
        }
        ScopeCopyInfo {
            modules: kill_ren(self.modules),
            names: kill_ren(self.names),
        }
    }
}

/// How did we get our hands on the record constructor's [`QName`]?
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecordConName {
    /// The user wrote it.
    NamedRecCon(QName),
    /// We made it up.
    FreshRecCon(QName),
}

impl RecordConName {
    /// `recordConName`, the field shared by both constructors.
    pub fn record_con_name(&self) -> &QName {
        match self {
            RecordConName::NamedRecCon(x) | RecordConName::FreshRecCon(x) => x,
        }
    }
}

impl KillRange for RecordConName {
    fn kill_range(self) -> RecordConName {
        match self {
            RecordConName::NamedRecCon(x) => RecordConName::NamedRecCon(x.kill_range()),
            RecordConName::FreshRecCon(x) => RecordConName::FreshRecCon(x.kill_range()),
        }
    }
}

/// `type RecordDirectives = RecordDirectives' RecordConName`.
pub type RecordDirectives = CommonRecordDirectives<RecordConName>;

/// Only [`Declaration::Axiom`]s.
pub type TypeSignature = Declaration;
/// Only [`Declaration::Axiom`]s: a data or record constructor.
pub type Constructor = TypeSignature;
/// Only [`Declaration::Axiom`]s: a record field.
pub type FieldSignature = TypeSignature;

/// Boxed payloads of the [`Declaration`] variants.
///
/// These types have no upstream counterpart; see the module documentation.
pub mod decl {
    use super::*;

    /// Payload of [`Declaration::Axiom`]: a type signature.  It may be
    /// irrelevant, but not hidden.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Axiom {
        pub kind: KindOfName,
        pub info: DefInfo,
        pub arg_info: ArgInfo,
        /// An optional assignment of polarities to the arguments.
        pub polarities: Option<PragmaPolarities>,
        pub name: QName,
        pub ty: Type,
    }

    /// Payload of [`Declaration::Generalize`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Generalize {
        /// The (possibly empty) set of generalizable variables used in the type.
        pub vars: BTreeSet<QName>,
        pub info: DefInfo,
        pub arg_info: ArgInfo,
        pub name: QName,
        pub ty: Type,
    }

    /// Payload of [`Declaration::Field`]: a record field.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Field {
        pub info: DefInfo,
        pub name: QName,
        pub ty: Arg<Type>,
    }

    /// Payload of [`Declaration::Primitive`]: a primitive function.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Primitive {
        pub info: DefInfo,
        pub name: QName,
        pub ty: Arg<Type>,
    }

    /// Payload of [`Declaration::Mutual`]: mutually recursive definitions.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Mutual {
        pub info: MutualInfo,
        pub decls: List1<Declaration>,
    }

    /// Payload of [`Declaration::Section`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Section {
        pub range: Range,
        pub erased: Erased,
        pub name: ModuleName,
        pub telescope: GeneralizeTelescope,
        pub decls: Box<[Declaration]>,
    }

    /// Payload of [`Declaration::Apply`]: a module application.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Apply {
        pub info: ModuleInfo,
        pub erased: Erased,
        pub name: ModuleName,
        pub application: ModuleApplication,
        pub copy_info: ScopeCopyInfo,
        /// Kept for highlighting purposes.
        pub directive: ImportDirective,
    }

    /// Payload of [`Declaration::Import`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Import {
        pub info: ModuleInfo,
        pub name: ModuleName,
        /// Kept for highlighting purposes.
        pub directive: ImportDirective,
    }

    /// Payload of [`Declaration::Pragma`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Pragma {
        pub range: Range,
        pub pragma: super::Pragma,
    }

    /// Payload of [`Declaration::Open`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Open {
        pub info: ModuleInfo,
        pub name: ModuleName,
        pub directive: ImportDirective,
    }

    /// Payload of [`Declaration::FunDef`]: a sequence of function clauses.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct FunDef {
        pub info: DefInfo,
        pub name: QName,
        pub clauses: List1<Clause>,
    }

    /// Payload of [`Declaration::DataSig`]: a lone data signature.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct DataSig {
        pub info: DefInfo,
        pub erased: Erased,
        pub name: QName,
        pub telescope: GeneralizeTelescope,
        pub ty: Type,
    }

    /// Payload of [`Declaration::DataDef`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct DataDef {
        pub info: DefInfo,
        pub name: QName,
        pub positivity_check: PositivityCheck,
        pub universe_check: UniverseCheck,
        pub params: DataDefParams,
        pub constructors: Box<[Constructor]>,
    }

    /// Payload of [`Declaration::RecSig`]: a lone record signature.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct RecSig {
        pub info: DefInfo,
        pub erased: Erased,
        pub name: QName,
        pub telescope: GeneralizeTelescope,
        pub ty: Type,
    }

    /// Payload of [`Declaration::RecDef`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct RecDef {
        pub info: DefInfo,
        pub name: QName,
        pub positivity_check: PositivityCheck,
        pub universe_check: UniverseCheck,
        pub eta: ForceRecordEta,
        pub directives: RecordDirectives,
        pub params: DataDefParams,
        /// The constructor's type telescope, `(x1 : A1)..(xn : An) -> Dummy`.
        pub ty: Type,
        pub decls: Box<[Declaration]>,
    }

    /// Payload of [`Declaration::PatternSynDef`].  Only for highlighting.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct PatternSynDef {
        pub name: QName,
        pub params: Box<[WithHiding<BindName>]>,
        pub pattern: Pattern<Void>,
    }

    /// Payload of [`Declaration::UnquoteDecl`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct UnquoteDecl {
        pub mutual_info: MutualInfo,
        pub infos: Box<[DefInfo]>,
        pub names: Box<[QName]>,
        pub expr: Expr,
    }

    /// Payload of [`Declaration::UnquoteDef`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct UnquoteDef {
        pub infos: Box<[DefInfo]>,
        pub names: Box<[QName]>,
        pub expr: Expr,
    }

    /// Payload of [`Declaration::UnquoteData`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct UnquoteData {
        pub infos: Box<[DefInfo]>,
        pub name: QName,
        pub universe_check: UniverseCheck,
        pub con_infos: Box<[DefInfo]>,
        pub con_names: Box<[QName]>,
        pub expr: Expr,
    }

    /// Payload of [`Declaration::ScopedDecl`]: a scope annotation.
    #[derive(Clone, Debug)]
    pub struct ScopedDecl {
        pub scope: ScopeInfo,
        pub decls: List1<Declaration>,
    }

    /// Payload of [`Declaration::UnfoldingDecl`].
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream's `UnfoldingDecl Range [QName]` is only for highlighting the
    /// unfolded names; the block itself lives in `stOpaqueBlocks`, which
    /// `ConcreteToAbstract` writes directly because it runs in `TCM`.  This
    /// scope checker has no `TCState`, so the declaration carries the whole
    /// unsaturated `OpaqueBlock` — `opaqueId`, `opaqueParent`,
    /// `opaqueUnfolding` (`names`) and `opaqueDecls` — and the type checker
    /// rebuilds the table from it (`agda_tc::opacity::register_opaque_blocks`).
    #[derive(Clone, Debug, PartialEq, Eq, Default)]
    pub struct UnfoldingDecl {
        pub range: Range,
        pub names: Box<[QName]>,
        /// `opaqueId`.
        pub id: crate::common::OpaqueId,
        /// `opaqueParent`.
        pub parent: Option<crate::common::OpaqueId>,
        /// `opaqueDecls`: the definitions directly inside the block.
        pub decls: Box<[QName]>,
    }
}

/// A declaration after scope checking.
///
/// `size_of::<Declaration>() == 16`; see the module documentation.
#[derive(Clone, Debug)]
pub enum Declaration {
    /// Type signature.
    Axiom(Box<decl::Axiom>),
    Generalize(Box<decl::Generalize>),
    /// Record field.
    Field(Box<decl::Field>),
    /// Primitive function.
    Primitive(Box<decl::Primitive>),
    /// A bunch of mutually recursive definitions.
    Mutual(Box<decl::Mutual>),
    Section(Box<decl::Section>),
    Apply(Box<decl::Apply>),
    Import(Box<decl::Import>),
    Pragma(Box<decl::Pragma>),
    Open(Box<decl::Open>),
    /// Sequence of function clauses.
    FunDef(Box<decl::FunDef>),
    /// Lone data signature.
    DataSig(Box<decl::DataSig>),
    DataDef(Box<decl::DataDef>),
    /// Lone record signature.
    RecSig(Box<decl::RecSig>),
    RecDef(Box<decl::RecDef>),
    /// Only for highlighting purposes.
    PatternSynDef(Box<decl::PatternSynDef>),
    UnquoteDecl(Box<decl::UnquoteDecl>),
    UnquoteDef(Box<decl::UnquoteDef>),
    UnquoteData(Box<decl::UnquoteData>),
    /// Scope annotation.
    ScopedDecl(Box<decl::ScopedDecl>),
    /// Only for highlighting the unfolded names.
    UnfoldingDecl(Box<decl::UnfoldingDecl>),
}

/// `data ModuleApplication`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ModuleApplication {
    /// `tel. M args`: applies `M` to `args` and abstracts `tel`.
    SectionApp(Box<SectionApp>),
    /// `M {{...}}`.
    RecordModuleInstance(Box<ModuleName>),
}

/// Payload of [`ModuleApplication::SectionApp`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SectionApp {
    pub telescope: Telescope,
    pub module: ModuleName,
    pub args: Box<[NamedArg<Expr>]>,
}

impl KillRange for ModuleApplication {
    fn kill_range(self) -> ModuleApplication {
        match self {
            ModuleApplication::SectionApp(a) => ModuleApplication::SectionApp(Box::new(SectionApp {
                telescope: kill_slice(a.telescope),
                module: a.module.kill_range(),
                args: kill_slice(a.args),
            })),
            ModuleApplication::RecordModuleInstance(m) => {
                ModuleApplication::RecordModuleInstance(m.kill_range())
            }
        }
    }
}

/// `data Pragma`: a pragma as it survives scope checking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pragma {
    OptionsPragma(Box<[String]>),
    /// The [`ResolvedName`] is never `UnknownName`.  The name can be ambiguous,
    /// e.g. for built-in constructors.
    BuiltinPragma(Box<(RString, ResolvedName)>),
    /// Builtins that come with no definition, but declare a name for an Agda
    /// concept.
    BuiltinNoDefPragma(Box<(RString, KindOfName, QName)>),
    /// The [`Range`] is the range of the `REWRITE` keyword.
    RewritePragma(Box<(Range, Box<[QName]>)>),
    CompilePragma(Box<(Ranged<BackendName>, QName, String)>),
    ForeignPragma(Box<(Ranged<BackendName>, String)>),
    StaticPragma(Box<QName>),
    InjectivePragma(Box<QName>),
    InjectiveForInferencePragma(Box<QName>),
    /// `INLINE` when the flag is `true`, `NOINLINE` when it is `false`.
    InlinePragma(bool, Box<QName>),
    /// Mark the definition as not being projection-like.
    NotProjectionLikePragma(Box<QName>),
    /// If the definition is an instance, set its overlap mode.
    OverlapPragma(Box<(QName, OverlapMode)>),
    DisplayPragma(Box<DisplayPragma>),
}

/// Payload of [`Pragma::DisplayPragma`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DisplayPragma {
    pub name: QName,
    pub pats: Box<[NamedArg<Pattern>]>,
    pub expr: Expr,
}

impl HasRange for Declaration {
    fn range(&self) -> Range {
        match self {
            Declaration::Axiom(d) => d.info.range(),
            Declaration::Generalize(d) => d.info.range(),
            Declaration::Field(d) => d.info.range(),
            Declaration::Primitive(d) => d.info.range(),
            Declaration::Mutual(d) => d.info.range(),
            Declaration::Section(d) => d.range.clone(),
            Declaration::Apply(d) => d.info.range(),
            Declaration::Import(d) => d.info.range(),
            Declaration::Pragma(d) => d.range.clone(),
            Declaration::Open(d) => d.info.range(),
            Declaration::FunDef(d) => d.info.range(),
            Declaration::DataSig(d) => d.info.range(),
            Declaration::DataDef(d) => d.info.range(),
            Declaration::RecSig(d) => d.info.range(),
            Declaration::RecDef(d) => d.info.range(),
            Declaration::PatternSynDef(d) => d.name.range(),
            Declaration::UnquoteDecl(d) => d.infos[..].range(),
            Declaration::UnquoteDef(d) => d.infos[..].range(),
            // Upstream: `getRange (i, j)` for the two lists of DefInfos.
            Declaration::UnquoteData(d) => d.infos[..].range().fuse(&d.con_infos[..].range()),
            Declaration::ScopedDecl(d) => d.decls.as_slice().range(),
            Declaration::UnfoldingDecl(d) => d.range.clone(),
        }
    }
}

impl KillRange for Declaration {
    fn kill_range(self) -> Declaration {
        match self {
            Declaration::Axiom(d) => Declaration::Axiom(Box::new(decl::Axiom {
                // Upstream keeps the `KindOfName` and the polarities.
                kind: d.kind,
                info: d.info.kill_range(),
                arg_info: d.arg_info.kill_range(),
                polarities: d.polarities,
                name: d.name.kill_range(),
                ty: d.ty.kill_range(),
            })),
            Declaration::Generalize(d) => Declaration::Generalize(Box::new(decl::Generalize {
                vars: d.vars,
                info: d.info.kill_range(),
                arg_info: d.arg_info.kill_range(),
                name: d.name.kill_range(),
                ty: d.ty.kill_range(),
            })),
            Declaration::Field(d) => Declaration::Field(Box::new(decl::Field {
                info: d.info.kill_range(),
                name: d.name.kill_range(),
                ty: d.ty.kill_range(),
            })),
            Declaration::Primitive(d) => Declaration::Primitive(Box::new(decl::Primitive {
                info: d.info.kill_range(),
                name: d.name.kill_range(),
                ty: d.ty.kill_range(),
            })),
            Declaration::Mutual(d) => Declaration::Mutual(Box::new(decl::Mutual {
                info: d.info.kill_range(),
                decls: kill_list1(d.decls),
            })),
            Declaration::Section(d) => Declaration::Section(Box::new(decl::Section {
                range: Range::None,
                erased: d.erased.kill_range(),
                name: d.name.kill_range(),
                telescope: d.telescope.kill_range(),
                decls: kill_slice(d.decls),
            })),
            Declaration::Apply(d) => Declaration::Apply(Box::new(decl::Apply {
                info: d.info.kill_range(),
                erased: d.erased.kill_range(),
                name: d.name.kill_range(),
                application: d.application.kill_range(),
                copy_info: d.copy_info.kill_range(),
                directive: d.directive.kill_range(),
            })),
            Declaration::Import(d) => Declaration::Import(Box::new(decl::Import {
                info: d.info.kill_range(),
                name: d.name.kill_range(),
                directive: d.directive.kill_range(),
            })),
            // Upstream: `Pragma (killRange i) a` — the pragma itself survives.
            Declaration::Pragma(d) => Declaration::Pragma(Box::new(decl::Pragma {
                range: Range::None,
                pragma: d.pragma,
            })),
            Declaration::Open(d) => Declaration::Open(Box::new(decl::Open {
                info: d.info.kill_range(),
                name: d.name.kill_range(),
                directive: d.directive.kill_range(),
            })),
            Declaration::FunDef(d) => Declaration::FunDef(Box::new(decl::FunDef {
                info: d.info.kill_range(),
                name: d.name.kill_range(),
                clauses: kill_list1(d.clauses),
            })),
            Declaration::DataSig(d) => Declaration::DataSig(Box::new(decl::DataSig {
                info: d.info.kill_range(),
                erased: d.erased.kill_range(),
                name: d.name.kill_range(),
                telescope: d.telescope.kill_range(),
                ty: d.ty.kill_range(),
            })),
            Declaration::DataDef(d) => Declaration::DataDef(Box::new(decl::DataDef {
                info: d.info.kill_range(),
                name: d.name.kill_range(),
                positivity_check: d.positivity_check,
                universe_check: d.universe_check,
                params: d.params.kill_range(),
                constructors: kill_slice(d.constructors),
            })),
            Declaration::RecSig(d) => Declaration::RecSig(Box::new(decl::RecSig {
                info: d.info.kill_range(),
                erased: d.erased.kill_range(),
                name: d.name.kill_range(),
                telescope: d.telescope.kill_range(),
                ty: d.ty.kill_range(),
            })),
            Declaration::RecDef(d) => Declaration::RecDef(Box::new(decl::RecDef {
                info: d.info.kill_range(),
                name: d.name.kill_range(),
                positivity_check: d.positivity_check,
                universe_check: d.universe_check,
                eta: d.eta,
                directives: d.directives.kill_range(),
                params: d.params.kill_range(),
                ty: d.ty.kill_range(),
                decls: kill_slice(d.decls),
            })),
            Declaration::PatternSynDef(d) => {
                Declaration::PatternSynDef(Box::new(decl::PatternSynDef {
                    name: d.name.kill_range(),
                    params: kill_slice(d.params),
                    pattern: d.pattern.kill_range(),
                }))
            }
            Declaration::UnquoteDecl(d) => Declaration::UnquoteDecl(Box::new(decl::UnquoteDecl {
                mutual_info: d.mutual_info.kill_range(),
                infos: kill_slice(d.infos),
                names: kill_slice(d.names),
                expr: d.expr.kill_range(),
            })),
            Declaration::UnquoteDef(d) => Declaration::UnquoteDef(Box::new(decl::UnquoteDef {
                infos: kill_slice(d.infos),
                names: kill_slice(d.names),
                expr: d.expr.kill_range(),
            })),
            Declaration::UnquoteData(d) => Declaration::UnquoteData(Box::new(decl::UnquoteData {
                infos: kill_slice(d.infos),
                name: d.name.kill_range(),
                universe_check: d.universe_check,
                con_infos: kill_slice(d.con_infos),
                con_names: kill_slice(d.con_names),
                expr: d.expr.kill_range(),
            })),
            // Upstream: `killRangeN (ScopedDecl a) d` — the scope survives.
            Declaration::ScopedDecl(d) => Declaration::ScopedDecl(Box::new(decl::ScopedDecl {
                scope: d.scope,
                decls: kill_list1(d.decls),
            })),
            Declaration::UnfoldingDecl(d) => {
                Declaration::UnfoldingDecl(Box::new(decl::UnfoldingDecl {
                    range: Range::None,
                    names: kill_slice(d.names),
                    id: d.id,
                    parent: d.parent,
                    decls: kill_slice(d.decls),
                }))
            }
        }
    }
}

/// Does not compare [`ScopeInfo`] fields.
///
/// As for [`Expr`], ported literally: upstream's `instance Eq Declaration` has
/// no clause for `UnquoteData`, so two of those always compare unequal.
impl PartialEq for Declaration {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Declaration::ScopedDecl(a), Declaration::ScopedDecl(b)) => a.decls == b.decls,
            (Declaration::Axiom(a), Declaration::Axiom(b)) => a == b,
            (Declaration::Generalize(a), Declaration::Generalize(b)) => a == b,
            (Declaration::Field(a), Declaration::Field(b)) => a == b,
            (Declaration::Primitive(a), Declaration::Primitive(b)) => a == b,
            (Declaration::Mutual(a), Declaration::Mutual(b)) => a == b,
            (Declaration::Section(a), Declaration::Section(b)) => a == b,
            (Declaration::Apply(a), Declaration::Apply(b)) => a == b,
            (Declaration::Import(a), Declaration::Import(b)) => a == b,
            (Declaration::Pragma(a), Declaration::Pragma(b)) => a == b,
            (Declaration::Open(a), Declaration::Open(b)) => a == b,
            (Declaration::FunDef(a), Declaration::FunDef(b)) => a == b,
            (Declaration::DataSig(a), Declaration::DataSig(b)) => a == b,
            (Declaration::DataDef(a), Declaration::DataDef(b)) => a == b,
            (Declaration::RecSig(a), Declaration::RecSig(b)) => a == b,
            (Declaration::RecDef(a), Declaration::RecDef(b)) => a == b,
            (Declaration::PatternSynDef(a), Declaration::PatternSynDef(b)) => a == b,
            (Declaration::UnquoteDecl(a), Declaration::UnquoteDecl(b)) => a == b,
            (Declaration::UnquoteDef(a), Declaration::UnquoteDef(b)) => a == b,
            (Declaration::UnfoldingDecl(a), Declaration::UnfoldingDecl(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for Declaration {}

/// `axiomName`.
///
/// Upstream this is a partial function that calls `__IMPOSSIBLE__` on anything
/// but a (scoped) `Axiom`; here the precondition is in the type.
pub fn axiom_name(d: &Declaration) -> Option<&QName> {
    match d {
        Declaration::Axiom(a) => Some(&a.name),
        Declaration::ScopedDecl(s) => axiom_name(s.decls.head()),
        _ => None,
    }
}

/// `class AnyAbstract`: are we inside an `abstract` block, i.e. is some
/// definition here abstract?
pub trait AnyAbstract {
    fn any_abstract(&self) -> bool;
}

impl<T: AnyAbstract> AnyAbstract for [T] {
    fn any_abstract(&self) -> bool {
        self.iter().any(AnyAbstract::any_abstract)
    }
}

impl<T: AnyAbstract> AnyAbstract for List1<T> {
    fn any_abstract(&self) -> bool {
        self.iter().any(AnyAbstract::any_abstract)
    }
}

impl AnyAbstract for Declaration {
    /// Upstream calls `__IMPOSSIBLE__` on the constructors that cannot carry
    /// abstractness; here they answer `false`.
    fn any_abstract(&self) -> bool {
        use crate::common::IsAbstract::AbstractDef;
        match self {
            Declaration::Axiom(d) => d.info.is_abstract == AbstractDef,
            Declaration::Field(d) => d.info.is_abstract == AbstractDef,
            Declaration::FunDef(d) => d.info.is_abstract == AbstractDef,
            Declaration::DataDef(d) => d.info.is_abstract == AbstractDef,
            Declaration::RecDef(d) => d.info.is_abstract == AbstractDef,
            Declaration::DataSig(d) => d.info.is_abstract == AbstractDef,
            Declaration::RecSig(d) => d.info.is_abstract == AbstractDef,
            Declaration::Mutual(d) => d.decls.any_abstract(),
            Declaration::ScopedDecl(d) => d.decls.any_abstract(),
            Declaration::Section(d) => d.decls.any_abstract(),
            _ => false,
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Let bindings                                                               */
/* -------------------------------------------------------------------------- */

/// Boxed payloads of the [`LetBinding`], [`LamBinding`] and [`TypedBinding`]
/// variants.
///
/// These types have no upstream counterpart; see the module documentation.
pub mod binding {
    use super::*;

    /// Payload of [`LetBinding::LetBind`]: `let x : A = e`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct LetBind {
        pub info: LetInfo,
        pub arg_info: ArgInfo,
        pub name: BindName,
        pub ty: Type,
        pub body: Expr,
    }

    /// Payload of [`LetBinding::LetAxiom`]: a function declaration in a `let`
    /// with no matching body.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct LetAxiom {
        pub info: LetInfo,
        pub arg_info: ArgInfo,
        pub name: BindName,
        pub ty: Type,
    }

    /// Payload of [`LetBinding::LetPatBind`]: an irrefutable pattern binding.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct LetPatBind {
        pub info: LetInfo,
        pub arg_info: ArgInfo,
        pub pattern: Pattern,
        pub body: Expr,
    }

    /// Payload of [`LetBinding::LetApply`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct LetApply {
        pub info: ModuleInfo,
        pub erased: Erased,
        pub name: ModuleName,
        pub application: ModuleApplication,
        pub copy_info: ScopeCopyInfo,
        /// Kept for highlighting purposes.
        pub directive: ImportDirective,
    }

    /// Payload of [`LetBinding::LetOpen`].  Only for highlighting and
    /// `abstractToConcrete`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct LetOpen {
        pub info: ModuleInfo,
        pub name: ModuleName,
        pub directive: ImportDirective,
    }

    /// Payload of [`LamBinding::DomainFree`]: `x`, `{x}`, `.x`, `{x = y}`,
    /// `x@p` or `(p)`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct DomainFree {
        pub tactic: TacticAttribute,
        pub binder: NamedArg<Binder>,
    }

    /// Payload of [`TypedBinding::TBind`]: `(x y z : A)`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct TBind {
        pub range: Range,
        pub info: TypedBindingInfo,
        pub names: List1<NamedArg<Binder>>,
        pub ty: Type,
    }

    /// Payload of [`TypedBinding::TLet`]: `(let x = e)` or `(let open M)`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct TLet {
        pub range: Range,
        pub bindings: List1<LetBinding>,
    }
}

/// Bindings that are valid in a `let`.
///
/// `size_of::<LetBinding>() == 16`; see the module documentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LetBinding {
    LetBind(Box<binding::LetBind>),
    LetAxiom(Box<binding::LetAxiom>),
    LetPatBind(Box<binding::LetPatBind>),
    LetApply(Box<binding::LetApply>),
    LetOpen(Box<binding::LetOpen>),
}

impl HasRange for LetBinding {
    fn range(&self) -> Range {
        match self {
            LetBinding::LetBind(b) => b.info.range(),
            LetBinding::LetAxiom(b) => b.info.range(),
            LetBinding::LetPatBind(b) => b.info.range(),
            LetBinding::LetApply(b) => b.info.range(),
            LetBinding::LetOpen(b) => b.info.range(),
        }
    }
}

impl KillRange for LetBinding {
    fn kill_range(self) -> LetBinding {
        match self {
            LetBinding::LetBind(b) => LetBinding::LetBind(Box::new(binding::LetBind {
                info: b.info.kill_range(),
                arg_info: b.arg_info.kill_range(),
                name: b.name.kill_range(),
                ty: b.ty.kill_range(),
                body: b.body.kill_range(),
            })),
            LetBinding::LetAxiom(b) => LetBinding::LetAxiom(Box::new(binding::LetAxiom {
                info: b.info.kill_range(),
                arg_info: b.arg_info.kill_range(),
                name: b.name.kill_range(),
                ty: b.ty.kill_range(),
            })),
            LetBinding::LetPatBind(b) => LetBinding::LetPatBind(Box::new(binding::LetPatBind {
                info: b.info.kill_range(),
                arg_info: b.arg_info.kill_range(),
                pattern: b.pattern.kill_range(),
                body: b.body.kill_range(),
            })),
            LetBinding::LetApply(b) => LetBinding::LetApply(Box::new(binding::LetApply {
                info: b.info.kill_range(),
                erased: b.erased.kill_range(),
                name: b.name.kill_range(),
                application: b.application.kill_range(),
                copy_info: b.copy_info.kill_range(),
                directive: b.directive.kill_range(),
            })),
            LetBinding::LetOpen(b) => LetBinding::LetOpen(Box::new(binding::LetOpen {
                info: b.info.kill_range(),
                name: b.name.kill_range(),
                directive: b.directive.kill_range(),
            })),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Binders, lambda bindings and telescopes                                    */
/* -------------------------------------------------------------------------- */

/// A binder `x@p`; the pattern is optional.
///
/// `Binder' a` upstream, with `type Binder = Binder' BindName`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binder<A = BindName> {
    /// `binderPattern`.
    pub pattern: Option<Box<Pattern>>,
    /// `binderNameOrigin`.
    pub name_origin: BinderNameOrigin,
    /// `binderName`.
    pub name: A,
}

/// `mkBinder`.
pub fn mk_binder<A>(name: A) -> Binder<A> {
    Binder {
        pattern: None,
        name_origin: BinderNameOrigin::UserBinderName,
        name,
    }
}

/// `mkBinder_`.
pub fn mk_binder_(x: Name) -> Binder {
    mk_binder(mk_bind_name(x))
}

/// `insertedBinder`.
pub fn inserted_binder<A>(name: A) -> Binder<A> {
    Binder {
        pattern: None,
        name_origin: BinderNameOrigin::InsertedBinderName,
        name,
    }
}

/// `insertedBinder_`.
pub fn inserted_binder_(x: Name) -> Binder {
    inserted_binder(mk_bind_name(x))
}

impl<A> Binder<A> {
    /// `extractPattern`.
    pub fn extract_pattern(self) -> Option<(Pattern, A)> {
        self.pattern.map(|p| (*p, self.name))
    }

    /// `fmap`.
    pub fn map<B>(self, f: impl FnOnce(A) -> B) -> Binder<B> {
        Binder {
            pattern: self.pattern,
            name_origin: self.name_origin,
            name: f(self.name),
        }
    }
}

impl<A: HasRange> HasRange for Binder<A> {
    fn range(&self) -> Range {
        fuse_range(&self.pattern, &self.name)
    }
}

impl<A: KillRange> KillRange for Binder<A> {
    fn kill_range(self) -> Binder<A> {
        Binder {
            pattern: kill_opt_box(self.pattern),
            name_origin: self.name_origin,
            name: self.name.kill_range(),
        }
    }
}

/// A lambda binding is either domain free or typed.
///
/// `size_of::<LamBinding>() == 16`; see the module documentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LamBinding {
    /// `x`, `{x}`, `.x`, `{x = y}`, `x@p` or `(p)`.
    DomainFree(Box<binding::DomainFree>),
    /// `(xs : e)`, `{xs : e}` or `(let Ds)`.
    DomainFull(Box<TypedBinding>),
}

/// `mkDomainFree`: a domain-free binding with no tactic attribute.
pub fn mk_domain_free(binder: NamedArg<Binder>) -> LamBinding {
    LamBinding::DomainFree(Box::new(binding::DomainFree {
        tactic: TacticAttribute::default(),
        binder,
    }))
}

impl HasRange for LamBinding {
    fn range(&self) -> Range {
        match self {
            LamBinding::DomainFree(b) => b.binder.range(),
            LamBinding::DomainFull(b) => b.range(),
        }
    }
}

impl KillRange for LamBinding {
    fn kill_range(self) -> LamBinding {
        match self {
            LamBinding::DomainFree(b) => LamBinding::DomainFree(Box::new(binding::DomainFree {
                tactic: b.tactic.kill_range(),
                binder: b.binder.kill_range(),
            })),
            LamBinding::DomainFull(b) => LamBinding::DomainFull(b.kill_range()),
        }
    }
}

impl LensHiding for LamBinding {
    fn get_hiding(&self) -> Hiding {
        match self {
            LamBinding::DomainFree(b) => b.binder.get_hiding(),
            LamBinding::DomainFull(b) => b.get_hiding(),
        }
    }

    fn map_hiding(&mut self, f: impl FnOnce(Hiding) -> Hiding) {
        match self {
            LamBinding::DomainFree(b) => b.binder.map_hiding(f),
            LamBinding::DomainFull(b) => b.map_hiding(f),
        }
    }
}

/// Extra information attached to a typed binding: it matters during type
/// checking, but is not part of the `name : type` relation the binding is.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct TypedBindingInfo {
    /// `tbTacticAttr`: does this binding carry a `@tactic` annotation?
    pub tactic: TacticAttribute,
    /// `tbFinite`: does this binding come from a `Partial` binder rather than
    /// a `Pi` binder?  It has to be recorded here to be reflected back into
    /// abstract syntax, and printed, later.
    pub finite: bool,
}

impl TypedBindingInfo {
    /// `null`.
    pub fn is_null(&self) -> bool {
        self.tactic.is_empty() && !self.finite
    }
}

impl KillRange for TypedBindingInfo {
    fn kill_range(self) -> TypedBindingInfo {
        TypedBindingInfo {
            tactic: self.tactic.kill_range(),
            finite: self.finite,
        }
    }
}

/// A typed binding: appears in dependent function spaces, typed lambdas and
/// telescopes.
///
/// It might be tempting to let this bind a single name and translate `(x y : A)`
/// to `(x : A)(y : A)` before type checking.  That would be wrong: `A` would be
/// checked twice, and — worse — if `A` contains a meta or a hole, the copy's
/// metas would have to be made aliases of the original's.
///
/// `size_of::<TypedBinding>() == 16`; see the module documentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypedBinding {
    /// As in the telescope `(x y z : A)` or the type `(x y z : A) -> B`.
    TBind(Box<binding::TBind>),
    /// E.g. `(let x = e)` or `(let open M)`.
    TLet(Box<binding::TLet>),
}

/// `mkTBind`: a [`TypedBinding::TBind`] with empty [`TypedBindingInfo`].
pub fn mk_t_bind(range: Range, names: List1<NamedArg<Binder>>, ty: Type) -> TypedBinding {
    TypedBinding::TBind(Box::new(binding::TBind {
        range,
        info: TypedBindingInfo::default(),
        names,
        ty,
    }))
}

/// `mkTLet`: `None` when there is nothing to bind.
pub fn mk_t_let(range: Range, ds: Vec<LetBinding>) -> Option<TypedBinding> {
    List1::from_vec(ds).map(|bindings| TypedBinding::TLet(Box::new(binding::TLet { range, bindings })))
}

impl HasRange for TypedBinding {
    fn range(&self) -> Range {
        match self {
            TypedBinding::TBind(b) => b.range.clone(),
            TypedBinding::TLet(b) => b.range.clone(),
        }
    }
}

impl KillRange for TypedBinding {
    fn kill_range(self) -> TypedBinding {
        match self {
            TypedBinding::TBind(b) => TypedBinding::TBind(Box::new(binding::TBind {
                range: Range::None,
                info: b.info.kill_range(),
                names: kill_list1(b.names),
                ty: b.ty.kill_range(),
            })),
            TypedBinding::TLet(b) => TypedBinding::TLet(Box::new(binding::TLet {
                range: Range::None,
                bindings: kill_list1(b.bindings),
            })),
        }
    }
}

impl LensHiding for TypedBinding {
    /// Upstream calls this "slightly dubious": the hiding of the *first* name.
    fn get_hiding(&self) -> Hiding {
        match self {
            TypedBinding::TBind(b) => b.names.head().get_hiding(),
            TypedBinding::TLet(_) => Hiding::NotHidden,
        }
    }

    /// Upstream maps the function over *every* name of a `TBind` and leaves a
    /// `TLet` alone.
    fn map_hiding(&mut self, f: impl FnOnce(Hiding) -> Hiding) {
        if let TypedBinding::TBind(b) = self {
            let h = f(b.names.head().get_hiding());
            for x in b.names.iter_mut() {
                x.set_hiding(h);
            }
        }
    }
}

/// `type Telescope1 = List1 TypedBinding`.
pub type Telescope1 = List1<TypedBinding>;
/// `type Telescope = [TypedBinding]`.
pub type Telescope = Box<[TypedBinding]>;

/// A telescope together with the generalisable variables it introduces.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct GeneralizeTelescope {
    /// `generalizeTelVars`: maps each generalize variable to the bound
    /// variable that the generalisation will introduce for it.
    pub vars: BTreeMap<QName, Name>,
    /// `generalizeTel`.
    pub telescope: Telescope,
}

impl KillRange for GeneralizeTelescope {
    /// Upstream kills the telescope only; the map survives.
    fn kill_range(self) -> GeneralizeTelescope {
        GeneralizeTelescope {
            vars: self.vars,
            telescope: kill_slice(self.telescope),
        }
    }
}

/// The parameters of a data definition.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct DataDefParams {
    /// `dataDefGeneralizedParams`: the position of the generalized parameters
    /// from the data signature is not yet known, so they are kept on the side.
    pub generalized_params: BTreeSet<Name>,
    /// `dataDefParams`.
    pub params: Box<[LamBinding]>,
}

/// `noDataDefParams`.
pub fn no_data_def_params() -> DataDefParams {
    DataDefParams::default()
}

impl KillRange for DataDefParams {
    /// Upstream kills the bindings only; the set survives.
    fn kill_range(self) -> DataDefParams {
        DataDefParams {
            generalized_params: self.generalized_params,
            params: kill_slice(self.params),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Clauses                                                                    */
/* -------------------------------------------------------------------------- */

/// A user pattern together with the internal term it should equal once
/// splitting is complete.
///
/// Special cases:
///
/// * the user pattern is a variable but the internal term is not: this becomes
///   an as-pattern;
/// * the user pattern is a dot pattern: it triggers no splitting, but is
///   checked for equality once all splitting and as-binding is done;
/// * the user pattern is an absurd pattern: emptiness of the type is checked
///   after splitting;
/// * the user pattern is an annotated wildcard: the annotation is checked
///   after splitting.
///
/// # Deviation from the Haskell original
///
/// Upstream's fields are a `Term` and a `Dom Type` from `Agda.Syntax.Internal`.
/// In this port `Internal` lives in the `agda-tc` crate, which depends on
/// `agda-syntax`, so naming those types here would be a crate cycle.  The
/// internal syntax is arena-allocated in `agda-tc` and referred to by 4-byte
/// handles, so what the abstract syntax actually stores is a handle, not a
/// term: [`InternalTermId`] and [`InternalDomId`] are those handles, opaque to
/// the syntax layer.  `agda_tc::syntax_internal` converts to and from its own
/// `TermId`/`DomId`, which have the same representation.
#[derive(Clone, Debug)]
pub struct ProblemEq {
    /// `problemInPat`.
    pub in_pat: Pattern,
    /// `problemInst`.
    pub inst: InternalTermId,
    /// `problemType`.
    pub ty: InternalDomId,
}

/// A handle to a type-checker-internal `Term`; see [`ProblemEq`].
///
/// Opaque here: the syntax layer only carries these around.  The
/// representation matches `agda_tc::syntax_internal::TermId` (a `NonZeroU32`
/// index into the term arena, with the top bit selecting the scratch arena),
/// so the conversion is free.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct InternalTermId(pub std::num::NonZeroU32);

/// A handle to a type-checker-internal `Dom Type`; see [`ProblemEq`].
///
/// Opaque here, as [`InternalTermId`] is; the representation matches
/// `agda_tc::syntax_internal::DomId`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct InternalDomId(pub u32);

/// Internal syntax carries no ranges, so this is the identity.
impl KillRange for InternalTermId {
    fn kill_range(self) -> Self {
        self
    }
}

/// Internal syntax carries no ranges, so this is the identity.
impl KillRange for InternalDomId {
    fn kill_range(self) -> Self {
        self
    }
}

/// Upstream: `instance Eq ProblemEq where _ == _ = True`.  Stripped patterns
/// are not relevant for caching.
impl PartialEq for ProblemEq {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Eq for ProblemEq {}

impl KillRange for ProblemEq {
    fn kill_range(self) -> ProblemEq {
        ProblemEq {
            in_pat: self.in_pat.kill_range(),
            inst: self.inst.kill_range(),
            ty: self.ty.kill_range(),
        }
    }
}

/// A clause.
///
/// We could throw `where` clauses away here and translate them to `let`, but it
/// is not obvious how to remember that the `let` really was a `where`, so for
/// the time being they stay.
///
/// `Clause' lhs` upstream, with `Lhs` defaulting to [`LHS`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Clause<Lhs = LHS> {
    /// `clauseLHS`.
    pub lhs: Lhs,
    /// `clauseStrippedPats`: only in with-clauses, where some already-checked
    /// patterns are inherited from the parent.  These live in the context of
    /// the *parent* clause's left-hand side.
    pub stripped_pats: Box<[ProblemEq]>,
    /// `clauseRHS`.
    pub rhs: RHS,
    /// `clauseWhereDecls`.
    pub where_decls: WhereDeclarations,
    /// `clauseCatchall`.
    pub catchall: Catchall,
}

/// `type SpineClause = Clause' SpineLHS`.
pub type SpineClause = Clause<SpineLHS>;

impl<Lhs> Clause<Lhs> {
    /// `fmap` over the left-hand side.
    pub fn map_lhs<B>(self, f: impl FnOnce(Lhs) -> B) -> Clause<B> {
        Clause {
            lhs: f(self.lhs),
            stripped_pats: self.stripped_pats,
            rhs: self.rhs,
            where_decls: self.where_decls,
            catchall: self.catchall,
        }
    }
}

impl<Lhs: HasRange> HasRange for Clause<Lhs> {
    fn range(&self) -> Range {
        fuse_ranges([self.lhs.range(), self.rhs.range(), self.where_decls.range()])
    }
}

impl<Lhs: KillRange> KillRange for Clause<Lhs> {
    fn kill_range(self) -> Clause<Lhs> {
        Clause {
            lhs: self.lhs.kill_range(),
            stripped_pats: kill_slice(self.stripped_pats),
            rhs: self.rhs.kill_range(),
            where_decls: self.where_decls.kill_range(),
            catchall: self.catchall,
        }
    }
}

/// The `where` block of a clause.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct WhereDeclarations {
    /// `whereModule`: named `where` modules have to be restricted in refined
    /// contexts (Agda issue #2897), so whether it was named is remembered.
    pub module: Option<Box<ModuleName>>,
    /// `whereAnywhere`: is it an ordinary unnamed `where`?
    pub anywhere: bool,
    /// `whereDecls`: the declaration is a [`Declaration::Section`].
    pub decls: Option<Box<Declaration>>,
}

/// `noWhereDecls`, i.e. `empty`.
pub fn no_where_decls() -> WhereDeclarations {
    WhereDeclarations::default()
}

impl WhereDeclarations {
    /// The stated precondition: the declaration, if present, is a `Section`.
    pub fn invariant(&self) -> bool {
        match &self.decls {
            None => true,
            Some(d) => matches!(**d, Declaration::Section(_)),
        }
    }
}

impl HasRange for WhereDeclarations {
    fn range(&self) -> Range {
        self.decls.range()
    }
}

impl KillRange for WhereDeclarations {
    fn kill_range(self) -> WhereDeclarations {
        WhereDeclarations {
            module: kill_opt_box(self.module),
            anywhere: self.anywhere,
            decls: kill_opt_box(self.decls),
        }
    }
}

/// `type RewriteEqn = RewriteEqn' QName BindName Pattern Expr`.
pub type RewriteEqn = CommonRewriteEqn<QName, BindName, Pattern, Expr>;
/// `type WithExpr' e = Named BindName (Arg e)`.
pub type WithExpr_<E> = Named<BindName, Arg<E>>;
/// `type WithExpr = WithExpr' Expr`.
pub type WithExpr = WithExpr_<Expr>;

/// Boxed payloads of the [`RHS`] variants.
///
/// These types have no upstream counterpart; see the module documentation.
pub mod rhs {
    use super::*;

    /// Payload of [`RHS::RHS`].
    #[derive(Clone, Debug)]
    pub struct Rhs {
        /// `rhsExpr`.
        pub expr: Expr,
        /// `rhsConcrete`: the original concrete expression, kept so that
        /// interactive case splitting can reproduce it.  `None` for
        /// internally generated right-hand sides.
        pub concrete: Option<Box<c::Expr>>,
    }

    /// Payload of [`RHS::WithRHS`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct WithRHS {
        /// The name of the generated with-function.
        pub name: QName,
        pub exprs: List1<WithExpr>,
        pub clauses: List1<Clause>,
    }

    /// Payload of [`RHS::RewriteRHS`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct RewriteRHS {
        /// `rewriteExprs`: the `QName`s are the names of the generated
        /// with-functions, one per expression.
        pub eqns: Box<[RewriteEqn]>,
        /// `rewriteStrippedPats`: the patterns stripped by with-desugaring,
        /// present only when this rewrite follows a `with`.
        pub stripped_pats: Box<[ProblemEq]>,
        /// `rewriteRHS`; never itself a [`RHS::RewriteRHS`].
        pub rhs: RHS,
        /// `rewriteWhereDecls`: the scope checker attaches the `where` clauses
        /// to the `RewriteRHS` rather than to the clause.
        pub where_decls: WhereDeclarations,
    }
}

/// The right-hand side of a clause.
///
/// `size_of::<RHS>() == 16`; see the module documentation.
#[derive(Clone, Debug)]
pub enum RHS {
    RHS(Box<rhs::Rhs>),
    AbsurdRHS,
    WithRHS(Box<rhs::WithRHS>),
    RewriteRHS(Box<rhs::RewriteRHS>),
}

impl RHS {
    /// The stated precondition: the body of a `RewriteRHS` is not itself a
    /// `RewriteRHS`.
    pub fn invariant(&self) -> bool {
        match self {
            RHS::RewriteRHS(r) => !matches!(r.rhs, RHS::RewriteRHS(_)) && r.rhs.invariant(),
            _ => true,
        }
    }
}

/// Ignores `rhsConcrete` when comparing, exactly as upstream's `Eq RHS` does.
impl PartialEq for RHS {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (RHS::RHS(a), RHS::RHS(b)) => a.expr == b.expr,
            (RHS::AbsurdRHS, RHS::AbsurdRHS) => true,
            (RHS::WithRHS(a), RHS::WithRHS(b)) => a == b,
            (RHS::RewriteRHS(a), RHS::RewriteRHS(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for RHS {}

impl HasRange for RHS {
    fn range(&self) -> Range {
        match self {
            RHS::AbsurdRHS => Range::None,
            RHS::RHS(r) => r.expr.range(),
            RHS::WithRHS(r) => r.exprs.as_slice().range().fuse(&r.clauses.as_slice().range()),
            RHS::RewriteRHS(r) => fuse_ranges([
                r.eqns[..].range(),
                r.rhs.range(),
                r.where_decls.range(),
            ]),
        }
    }
}

impl KillRange for RHS {
    fn kill_range(self) -> RHS {
        match self {
            RHS::AbsurdRHS => RHS::AbsurdRHS,
            RHS::RHS(r) => RHS::RHS(Box::new(rhs::Rhs {
                expr: r.expr.kill_range(),
                concrete: kill_opt_box(r.concrete),
            })),
            RHS::WithRHS(r) => RHS::WithRHS(Box::new(rhs::WithRHS {
                name: r.name.kill_range(),
                exprs: kill_list1(r.exprs),
                clauses: kill_list1(r.clauses),
            })),
            RHS::RewriteRHS(r) => RHS::RewriteRHS(Box::new(rhs::RewriteRHS {
                eqns: kill_slice(r.eqns),
                stripped_pats: kill_slice(r.stripped_pats),
                rhs: r.rhs.kill_range(),
                where_decls: r.where_decls.kill_range(),
            })),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Left-hand sides                                                            */
/* -------------------------------------------------------------------------- */

/// The left-hand side of a clause in spine view (inside-out).
///
/// Projection patterns live in `pats`, as [`Pattern::ProjP`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpineLHS {
    /// `spLhsInfo`.
    pub info: LHSInfo,
    /// `spLhsDefName`: the function being defined.
    pub def_name: QName,
    /// `spLhsPats`: elimination by pattern, projection and with-pattern.
    pub pats: Box<[NamedArg<Pattern>]>,
}

impl HasRange for SpineLHS {
    fn range(&self) -> Range {
        self.info.range()
    }
}

impl KillRange for SpineLHS {
    fn kill_range(self) -> SpineLHS {
        SpineLHS {
            info: self.info.kill_range(),
            def_name: self.def_name.kill_range(),
            pats: kill_slice(self.pats),
        }
    }
}

/// The left-hand side of a clause in focused (projection-application) view
/// (outside-in).  Projection patterns are [`LHSCore::LHSProj`].
#[derive(Clone, Debug)]
pub struct LHS {
    /// `lhsInfo`.
    pub info: LHSInfo,
    /// `lhsCore`: the copatterns.
    pub core: LHSCore,
}

/// Ignores the [`LHSInfo`], exactly as upstream's `Eq LHS` does.
impl PartialEq for LHS {
    fn eq(&self, other: &Self) -> bool {
        self.core == other.core
    }
}

impl Eq for LHS {}

impl HasRange for LHS {
    fn range(&self) -> Range {
        self.info.range()
    }
}

impl KillRange for LHS {
    fn kill_range(self) -> LHS {
        LHS {
            info: self.info.kill_range(),
            core: self.core.kill_range(),
        }
    }
}

/// The left-hand side in projection-application and with-pattern view,
/// parameterised over the type `E` of dot patterns.
///
/// # Deviation from the Haskell original
///
/// `pats` is a `Vec`, not a `Box<[_]>`: `lhsCoreApp` appends to it while the
/// spine is being rebuilt, so this is one of the two builder types in the
/// abstract syntax (the other is [`views::AppView`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LHSCore<E = Expr> {
    /// The head applied to ordinary patterns.
    LHSHead {
        /// `lhsDefName`: the head `f`.
        def_name: QName,
        /// `lhsPats`: applied to patterns `ps`.
        pats: Vec<NamedArg<Pattern<E>>>,
    },
    /// Projection.
    LHSProj {
        /// `lhsDestructor`: the record projection identifier.
        destructor: AmbiguousQName,
        /// `lhsFocus`: the main argument of the projection.
        focus: Box<NamedArg<LHSCore<E>>>,
        /// `lhsPats`: further applied to patterns.
        pats: Vec<NamedArg<Pattern<E>>>,
    },
    /// With patterns.
    LHSWith {
        /// `lhsHead`, e.g. an `LHSHead`.
        head: Box<LHSCore<E>>,
        /// `lhsWithPatterns`: applied to `| p1 | ... | pn`.  These patterns
        /// are *not* wrapped in [`Pattern::WithP`].
        with_patterns: List1<Arg<Pattern<E>>>,
        /// `lhsPats`: further applied to patterns.
        pats: Vec<NamedArg<Pattern<E>>>,
    },
}

impl<E> LHSCore<E> {
    /// `lhsPats`, the record field shared by all three constructors.
    pub fn pats(&self) -> &[NamedArg<Pattern<E>>] {
        match self {
            LHSCore::LHSHead { pats, .. }
            | LHSCore::LHSProj { pats, .. }
            | LHSCore::LHSWith { pats, .. } => pats,
        }
    }

    /// `lhsPats` as a mutable reference; the setter half of the record field.
    pub fn pats_mut(&mut self) -> &mut Vec<NamedArg<Pattern<E>>> {
        match self {
            LHSCore::LHSHead { pats, .. }
            | LHSCore::LHSProj { pats, .. }
            | LHSCore::LHSWith { pats, .. } => pats,
        }
    }
}

impl<E: HasRange> HasRange for LHSCore<E> {
    fn range(&self) -> Range {
        match self {
            LHSCore::LHSHead { def_name, pats } => def_name.range().fuse(&pats[..].range()),
            LHSCore::LHSProj {
                destructor,
                focus,
                pats,
            } => fuse_ranges([destructor.range(), focus.thing.range(), pats[..].range()]),
            LHSCore::LHSWith {
                head,
                with_patterns,
                pats,
            } => fuse_ranges([
                head.range(),
                with_patterns.as_slice().range(),
                pats[..].range(),
            ]),
        }
    }
}

impl<E: KillRange> KillRange for LHSCore<E> {
    fn kill_range(self) -> LHSCore<E> {
        match self {
            LHSCore::LHSHead { def_name, pats } => LHSCore::LHSHead {
                def_name: def_name.kill_range(),
                pats: pats.kill_range(),
            },
            LHSCore::LHSProj {
                destructor,
                focus,
                pats,
            } => LHSCore::LHSProj {
                destructor: destructor.kill_range(),
                focus: Box::new((*focus).kill_range()),
                pats: pats.kill_range(),
            },
            LHSCore::LHSWith {
                head,
                with_patterns,
                pats,
            } => LHSCore::LHSWith {
                head: Box::new((*head).kill_range()),
                with_patterns: kill_list1(with_patterns),
                pats: pats.kill_range(),
            },
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Patterns                                                                   */
/* -------------------------------------------------------------------------- */

/// Boxed payloads of the [`Pattern`] variants.
///
/// These types have no upstream counterpart; see the module documentation.
pub mod pat {
    use super::*;

    /// Payload of [`Pattern::ConP`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct ConP<E> {
        pub info: ConPatInfo,
        pub name: AmbiguousQName,
        pub args: NAPs<E>,
    }

    /// Payload of [`Pattern::ProjP`]: the destructor pattern `d`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct ProjP {
        pub info: PatInfo,
        pub origin: ProjOrigin,
        pub name: AmbiguousQName,
    }

    /// Payload of [`Pattern::DefP`]: a defined pattern `f ps`.
    ///
    /// It is also abused to render destructor patterns as concrete syntax,
    /// hence the [`AmbiguousQName`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct DefP<E> {
        pub info: PatInfo,
        pub name: AmbiguousQName,
        pub args: NAPs<E>,
    }

    /// Payload of [`Pattern::AsP`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct AsP<E> {
        pub info: PatInfo,
        pub name: BindName,
        pub pattern: Pattern<E>,
    }

    /// Payload of [`Pattern::DotP`]: the dot pattern `.e`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct DotP<E> {
        pub info: PatInfo,
        pub expr: E,
    }

    /// Payload of [`Pattern::LitP`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct LitP {
        pub info: PatInfo,
        pub literal: Literal,
    }

    /// Payload of [`Pattern::PatternSynP`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct PatternSynP<E> {
        pub info: PatInfo,
        pub name: AmbiguousQName,
        pub args: NAPs<E>,
    }

    /// Payload of [`Pattern::RecP`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct RecP<E> {
        /// Range of the `record` keyword.
        pub kw: KwRange,
        pub info: ConPatInfo,
        pub fields: Box<[FieldAssignment<Pattern<E>>]>,
    }

    /// Payload of [`Pattern::EqualP`].
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct EqualP<E> {
        pub info: PatInfo,
        pub equations: List1<(E, E)>,
    }

    /// Payload of [`Pattern::WithP`]: `| p`, a with-pattern.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct WithP<E> {
        pub info: PatInfo,
        pub pattern: Pattern<E>,
    }
}

/// `type NAPs e = [NamedArg (Pattern' e)]`.
pub type NAPs<E> = Box<[NamedArg<Pattern<E>>]>;
/// `type NAPs1 e = List1 (NamedArg (Pattern' e))`.
pub type NAPs1<E> = List1<NamedArg<Pattern<E>>>;
/// `type Patterns = [NamedArg Pattern]`.
pub type Patterns = Box<[NamedArg<Pattern>]>;

/// A pattern, parameterised over the type `E` of dot patterns.
///
/// `size_of::<Pattern<E>>() == 16` for every `E`; see the module documentation.
#[derive(Debug, PartialEq, Eq)]
pub enum Pattern<E = Expr> {
    VarP(Box<BindName>),
    ConP(Box<pat::ConP<E>>),
    /// Destructor pattern `d`.
    ProjP(Box<pat::ProjP>),
    /// Defined pattern: a function definition `f ps`.
    DefP(Box<pat::DefP<E>>),
    /// Underscore pattern written by the user, or generated during type
    /// checking for an implicit argument.
    WildP(Box<PatInfo>),
    AsP(Box<pat::AsP<E>>),
    /// Dot pattern `.e`.
    DotP(Box<pat::DotP<E>>),
    AbsurdP(Box<PatInfo>),
    LitP(Box<pat::LitP>),
    PatternSynP(Box<pat::PatternSynP<E>>),
    RecP(Box<pat::RecP<E>>),
    EqualP(Box<pat::EqualP<E>>),
    /// `| p`, a with-pattern.
    WithP(Box<pat::WithP<E>>),
}

/// Derived-equivalent `Clone`, run through
/// [`agda_utils::stack::ensure_sufficient_stack`]: the tree is as deep as the
/// user's source nests, and a derived `clone` would recurse on the stack.
impl<E: Clone> Clone for Pattern<E> {
    fn clone(&self) -> Self {
        agda_utils::stack::ensure_sufficient_stack(|| match self {
            Self::VarP(x0) => Self::VarP(x0.clone()),
            Self::ConP(x0) => Self::ConP(x0.clone()),
            Self::ProjP(x0) => Self::ProjP(x0.clone()),
            Self::DefP(x0) => Self::DefP(x0.clone()),
            Self::WildP(x0) => Self::WildP(x0.clone()),
            Self::AsP(x0) => Self::AsP(x0.clone()),
            Self::DotP(x0) => Self::DotP(x0.clone()),
            Self::AbsurdP(x0) => Self::AbsurdP(x0.clone()),
            Self::LitP(x0) => Self::LitP(x0.clone()),
            Self::PatternSynP(x0) => Self::PatternSynP(x0.clone()),
            Self::RecP(x0) => Self::RecP(x0.clone()),
            Self::EqualP(x0) => Self::EqualP(x0.clone()),
            Self::WithP(x0) => Self::WithP(x0.clone()),
        })
    }
}

impl<E> HasRange for Pattern<E> {
    fn range(&self) -> Range {
        match self {
            Pattern::VarP(x) => x.range(),
            Pattern::ConP(p) => p.info.range(),
            Pattern::ProjP(p) => p.info.range(),
            Pattern::DefP(p) => p.info.range(),
            Pattern::WildP(i) => i.range(),
            Pattern::AsP(p) => p.info.range(),
            Pattern::DotP(p) => p.info.range(),
            Pattern::AbsurdP(i) => i.range(),
            Pattern::LitP(p) => p.info.range(),
            Pattern::PatternSynP(p) => p.info.range(),
            Pattern::RecP(p) => p.info.range(),
            Pattern::EqualP(p) => p.info.range(),
            Pattern::WithP(p) => p.info.range(),
        }
    }
}

/// `setRange` on a pattern applies the range to the *outermost* constructor
/// only.
impl<E> SetRange for Pattern<E> {
    fn set_range(self, r: Range) -> Pattern<E> {
        match self {
            Pattern::VarP(x) => Pattern::VarP(Box::new(x.set_range(r))),
            Pattern::ConP(mut p) => {
                p.info = p.info.set_range(r);
                Pattern::ConP(p)
            }
            Pattern::ProjP(mut p) => {
                p.info = PatInfo::new(r);
                Pattern::ProjP(p)
            }
            Pattern::DefP(mut p) => {
                p.info = PatInfo::new(r);
                Pattern::DefP(p)
            }
            Pattern::WildP(_) => Pattern::WildP(Box::new(PatInfo::new(r))),
            Pattern::AsP(mut p) => {
                p.name = p.name.set_range(r.clone());
                p.info = PatInfo::new(r);
                Pattern::AsP(p)
            }
            Pattern::DotP(mut p) => {
                p.info = PatInfo::new(r);
                Pattern::DotP(p)
            }
            Pattern::AbsurdP(_) => Pattern::AbsurdP(Box::new(PatInfo::new(r))),
            Pattern::LitP(mut p) => {
                p.info = PatInfo::new(r);
                Pattern::LitP(p)
            }
            Pattern::PatternSynP(mut p) => {
                p.info = PatInfo::new(r);
                Pattern::PatternSynP(p)
            }
            // Upstream drops the `record` keyword range here.
            Pattern::RecP(mut p) => {
                p.kw = KwRange::default();
                p.info = p.info.set_range(r);
                Pattern::RecP(p)
            }
            Pattern::EqualP(mut p) => {
                p.info = PatInfo::new(r);
                Pattern::EqualP(p)
            }
            Pattern::WithP(mut p) => {
                p.info = p.info.set_range(r);
                Pattern::WithP(p)
            }
        }
    }
}

impl<E: KillRange> KillRange for Pattern<E> {
    fn kill_range(self) -> Pattern<E> {
        match self {
            Pattern::VarP(x) => Pattern::VarP(x.kill_range()),
            Pattern::ConP(p) => Pattern::ConP(Box::new(pat::ConP {
                info: p.info.kill_range(),
                name: p.name.kill_range(),
                args: kill_slice(p.args),
            })),
            Pattern::ProjP(p) => Pattern::ProjP(Box::new(pat::ProjP {
                info: p.info.kill_range(),
                origin: p.origin,
                name: p.name.kill_range(),
            })),
            Pattern::DefP(p) => Pattern::DefP(Box::new(pat::DefP {
                info: p.info.kill_range(),
                name: p.name.kill_range(),
                args: kill_slice(p.args),
            })),
            Pattern::WildP(i) => Pattern::WildP(i.kill_range()),
            Pattern::AsP(p) => Pattern::AsP(Box::new(pat::AsP {
                info: p.info.kill_range(),
                name: p.name.kill_range(),
                pattern: p.pattern.kill_range(),
            })),
            Pattern::DotP(p) => Pattern::DotP(Box::new(pat::DotP {
                info: p.info.kill_range(),
                expr: p.expr.kill_range(),
            })),
            Pattern::AbsurdP(i) => Pattern::AbsurdP(i.kill_range()),
            Pattern::LitP(p) => Pattern::LitP(Box::new(pat::LitP {
                info: p.info.kill_range(),
                literal: p.literal.kill_range(),
            })),
            Pattern::PatternSynP(p) => Pattern::PatternSynP(Box::new(pat::PatternSynP {
                info: p.info.kill_range(),
                name: p.name.kill_range(),
                args: kill_slice(p.args),
            })),
            Pattern::RecP(p) => Pattern::RecP(Box::new(pat::RecP {
                kw: p.kw.kill_range(),
                info: p.info.kill_range(),
                fields: kill_slice(p.fields),
            })),
            Pattern::EqualP(p) => Pattern::EqualP(Box::new(pat::EqualP {
                info: p.info.kill_range(),
                equations: p
                    .equations
                    .map(|(a, b)| (a.kill_range(), b.kill_range())),
            })),
            Pattern::WithP(p) => Pattern::WithP(Box::new(pat::WithP {
                info: p.info.kill_range(),
                pattern: p.pattern.kill_range(),
            })),
        }
    }
}

impl<E> crate::abstract_syntax::name::IsProjP for Pattern<E> {
    /// Agda issue #3130: things like `.(p)` are deliberately *not* read as
    /// projection patterns any more.
    fn is_proj_p(&self) -> Option<(ProjOrigin, AmbiguousQName)> {
        match self {
            Pattern::ProjP(p) => Some((p.origin, p.name.clone())),
            _ => None,
        }
    }
}

/// `type HoleContent = C.HoleContent' () BindName Pattern Expr`.
pub type HoleContent = c::HoleContent<(), BindName, Pattern, Expr>;

/* -------------------------------------------------------------------------- */
/* Queries                                                                    */
/* -------------------------------------------------------------------------- */

/// `class NameToExpr`: turn a name into an expression.
pub trait NameToExpr {
    fn name_to_expr(&self) -> Expr;
}

impl NameToExpr for AbstractName {
    fn name_to_expr(&self) -> Expr {
        let x = self.name.clone();
        let ux = AmbiguousQName::unambiguous(x.clone());
        match self.kind {
            KindOfName::DataName
            | KindOfName::RecName
            | KindOfName::AxiomName
            | KindOfName::PrimName
            | KindOfName::FunName
            | KindOfName::OtherDefName
            | KindOfName::GeneralizeName
            | KindOfName::DisallowedGeneralizeName => Expr::def(x),
            KindOfName::FldName => Expr::Proj(Box::new(expr::Proj {
                origin: ProjOrigin::ProjSystem,
                name: ux,
            })),
            KindOfName::ConName | KindOfName::CoConName => Expr::Con(Box::new(ux)),
            KindOfName::PatternSynName => Expr::PatternSyn(Box::new(ux)),
            KindOfName::MacroName => Expr::Macro(Box::new(x)),
            KindOfName::QuotableName => {
                let r = x.range();
                Expr::App(Box::new(expr::App {
                    info: crate::info::default_app_info(r.clone()),
                    fun: Expr::Quote(Box::new(ExprInfo::new(r))),
                    arg: crate::common::default_named_arg(Expr::def(x)),
                }))
            }
        }
    }
}

/// `nameToExpr` for a [`ResolvedName`].
///
/// Upstream this is the `NameToExpr ResolvedName` instance, which assumes the
/// name is not `UnknownName` and calls `__IMPOSSIBLE__` if it is; here the
/// partiality is explicit.
impl NameToExpr for ResolvedName {
    fn name_to_expr(&self) -> Expr {
        resolved_name_to_expr(self).expect("nameToExpr: UnknownName")
    }
}

/// The total version of [`NameToExpr::name_to_expr`] for [`ResolvedName`].
pub fn resolved_name_to_expr(r: &ResolvedName) -> Option<Expr> {
    match r {
        ResolvedName::VarName { var, .. } => Some(Expr::Var(var.clone())),
        ResolvedName::DefinedName(_, x, s) => {
            let e = (**x).name_to_expr();
            Some(match (s, &e) {
                (Suffix::NoSuffix, _) => e,
                (Suffix::Suffix(_), _) => match e {
                    Expr::Def_(d) if d.suffix == Suffix::NoSuffix => Expr::def_(d.name, *s),
                    // Upstream: `withSuffix _ _ = __IMPOSSIBLE__`.
                    _ => return None,
                },
            })
        }
        ResolvedName::FieldName(xs) => Some(Expr::Proj(Box::new(expr::Proj {
            origin: ProjOrigin::ProjSystem,
            name: AmbiguousQName::ambig_name(xs.clone()),
        }))),
        ResolvedName::ConstructorName(_, xs) => {
            Some(Expr::Con(Box::new(AmbiguousQName::ambig_name(xs.clone()))))
        }
        ResolvedName::PatternSynResName(xs) => Some(Expr::PatternSyn(Box::new(
            AmbiguousQName::ambig_name(xs.clone()),
        ))),
        ResolvedName::UnknownName => None,
    }
}

/* -------------------------------------------------------------------------- */
/* Pattern synonyms                                                           */
/* -------------------------------------------------------------------------- */

/// The definition of a pattern synonym, excluding its name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PatternSynDefn {
    /// `patSynParams`.
    pub params: Box<[WithHiding<Name>]>,
    /// `patSynPat`: the defining pattern.  Dot and equality patterns are ruled
    /// out by the type — `E` is uninhabited.
    pub pattern: Pattern<Void>,
}

/// `type PatternSynDefns = Map QName PatternSynDefn`.
pub type PatternSynDefns = BTreeMap<QName, PatternSynDefn>;

impl KillRange for PatternSynDefn {
    fn kill_range(self) -> PatternSynDefn {
        PatternSynDefn {
            params: kill_slice(self.params),
            pattern: self.pattern.kill_range(),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Substitution into pattern-synonym right-hand sides                         */
/* -------------------------------------------------------------------------- */

/// `class SubstExpr`.
///
/// Note: only ever applied to expressions coming from the right-hand side of a
/// pattern synonym, so it does not have to handle every form of expression.
/// The forms it cannot handle are `__IMPOSSIBLE__` upstream; here they are
/// left unchanged, which is the only total behaviour available and is
/// unobservable given the precondition.
pub trait SubstExpr: Sized {
    fn subst_expr(self, s: &[(Name, Expr)]) -> Self;
}

impl<A: SubstExpr> SubstExpr for Option<A> {
    fn subst_expr(self, s: &[(Name, Expr)]) -> Self {
        self.map(|x| x.subst_expr(s))
    }
}

impl<A: SubstExpr> SubstExpr for Box<A> {
    fn subst_expr(self, s: &[(Name, Expr)]) -> Self {
        Box::new((*self).subst_expr(s))
    }
}

impl<A: SubstExpr> SubstExpr for Box<[A]> {
    fn subst_expr(self, s: &[(Name, Expr)]) -> Self {
        self.into_vec()
            .into_iter()
            .map(|x| x.subst_expr(s))
            .collect()
    }
}

impl<A: SubstExpr> SubstExpr for Vec<A> {
    fn subst_expr(self, s: &[(Name, Expr)]) -> Self {
        self.into_iter().map(|x| x.subst_expr(s)).collect()
    }
}

impl<A: SubstExpr> SubstExpr for List1<A> {
    fn subst_expr(self, s: &[(Name, Expr)]) -> Self {
        self.map(|x| x.subst_expr(s))
    }
}

impl<A: SubstExpr> SubstExpr for Arg<A> {
    fn subst_expr(self, s: &[(Name, Expr)]) -> Self {
        Arg {
            info: self.info,
            thing: self.thing.subst_expr(s),
        }
    }
}

impl<N, A: SubstExpr> SubstExpr for Named<N, A> {
    fn subst_expr(self, s: &[(Name, Expr)]) -> Self {
        Named {
            name: self.name,
            thing: self.thing.subst_expr(s),
        }
    }
}

impl<A: SubstExpr> SubstExpr for FieldAssignment<A> {
    fn subst_expr(self, s: &[(Name, Expr)]) -> Self {
        FieldAssignment {
            name: self.name,
            expr: self.expr.subst_expr(s),
        }
    }
}

impl<A: SubstExpr, B: SubstExpr> SubstExpr for (A, B) {
    fn subst_expr(self, s: &[(Name, Expr)]) -> Self {
        (self.0.subst_expr(s), self.1.subst_expr(s))
    }
}

impl SubstExpr for crate::concrete::name::Name {
    fn subst_expr(self, _s: &[(Name, Expr)]) -> Self {
        self
    }
}

impl SubstExpr for ModuleName {
    fn subst_expr(self, _s: &[(Name, Expr)]) -> Self {
        self
    }
}

impl SubstExpr for RecordAssign {
    fn subst_expr(self, s: &[(Name, Expr)]) -> Self {
        match self {
            RecordAssign::Field(a) => RecordAssign::Field(a.subst_expr(s)),
            RecordAssign::Module(m, xs) => RecordAssign::Module(m.subst_expr(s), xs),
        }
    }
}

impl SubstExpr for Expr {
    fn subst_expr(self, s: &[(Name, Expr)]) -> Expr {
        match self {
            Expr::Var(ref n) => match s.iter().find(|(m, _)| m == &**n) {
                Some((_, e)) => e.clone(),
                None => self,
            },
            Expr::App(a) => Expr::App(Box::new(expr::App {
                info: a.info,
                fun: a.fun.subst_expr(s),
                arg: a.arg.subst_expr(s),
            })),
            Expr::Rec(r) => Expr::Rec(Box::new(expr::Rec {
                kw: r.kw,
                info: r.info,
                assigns: r.assigns.subst_expr(s),
            })),
            Expr::ScopedExpr(e) => Expr::ScopedExpr(Box::new(expr::ScopedExpr {
                scope: e.scope,
                expr: e.expr.subst_expr(s),
            })),
            // Generated only for `do` at the moment, so it cannot occur in a
            // pattern synonym right-hand side; handled anyway, as upstream.
            Expr::Qualified(q) => Expr::Qualified(Box::new(expr::Qualified {
                module: q.module,
                expr: q.expr.subst_expr(s),
            })),
            // `Con`, `Proj`, `Def'`, `PatternSyn`, `Lit`, `Underscore`: no
            // subexpressions.  Everything else is `__IMPOSSIBLE__` upstream.
            _ => self,
        }
    }
}

/// `insertImplicitPatSynArgs`.
///
/// Matches the arguments a pattern synonym is used with against the parameters
/// it was defined with, inserting wildcards for the omitted implicit ones.
/// Returns the substitution together with any left-over parameters (the
/// synonym being under-applied), or `None` if the arguments do not match.
pub fn insert_implicit_pat_syn_args<A: HasRange + Clone>(
    wild: &dyn Fn(Hiding, Range) -> A,
    r: Range,
    ns: &[WithHiding<Name>],
    as_: &[NamedArg<A>],
) -> Option<(Vec<(Name, A)>, Vec<WithHiding<Name>>)> {
    fn matches_next<A>(n: &WithHiding<Name>, a: &NamedArg<A>) -> bool {
        crate::common::same_hiding(n, a)
            && crate::common::bare_name_of(a)
                .is_none_or(|x| x.as_str() == n.thing.concrete.to_raw_name())
    }

    let mut sub = Vec::with_capacity(ns.len());
    let mut r = r;
    let mut ns = ns;
    let mut as_ = as_;
    loop {
        match (ns.split_first(), as_.is_empty()) {
            (None, true) => return Some((sub, Vec::new())),
            // Too many arguments.
            (None, false) => return None,
            (Some((n, rest)), _) => {
                // Under-applied: stop at the first visible parameter with no
                // argument left.
                if as_.is_empty() && crate::common::visible(n) {
                    let mut left = vec![n.clone()];
                    left.extend_from_slice(rest);
                    return Some((sub, left));
                }
                let p = if let Some(a) = as_.first() {
                    if matches_next(n, a) {
                        as_ = &as_[1..];
                        a.thing.thing.clone()
                    } else if crate::common::visible(n) {
                        return None;
                    } else {
                        wild(n.hiding, r.clone())
                    }
                } else if crate::common::visible(n) {
                    return None;
                } else {
                    wild(n.hiding, r.clone())
                };
                r = p.range();
                sub.push((n.thing.clone(), p));
                ns = rest;
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Declaration spines                                                         */
/* -------------------------------------------------------------------------- */

/// Declaration spines, used in debugging to make it easy to see where
/// constructors such as `ScopedDecl` and `Mutual` sit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeclarationSpine {
    AxiomS,
    GeneralizeS,
    FieldS,
    PrimitiveS,
    MutualS(List1<DeclarationSpine>),
    SectionS(Box<[DeclarationSpine]>),
    ApplyS,
    ImportS,
    PragmaS,
    OpenS,
    FunDefS(List1<ClauseSpine>),
    DataSigS,
    DataDefS,
    RecSigS,
    RecDefS(Box<[DeclarationSpine]>),
    PatternSynDefS,
    UnquoteDeclS,
    UnquoteDefS,
    UnquoteDataS,
    ScopedDeclS(List1<DeclarationSpine>),
    UnfoldingDeclS,
}

/// Clause spines.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClauseSpine(pub RHSSpine, pub WhereDeclarationsSpine);

/// Right-hand side spines.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RHSSpine {
    RHSS,
    AbsurdRHSS,
    WithRHSS(List1<ClauseSpine>),
    RewriteRHSS(Box<RHSSpine>, Box<WhereDeclarationsSpine>),
}

/// Spines corresponding to [`WhereDeclarations`] values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhereDeclarationsSpine(pub Option<Box<DeclarationSpine>>);

/// `declarationSpine`.
pub fn declaration_spine(d: &Declaration) -> DeclarationSpine {
    use DeclarationSpine as S;
    match d {
        Declaration::Axiom(_) => S::AxiomS,
        Declaration::Generalize(_) => S::GeneralizeS,
        Declaration::Field(_) => S::FieldS,
        Declaration::Primitive(_) => S::PrimitiveS,
        Declaration::Mutual(m) => S::MutualS(m.decls.clone().map(|d| declaration_spine(&d))),
        Declaration::Section(s) => {
            S::SectionS(s.decls.iter().map(declaration_spine).collect())
        }
        Declaration::Apply(_) => S::ApplyS,
        Declaration::Import(_) => S::ImportS,
        Declaration::Pragma(_) => S::PragmaS,
        Declaration::Open(_) => S::OpenS,
        Declaration::FunDef(f) => S::FunDefS(f.clauses.clone().map(|c| clause_spine(&c))),
        Declaration::DataSig(_) => S::DataSigS,
        Declaration::DataDef(_) => S::DataDefS,
        Declaration::RecSig(_) => S::RecSigS,
        Declaration::RecDef(r) => S::RecDefS(r.decls.iter().map(declaration_spine).collect()),
        Declaration::PatternSynDef(_) => S::PatternSynDefS,
        Declaration::UnquoteDecl(_) => S::UnquoteDeclS,
        Declaration::UnquoteDef(_) => S::UnquoteDefS,
        Declaration::UnquoteData(_) => S::UnquoteDataS,
        Declaration::ScopedDecl(s) => S::ScopedDeclS(s.decls.clone().map(|d| declaration_spine(&d))),
        // Upstream really does answer `UnquoteDeclS` here.
        Declaration::UnfoldingDecl(_) => S::UnquoteDeclS,
    }
}

/// `clauseSpine`.
pub fn clause_spine(c: &Clause) -> ClauseSpine {
    ClauseSpine(
        rhs_spine(&c.rhs),
        where_declarations_spine(&c.where_decls),
    )
}

/// `rhsSpine`.
pub fn rhs_spine(r: &RHS) -> RHSSpine {
    match r {
        RHS::RHS(_) => RHSSpine::RHSS,
        RHS::AbsurdRHS => RHSSpine::AbsurdRHSS,
        RHS::WithRHS(w) => RHSSpine::WithRHSS(w.clauses.clone().map(|c| clause_spine(&c))),
        RHS::RewriteRHS(w) => RHSSpine::RewriteRHSS(
            Box::new(rhs_spine(&w.rhs)),
            Box::new(where_declarations_spine(&w.where_decls)),
        ),
    }
}

/// `whereDeclarationsSpine`.
pub fn where_declarations_spine(w: &WhereDeclarations) -> WhereDeclarationsSpine {
    WhereDeclarationsSpine(
        w.decls
            .as_ref()
            .map(|d| Box::new(declaration_spine(d))),
    )
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
pub(crate) mod test_support {
    //! Builders shared by the tests of this module and its submodules.
    use super::*;
    use crate::position::{Interval, Position};
    use crate::top_level_module_name::boot::ModuleNameHash;

    pub fn r(a: u32, b: u32) -> Range {
        Interval::new(Position::new(a, 1, a), Position::new(b, 1, b)).range()
    }

    pub fn supply() -> name::NameIdSupply {
        name::NameIdSupply::new(ModuleNameHash(1))
    }

    pub fn name(s: &mut name::NameIdSupply, x: &str) -> Name {
        s.fresh_name(Range::None, x)
    }

    pub fn qname(s: &mut name::NameIdSupply, x: &str) -> QName {
        QName::new(ModuleName::none(), name(s, x))
    }

    pub fn var(s: &mut name::NameIdSupply, x: &str) -> Expr {
        Expr::Var(Box::new(name(s, x)))
    }

    pub fn app(f: Expr, a: Expr) -> Expr {
        Expr::App(Box::new(expr::App {
            info: default_app_info_(),
            fun: f,
            arg: crate::common::default_named_arg(a),
        }))
    }

    pub fn scoped(e: Expr) -> Expr {
        Expr::ScopedExpr(Box::new(expr::ScopedExpr {
            scope: ScopeInfo::default(),
            expr: e,
        }))
    }

    pub fn lam(s: &mut name::NameIdSupply, x: &str, body: Expr) -> Expr {
        Expr::Lam(Box::new(expr::Lam {
            info: expr_no_range(),
            binding: mk_domain_free(crate::common::default_named_arg(mk_binder_(name(s, x)))),
            body,
        }))
    }

    pub fn var_p(s: &mut name::NameIdSupply, x: &str) -> Pattern {
        Pattern::VarP(Box::new(mk_bind_name(name(s, x))))
    }

    pub fn con_p(c: QName, args: Vec<Pattern>) -> Pattern {
        Pattern::ConP(Box::new(pat::ConP {
            info: ConPatInfo::default(),
            name: AmbiguousQName::unambiguous(c),
            args: args
                .into_iter()
                .map(crate::common::default_named_arg)
                .collect(),
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::test_support::*;
    use super::*;

    /// The whole point of the representation.  These numbers are quoted in the
    /// module documentation; if one of them changes, a variant grew a field
    /// that should have been boxed.
    #[test]
    fn every_syntax_enum_is_a_tag_and_a_pointer() {
        assert_eq!(std::mem::size_of::<Expr>(), 16);
        assert_eq!(std::mem::size_of::<Declaration>(), 16);
        assert_eq!(std::mem::size_of::<Pattern>(), 16);
        // ... including at a different dot-pattern type.
        assert_eq!(std::mem::size_of::<Pattern<Void>>(), 16);
        assert_eq!(std::mem::size_of::<LetBinding>(), 16);
        assert_eq!(std::mem::size_of::<TypedBinding>(), 16);
        assert_eq!(std::mem::size_of::<LamBinding>(), 16);
        assert_eq!(std::mem::size_of::<RHS>(), 16);
        assert_eq!(std::mem::size_of::<ModuleApplication>(), 16);
        assert_eq!(std::mem::size_of::<Telescope>(), 16);
        // Not an enum, but it sits in every with-clause: a 16-byte pattern
        // plus the two 4-byte internal-syntax handles.
        assert_eq!(std::mem::size_of::<ProblemEq>(), 24);
    }

    #[test]
    fn get_range_reaches_through_composite_nodes() {
        let mut s = supply();
        let e = Expr::Dot(Box::new(expr::Dot {
            info: ExprInfo::new(r(3, 9)),
            expr: var(&mut s, "x"),
        }));
        assert_eq!(e.range(), r(3, 9));

        // A `Pi` reports its own info, a `Generalized` its body's, a
        // `ScopedExpr` the wrapped expression's, and a `DontCare` nothing.
        let tel = List1::singleton(mk_t_bind(
            r(1, 2),
            List1::singleton(crate::common::default_named_arg(mk_binder_(name(
                &mut s, "y",
            )))),
            Expr::underscore(),
        ));
        let pi = Expr::Pi(Box::new(expr::Pi {
            info: ExprInfo::new(r(1, 20)),
            telescope: tel,
            body: e.clone(),
        }));
        assert_eq!(pi.range(), r(1, 20));
        assert_eq!(scoped(pi.clone()).range(), r(1, 20));
        assert_eq!(Expr::DontCare(Box::new(pi.clone())).range(), Range::None);

        let g = generalized(
            BTreeSet::from([qname(&mut s, "A")]),
            Expr::Dot(Box::new(expr::Dot {
                info: ExprInfo::new(r(4, 8)),
                expr: Expr::underscore(),
            })),
        );
        assert_eq!(g.range(), r(4, 8));
    }

    #[test]
    fn kill_range_reaches_through_composite_nodes() {
        let mut s = supply();
        let e = Expr::Lit(Box::new(expr::Lit {
            info: ExprInfo::new(r(1, 4)),
            literal: crate::literal::Literal::LitWord64(7),
        }));
        let inner = app(var(&mut s, "f"), e);
        let outer = Expr::WithApp(Box::new(expr::WithApp {
            info: ExprInfo::new(r(1, 30)),
            fun: inner,
            args: List1::singleton(Expr::Quote(Box::new(ExprInfo::new(r(10, 12))))),
        }));
        assert_eq!(outer.range(), r(1, 30));

        let killed = outer.kill_range();
        assert_eq!(killed.range(), Range::None);
        // Every nested range is gone, not only the outermost one.
        let mut ranges = Vec::new();
        crate::abstract_syntax::views::ExprLike::fold_expr(&killed, &mut |x| {
            ranges.push(x.range())
        });
        assert!(ranges.iter().all(|x| x.is_none()), "{ranges:?}");
    }

    #[test]
    fn kill_range_keeps_the_non_range_payload() {
        let mut s = supply();
        let d = Declaration::Pragma(Box::new(decl::Pragma {
            range: r(1, 9),
            pragma: Pragma::StaticPragma(Box::new(qname(&mut s, "f"))),
        }));
        assert_eq!(d.range(), r(1, 9));
        let d = d.kill_range();
        assert_eq!(d.range(), Range::None);
        assert!(matches!(
            d,
            Declaration::Pragma(ref p) if matches!(p.pragma, Pragma::StaticPragma(_))
        ));
    }

    #[test]
    fn smart_constructors_do_nothing_when_there_is_nothing_to_do() {
        let mut s = supply();
        let body = var(&mut s, "e");
        // `generalized` with an empty set is the identity.
        assert_eq!(generalized(BTreeSet::new(), body.clone()), body);
        // `mkPi` with an empty telescope is the identity.
        assert_eq!(
            mk_pi(expr_no_range(), Box::new([]), body.clone()),
            body
        );
        // `mkLet` with no bindings is the identity.
        assert_eq!(mk_let(expr_no_range(), Vec::new(), body.clone()), body);
        // `mkTLet` with no bindings is `Nothing`.
        assert!(mk_t_let(Range::None, Vec::new()).is_none());
        // ... and with bindings it is not.
        let b = LetBinding::LetOpen(Box::new(binding::LetOpen {
            info: crate::info::ModuleInfo::default(),
            name: ModuleName::none(),
            directive: crate::common::default_import_dir(),
        }));
        assert!(mk_t_let(Range::None, vec![b]).is_some());
    }

    #[test]
    fn generalized_sorts_and_deduplicates() {
        let mut s = supply();
        let a = qname(&mut s, "A");
        let b = qname(&mut s, "B");
        let g = generalized(
            BTreeSet::from([b.clone(), a.clone(), a.clone()]),
            Expr::underscore(),
        );
        match g {
            Expr::Generalized(g) => {
                assert_eq!(g.names.len(), 2);
                assert!(g.names.as_slice().windows(2).all(|w| w[0] < w[1]));
            }
            _ => panic!("expected a Generalized"),
        }
    }

    #[test]
    fn bind_name_equality_also_compares_the_concrete_name() {
        let mut s = supply();
        let x = name(&mut s, "x");
        // Same `NameId`, different concrete name: equal as `Name`s, different
        // as `BindName`s.  This is what makes `--caching` distinguish
        // `{_ : A} -> ..` from `{r : A} -> ..`.
        let mut y = x.clone();
        y.concrete = crate::concrete::name::simple_name("y");
        assert_eq!(x.id, y.id);
        assert_ne!(BindName(x.clone()), BindName(y.clone()));
        assert_eq!(BindName(x.clone()), BindName(x));
    }

    #[test]
    fn where_declarations_invariant() {
        let w = no_where_decls();
        assert!(w.invariant());
        assert_eq!(w.range(), Range::None);

        let section = Declaration::Section(Box::new(decl::Section {
            range: r(1, 5),
            erased: Default::default(),
            name: ModuleName::none(),
            telescope: GeneralizeTelescope::default(),
            decls: Box::new([]),
        }));
        let good = WhereDeclarations {
            module: None,
            anywhere: true,
            decls: Some(Box::new(section)),
        };
        assert!(good.invariant());
        assert_eq!(good.range(), r(1, 5));

        let bad = WhereDeclarations {
            decls: Some(Box::new(Declaration::UnfoldingDecl(Box::new(
                decl::UnfoldingDecl {
                    range: Range::None,
                    names: Box::new([]),
                    ..Default::default()
                },
            )))),
            ..WhereDeclarations::default()
        };
        assert!(!bad.invariant());
    }

    #[test]
    fn rewrite_rhs_invariant() {
        let nested = RHS::RewriteRHS(Box::new(rhs::RewriteRHS {
            eqns: Box::new([]),
            stripped_pats: Box::new([]),
            rhs: RHS::AbsurdRHS,
            where_decls: no_where_decls(),
        }));
        assert!(nested.invariant());
        let bad = RHS::RewriteRHS(Box::new(rhs::RewriteRHS {
            eqns: Box::new([]),
            stripped_pats: Box::new([]),
            rhs: nested,
            where_decls: no_where_decls(),
        }));
        assert!(!bad.invariant());
    }

    #[test]
    fn any_abstract_looks_inside_wrappers() {
        let mut s = supply();
        let mk = |s: &mut name::NameIdSupply, a: crate::common::IsAbstract| {
            let n = name(s, "f");
            Declaration::FunDef(Box::new(decl::FunDef {
                info: DefInfo::new(
                    n.clone(),
                    crate::fixity::Fixity_::NONE,
                    crate::common::Access::PublicAccess,
                    a,
                    Range::None,
                ),
                name: QName::new(ModuleName::none(), n),
                clauses: List1::singleton(Clause {
                    lhs: LHS {
                        info: crate::info::LHSInfo::default(),
                        core: LHSCore::LHSHead {
                            def_name: qname(s, "f"),
                            pats: Vec::new(),
                        },
                    },
                    stripped_pats: Box::new([]),
                    rhs: RHS::AbsurdRHS,
                    where_decls: no_where_decls(),
                    catchall: Default::default(),
                }),
            }))
        };
        let concrete = mk(&mut s, crate::common::IsAbstract::ConcreteDef);
        let abstract_ = mk(&mut s, crate::common::IsAbstract::AbstractDef);
        assert!(!concrete.any_abstract());
        assert!(abstract_.any_abstract());

        let wrapped = Declaration::Mutual(Box::new(decl::Mutual {
            info: crate::info::MutualInfo::default(),
            decls: List1::cons(concrete, vec![abstract_]),
        }));
        assert!(wrapped.any_abstract());
    }

    #[test]
    fn axiom_name_sees_through_scope_annotations() {
        let mut s = supply();
        let q = qname(&mut s, "postulated");
        let ax = Declaration::Axiom(Box::new(decl::Axiom {
            kind: KindOfName::AxiomName,
            info: DefInfo::new(
                name(&mut s, "postulated"),
                crate::fixity::Fixity_::NONE,
                crate::common::Access::PublicAccess,
                crate::common::IsAbstract::ConcreteDef,
                Range::None,
            ),
            arg_info: crate::common::default_arg_info(),
            polarities: None,
            name: q.clone(),
            ty: Expr::underscore(),
        }));
        assert_eq!(axiom_name(&ax), Some(&q));
        let scoped = Declaration::ScopedDecl(Box::new(decl::ScopedDecl {
            scope: ScopeInfo::default(),
            decls: List1::singleton(ax),
        }));
        assert_eq!(axiom_name(&scoped), Some(&q));
        assert!(axiom_name(&Declaration::UnfoldingDecl(Box::new(
            decl::UnfoldingDecl {
                range: Range::None,
                names: Box::new([]),
                ..Default::default()
            }
        )))
        .is_none());
    }

    #[test]
    fn renaming_size_counts_the_range() {
        let mut s = supply();
        let a = qname(&mut s, "a");
        let b = qname(&mut s, "b");
        let mut names: Ren<QName> = Ren::new();
        names.insert(a.clone(), List1::cons(a.clone(), vec![b.clone()]));
        names.insert(b, List1::singleton(a));
        assert_eq!(renaming_size(&names), 3);
    }

    #[test]
    fn set_range_on_a_pattern_touches_only_the_outermost_constructor() {
        let mut s = supply();
        let inner = var_p(&mut s, "x");
        let p = con_p(qname(&mut s, "suc"), vec![inner]);
        let p = p.set_range(r(2, 8));
        assert_eq!(p.range(), r(2, 8));
        match &p {
            Pattern::ConP(c) => {
                assert_eq!(c.args[0].thing.thing.range(), Range::None)
            }
            _ => panic!("expected a ConP"),
        }
    }

    #[test]
    fn lambda_lift_expr_wraps_outermost_first() {
        let mut s = supply();
        let x = name(&mut s, "x");
        let y = name(&mut s, "y");
        let body = var(&mut s, "b");
        let e = lambda_lift_expr(
            &[
                WithHiding::new(Hiding::Hidden, x),
                WithHiding::pure(y),
            ],
            body.clone(),
        );
        let v = crate::abstract_syntax::views::lam_view(e);
        assert_eq!(v.bindings.len(), 2);
        // The first name became the *outer* lambda, and kept its hiding.
        assert_eq!(v.bindings[0].get_hiding(), Hiding::Hidden);
        assert_eq!(v.bindings[1].get_hiding(), Hiding::NotHidden);
        assert_eq!(v.body, body);
    }

    #[test]
    fn subst_expr_replaces_free_variables() {
        let mut s = supply();
        let x = name(&mut s, "x");
        let repl = var(&mut s, "r");
        let e = app(var(&mut s, "f"), Expr::Var(Box::new(x.clone())));
        let out = e.subst_expr(&[(x, repl.clone())]);
        let v = crate::abstract_syntax::views::app_view(out);
        assert_eq!(v.args[0].thing.thing, repl);
    }

    #[test]
    fn insert_implicit_pat_syn_args_matches_visible_arguments() {
        let mut s = supply();
        let x = name(&mut s, "x");
        let a = var(&mut s, "a");
        let wild = |_h: Hiding, _r: Range| Expr::underscore();
        let (sub, left) = insert_implicit_pat_syn_args(
            &wild,
            Range::None,
            &[WithHiding::pure(x.clone())],
            &[crate::common::default_named_arg(a.clone())],
        )
        .expect("should match");
        assert!(left.is_empty());
        assert_eq!(sub.len(), 1);
        assert_eq!(sub[0].0, x);
        assert_eq!(sub[0].1, a);
    }

    #[test]
    fn insert_implicit_pat_syn_args_inserts_wildcards_for_hidden_parameters() {
        let mut s = supply();
        let h = name(&mut s, "h");
        let x = name(&mut s, "x");
        let a = var(&mut s, "a");
        let wild = |_h: Hiding, _r: Range| Expr::underscore();
        let (sub, left) = insert_implicit_pat_syn_args(
            &wild,
            Range::None,
            &[
                WithHiding::new(Hiding::Hidden, h.clone()),
                WithHiding::pure(x.clone()),
            ],
            &[crate::common::default_named_arg(a.clone())],
        )
        .expect("should match");
        assert!(left.is_empty());
        assert_eq!(sub.len(), 2);
        assert!(sub[0].1.is_underscore());
        assert_eq!(sub[1].1, a);
    }

    #[test]
    fn insert_implicit_pat_syn_args_reports_under_and_over_application() {
        let mut s = supply();
        let x = name(&mut s, "x");
        let y = name(&mut s, "y");
        let a = var(&mut s, "a");
        let wild = |_h: Hiding, _r: Range| Expr::underscore();
        // Under-applied: the left-over parameters come back.
        let (sub, left) = insert_implicit_pat_syn_args(
            &wild,
            Range::None,
            &[WithHiding::pure(x), WithHiding::pure(y.clone())],
            &[crate::common::default_named_arg(a.clone())],
        )
        .expect("under-application is allowed");
        assert_eq!(sub.len(), 1);
        assert_eq!(left.len(), 1);
        assert_eq!(left[0].thing, y);

        // Over-applied: no match at all.
        assert!(insert_implicit_pat_syn_args(
            &wild,
            Range::None,
            &[],
            &[crate::common::default_named_arg(a)],
        )
        .is_none());
    }

    #[test]
    fn declaration_spine_shows_the_wrappers() {
        let mut s = supply();
        let d = Declaration::UnfoldingDecl(Box::new(decl::UnfoldingDecl {
            range: Range::None,
            names: Box::new([]),
            ..Default::default()
        }));
        let m = Declaration::Mutual(Box::new(decl::Mutual {
            info: crate::info::MutualInfo::default(),
            decls: List1::singleton(d),
        }));
        let scoped = Declaration::ScopedDecl(Box::new(decl::ScopedDecl {
            scope: ScopeInfo::default(),
            decls: List1::singleton(m),
        }));
        let _ = &mut s;
        assert_eq!(
            declaration_spine(&scoped),
            DeclarationSpine::ScopedDeclS(List1::singleton(DeclarationSpine::MutualS(
                List1::singleton(DeclarationSpine::UnquoteDeclS)
            )))
        );
    }
}
