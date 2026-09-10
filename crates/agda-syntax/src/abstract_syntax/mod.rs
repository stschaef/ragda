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
//! | type          | bytes |
//! |---------------|-------|
//! | [`Expr`]      | 16    |
//! | [`Declaration`] | 16  |
//! | [`Pattern`]   | 16    |
//! | [`LetBinding`] | 16   |
//! | [`TypedBinding`] | 16 |
//! | [`LamBinding`] | 16   |
//! | [`RHS`]       | 16    |
//!
//! This is a strict win over the inline-`Range` shape whenever a node occupies
//! a slot in a parent — which is every node but the root: a boxed `App` costs
//! 16 bytes in the parent plus one allocation for the payload, against 40
//! bytes in the parent plus one allocation for the same payload.  It also
//! makes a `Box<[NamedArg<Expr>]>` argument list 2.5x denser.  The sizes are
//! asserted in the tests at the bottom of this file so that a later change
//! that inflates a variant fails loudly.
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
    Arg, ArgInfo, BackendName, BinderNameOrigin, Catchall, ConOrigin, Erased, ForceRecordEta,
    Hiding, ImportDirective as CommonImportDirective, ImportedName as CommonImportedName,
    InteractionId, KwRange, LensHiding, Named, NamedArg, OverlapMode, PositivityCheck,
    PragmaPolarities, ProjOrigin, RString, Ranged, Renaming as CommonRenaming, RecordDirectives as CommonRecordDirectives,
    RewriteEqn as CommonRewriteEqn, UniverseCheck, WithHiding,
};
use crate::common::aspect::Aspects;
use crate::concrete::{self as c, FieldAssignment, TacticAttribute as CTacticAttribute};
use crate::info::{
    default_app_info_, expr_no_range, AppInfo, ConPatInfo, DeclInfo, DefInfo as DefInfo_, ExprInfo,
    LHSInfo, LetInfo, MetaInfo, ModuleInfo, MutualInfo, PatInfo,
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
    Module(ModuleName),
}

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
#[derive(Clone, Debug)]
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
            Expr::Var(x) => Expr::Var(Box::new(x.kill_range())),
            Expr::Def_(d) => Expr::Def_(Box::new(expr::Def_ {
                name: d.name.kill_range(),
                // `instance KillRange Suffix where killRange = id`.
                suffix: d.suffix,
            })),
            Expr::Proj(p) => Expr::Proj(Box::new(expr::Proj {
                origin: p.origin,
                name: p.name.kill_range(),
            })),
            Expr::Con(x) => Expr::Con(Box::new(x.kill_range())),
            Expr::PatternSyn(x) => Expr::PatternSyn(Box::new(x.kill_range())),
            Expr::Macro(x) => Expr::Macro(Box::new(x.kill_range())),
            Expr::Lit(l) => Expr::Lit(Box::new(expr::Lit {
                info: l.info.kill_range(),
                literal: l.literal.kill_range(),
            })),
            Expr::QuestionMark(q) => Expr::QuestionMark(Box::new(expr::QuestionMark {
                info: q.info.kill_range(),
                id: q.id,
            })),
            Expr::Underscore(i) => Expr::Underscore(Box::new(i.kill_range())),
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
            Expr::Quote(i) => Expr::Quote(Box::new(i.kill_range())),
            Expr::QuoteTerm(i) => Expr::QuoteTerm(Box::new(i.kill_range())),
            Expr::Unquote(i) => Expr::Unquote(Box::new(i.kill_range())),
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
            Expr::DontCare(e) => Expr::DontCare(Box::new(e.kill_range())),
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
