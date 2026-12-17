//! Mirrors `Agda.Syntax.Concrete`: the syntax as written by the user, before
//! scope checking and operator resolution.
//!
//! The concrete syntax is a raw representation of the program text without any
//! desugaring at all.  This is what the parser produces; the idea is that if we
//! keep the concrete syntax around it can be printed exactly as the user wrote
//! it.
//!
//! # Staging: `Ident` / `RawApp` / `OpApp`
//!
//! Three constructors of [`Expr`] look like application and are *not*
//! interchangeable; a lot of downstream behaviour depends on the distinction.
//!
//! * [`Expr::Ident`] is a bare (possibly qualified) name as written.
//! * [`Expr::RawApp`] is what the parser emits for a juxtaposition
//!   `e1 e2 .. en`: an unresolved, flat list of at least two expressions.  It
//!   carries no information about which of them is an operator, because at
//!   parse time that is not yet known.
//! * [`Expr::OpApp`] is what the *mixfix operator parser* produces from a
//!   `RawApp` once fixities are in scope: an operator name together with its
//!   arguments and placeholders for the sections' missing arguments.
//! * [`Expr::App`] is ordinary function application, produced by the operator
//!   parser and by desugaring, never directly by the layout of a juxtaposition.
//!
//! [`Pattern::RawAppP`] / [`Pattern::OpAppP`] / [`Pattern::AppP`] stand in
//! exactly the same relation.
//!
//! # Deviation from the Haskell original
//!
//! ## Node size
//!
//! Agda holds the whole concrete syntax of a library live at once during scope
//! checking, so per-node size is the dominant memory cost of the front end.
//! Two rules keep it down:
//!
//! 1. **Every [`Expr`] and [`Pattern`] variant is a `Range` (32 bytes) plus at
//!    most one machine word.**  Any variant that would need more has its
//!    remaining fields moved into a boxed payload struct named after the
//!    constructor (`Expr::App(Range, Box<App>)` and so on).  That makes
//!    `size_of::<Expr>() == size_of::<Pattern>() == 48`, which is the floor
//!    given a 32-byte inline `Range`, and it means a fat variant like
//!    `Record` costs one pointer in every node rather than eighty bytes.
//!    It also turns multi-field variants into a *single* allocation instead of
//!    one per boxed field.
//! 2. **Lists in the stored tree are `Box<[T]>` (16 bytes), not `Vec<T>`
//!    (24 bytes plus slack).**  The concrete tree is built once by the parser
//!    and thereafter only read, so there is never anything to push and the
//!    spare capacity of a `Vec` is pure waste.  The exceptions are
//!    [`LHSCore`] and [`AppView`], which are transient builders that the
//!    operator parser appends to.
//!
//! The sizes are asserted in the tests below; the assertions are meant to fail
//! loudly if someone inflates a variant.
//!
//! ## Other deviations
//!
//! * `Applicative`-generic functions (`exprToPattern`) become one function
//!   taking a fallback closure returning `Option`, instantiated twice.
//! * `Either FieldAssignment ModuleAssignment` becomes the named enum
//!   [`RecordAssignment`].
//! * `Set1 A.Name` (a non-empty set) is stored as a [`Set1`], currently an
//!   alias for `List1`, because `Agda.Utils.Set1` has not been ported.
//! * [`List2`] is defined here, backed by a `Box<[T]>`, because
//!   `Agda.Utils.List2` has not been ported to `agda_utils` yet.  It should
//!   move to `agda_utils::list2` when that module appears.
//! * [`Occurrence`] is defined here rather than in
//!   `Agda.TypeChecking.Positivity.Occurrence`, because that module lives in
//!   the `agda-tc` crate, which depends on `agda-syntax`.  The datatype is
//!   pure syntax (it is what a `POLARITY` pragma parses to) and has no
//!   type-checking content; `agda_tc` should re-export it.
//! * `NFData` instances are not ported: Rust has no laziness to force.

pub mod attribute;
pub mod definitions;
pub mod fixity;
pub mod glyph;
pub mod name;
pub mod operators;
pub mod pattern;
pub mod mismatch;
pub mod pretty;

use crate::common::aspect::{Aspects, Induction};
use crate::common::{
    self, Access, Arg, ArgInfo, BackendName, BinderNameOrigin, Catchall, Erased, Hiding,
    IsInstance, KwRange, LensHiding, LensRelevance, MaybePlaceholder, Named, NamedArg, Named_,
    Nat, Origin, OriginIrrelevant, OriginRelevant, OriginShapeIrrelevant, OverlapMode,
    Overlappable, RString, Ranged, Relevance, TerminationCheck, WithHiding, default_arg,
    default_named_arg, hide, make_instance, un_arg_keep_hiding,
};
use crate::fixity::{Fixity, Fixity_};
use crate::literal::Literal;
use crate::notation::Notation;
use crate::position::{fuse_ranges, HasRange, KillRange, Range, SetRange};
use agda_utils::{List1, Symbol};

pub use crate::concrete::name::{Name, NamePart, QName};
pub use crate::fixity::ThingWithFixity;

use crate::abstract_syntax::name as a;

/* -------------------------------------------------------------------------- */
/* Small container types                                                      */
/* -------------------------------------------------------------------------- */

/// A list with at least two elements.  `Agda.Utils.List2`.
///
/// Backed by a `Box<[T]>`: the concrete tree never grows one of these after
/// the parser has built it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct List2<T> {
    // Invariant: `len() >= 2`.  The field is private so no other code can
    // break it.
    inner: Box<[T]>,
}

impl<T> List2<T> {
    /// `List2 x y rest`.
    pub fn new(x: T, y: T, rest: Vec<T>) -> Self {
        let mut v = Vec::with_capacity(rest.len() + 2);
        v.push(x);
        v.push(y);
        v.extend(rest);
        List2 {
            inner: v.into_boxed_slice(),
        }
    }

    /// Promote a vector, failing when it holds fewer than two elements.
    pub fn from_vec(v: Vec<T>) -> Option<Self> {
        if v.len() < 2 {
            None
        } else {
            Some(List2 {
                inner: v.into_boxed_slice(),
            })
        }
    }

    /// `invariant`: at least two elements.
    pub fn invariant(&self) -> bool {
        self.inner.len() >= 2
    }

    pub fn into_vec(self) -> Vec<T> {
        self.inner.into_vec()
    }

    pub fn as_slice(&self) -> &[T] {
        &self.inner
    }

    pub fn map<U>(self, f: impl FnMut(T) -> U) -> List2<U> {
        List2 {
            inner: self.inner.into_vec().into_iter().map(f).collect(),
        }
    }

    /// Apply a partial function to every element, failing as soon as it does.
    pub fn try_map<U>(self, mut f: impl FnMut(T) -> Option<U>) -> Option<List2<U>> {
        let mut out = Vec::with_capacity(self.inner.len());
        for x in self.inner.into_vec() {
            out.push(f(x)?);
        }
        Some(List2 {
            inner: out.into_boxed_slice(),
        })
    }
}

impl<T> std::ops::Deref for List2<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.inner
    }
}

impl<T> IntoIterator for List2<T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        self.inner.into_vec().into_iter()
    }
}

/// A non-empty set.  `Agda.Utils.Set1`.
///
/// Deviation: stored as a [`List1`] until `Agda.Utils.Set1` is ported.  The
/// only use here is the set of abstract names an ambiguous operator name may
/// resolve to, which is small and built once.
pub type Set1<T> = List1<T>;

/// Occurrences, as written in a `POLARITY` pragma.
///
/// Upstream this is `Agda.TypeChecking.Positivity.Occurrence.Occurrence`; see
/// the module-level deviation note for why it lives here.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Occurrence {
    /// Arbitrary occurrence (positive and negative).
    Mixed,
    /// Negative occurrence.
    JustNeg,
    /// Positive occurrence, but not strictly positive.
    JustPos,
    /// Strictly positive occurrence.
    StrictPos,
    /// Guarded strictly positive occurrence (i.e. under `∞`).
    GuardPos,
    /// No occurrence.
    Unused,
}

impl KillRange for Occurrence {
    fn kill_range(self) -> Self {
        self
    }
}

/* -------------------------------------------------------------------------- */
/* Helpers for containers the position module does not cover                  */
/* -------------------------------------------------------------------------- */

fn kill_slice<T: KillRange>(xs: Box<[T]>) -> Box<[T]> {
    xs.into_vec().into_iter().map(KillRange::kill_range).collect()
}

fn kill_list1<T: KillRange>(xs: List1<T>) -> List1<T> {
    xs.map(KillRange::kill_range)
}

fn kill_list2<T: KillRange>(xs: List2<T>) -> List2<T> {
    xs.map(KillRange::kill_range)
}

/// `getRange` of three things at once; upstream spells this `getRange (a,b,c)`.
fn range3<A: HasRange + ?Sized, B: HasRange + ?Sized, C: HasRange + ?Sized>(
    a: &A,
    b: &B,
    c: &C,
) -> Range {
    fuse_ranges([a.range(), b.range(), c.range()])
}

/* -------------------------------------------------------------------------- */
/* Operator applications                                                      */
/* -------------------------------------------------------------------------- */

/// An argument of an operator application.
///
/// `SyntaxBindingLambda` exists because a `syntax` declaration may bind
/// variables in one of its arguments (Agda issue #358).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OpApp<E = Expr> {
    /// An abstraction inside a special syntax declaration.
    SyntaxBindingLambda(Range, Box<SyntaxBindingLambda<E>>),
    /// An ordinary argument.
    Ordinary(E),
}

/// Payload of [`OpApp::SyntaxBindingLambda`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SyntaxBindingLambda<E = Expr> {
    pub bindings: List1<LamBinding>,
    pub body: E,
}

/// `fromOrdinary`: the argument of an [`OpApp::Ordinary`], or a default.
pub fn from_ordinary<E>(default: E, o: OpApp<E>) -> E {
    match o {
        OpApp::Ordinary(e) => e,
        _ => default,
    }
}

/// `OpAppArgs'`: the arguments of an operator application.
///
/// Every argument may be a `Placeholder`, standing for the missing argument of
/// a section (`_+ 1`).
pub type OpAppArgs<E = Expr> = List1<NamedArg<MaybePlaceholder<OpApp<E>>>>;

/// `OpAppArgs0'`: like [`OpAppArgs`] but possibly empty.
pub type OpAppArgs0<E = Expr> = Box<[NamedArg<MaybePlaceholder<OpApp<E>>>]>;

impl<E: HasRange> HasRange for OpApp<E> {
    fn range(&self) -> Range {
        match self {
            OpApp::Ordinary(e) => e.range(),
            OpApp::SyntaxBindingLambda(r, _) => r.clone(),
        }
    }
}

impl<E: KillRange> KillRange for OpApp<E> {
    fn kill_range(self) -> Self {
        match self {
            OpApp::SyntaxBindingLambda(_, b) => OpApp::SyntaxBindingLambda(
                Range::None,
                Box::new(SyntaxBindingLambda {
                    bindings: kill_list1(b.bindings),
                    body: b.body.kill_range(),
                }),
            ),
            OpApp::Ordinary(e) => OpApp::Ordinary(e.kill_range()),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Record assignments                                                         */
/* -------------------------------------------------------------------------- */

/// `x = e` inside a record expression or pattern.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldAssignment<A = Expr> {
    /// `_nameFieldA`.
    pub name: Name,
    /// `_exprFieldA`.
    pub expr: A,
}

/// A module part of a record expression, as in `record { x = a; M }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleAssignment {
    /// `_qnameModA`.
    pub qname: QName,
    /// `_exprModA`: the arguments the module is applied to.
    pub expr: Box<[Expr]>,
    /// `_importDirModA`.
    pub import_dir: ImportDirective,
}

/// One entry of a record expression.
///
/// Deviation: upstream this is `Either FieldAssignment ModuleAssignment`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecordAssignment {
    /// `Left`: a field assignment `x = e`.
    FieldAssignment(FieldAssignment),
    /// `Right`: a module part `M args`.
    ModuleAssignment(ModuleAssignment),
}

impl RecordAssignment {
    /// `maybeLeft`.
    pub fn field_assignment(self) -> Option<FieldAssignment> {
        match self {
            RecordAssignment::FieldAssignment(f) => Some(f),
            RecordAssignment::ModuleAssignment(_) => None,
        }
    }

    pub fn is_field_assignment(&self) -> bool {
        matches!(self, RecordAssignment::FieldAssignment(_))
    }
}

impl<A: HasRange> HasRange for FieldAssignment<A> {
    fn range(&self) -> Range {
        self.name.range().fuse(&self.expr.range())
    }
}

impl<A: KillRange> KillRange for FieldAssignment<A> {
    fn kill_range(self) -> Self {
        FieldAssignment {
            name: self.name.kill_range(),
            expr: self.expr.kill_range(),
        }
    }
}

impl HasRange for ModuleAssignment {
    fn range(&self) -> Range {
        range3(&self.qname, &self.expr[..], &self.import_dir)
    }
}

impl KillRange for ModuleAssignment {
    fn kill_range(self) -> Self {
        ModuleAssignment {
            qname: self.qname.kill_range(),
            expr: kill_slice(self.expr),
            import_dir: self.import_dir.kill_range(),
        }
    }
}

impl HasRange for RecordAssignment {
    fn range(&self) -> Range {
        match self {
            RecordAssignment::FieldAssignment(f) => f.range(),
            RecordAssignment::ModuleAssignment(m) => m.range(),
        }
    }
}

impl KillRange for RecordAssignment {
    fn kill_range(self) -> Self {
        match self {
            RecordAssignment::FieldAssignment(f) => {
                RecordAssignment::FieldAssignment(f.kill_range())
            }
            RecordAssignment::ModuleAssignment(m) => {
                RecordAssignment::ModuleAssignment(m.kill_range())
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Expressions                                                                */
/* -------------------------------------------------------------------------- */

/// Concrete expressions.  Represents exactly what the user wrote.
///
/// See the module documentation for the size discipline: every variant is a
/// `Range` plus at most one word, so `size_of::<Expr>() == 48`.
#[derive(Debug, PartialEq, Eq)]
pub enum Expr {
    /// `x`
    Ident(Box<QName>),
    /// `1` or `"foo"`
    Lit(Range, Box<Literal>),
    /// `?` or `{! ... !}`; the number is the interaction point's index.
    QuestionMark(Range, Option<Nat>),
    /// `_` or `_A_5`
    Underscore(Range, Option<Symbol>),
    /// A juxtaposition `e1 e2 .. en`, *before* the operator parser has run.
    RawApp(Range, Box<List2<Expr>>),
    /// `e e`, `e {e}` or `e {x = e}`
    App(Range, Box<App>),
    /// `e + e`, after the operator parser has run.
    OpApp(Range, Box<OpAppData>),
    /// `e | e1 | .. | en`
    WithApp(Range, Box<WithApp>),
    /// `{e}` or `{x = e}`
    HiddenArg(Range, Box<Named_<Expr>>),
    /// `{{e}}` or `{{x = e}}`
    InstanceArg(Range, Box<Named_<Expr>>),
    /// `\x {y} -> e` or `\(x : A) {y : B} -> e`
    Lam(Range, Box<Lam>),
    /// `\ ()`
    AbsurdLam(Range, Hiding),
    /// `\ { p11 .. p1a -> e1 ; .. ; pn1 .. pnz -> en }`
    ExtendedLam(Range, Box<ExtendedLam>),
    /// `e -> e` or `.e -> e`
    Fun(Range, Box<Fun>),
    /// `(xs : e) -> e` or `{xs : e} -> e`
    Pi(Telescope1, Box<Expr>),
    /// `record {x = a; y = b}`, or `record { x = a; M1; M2 }`.
    /// The [`KwRange`] is for the `record` keyword.
    Rec(KwRange, Box<Rec>),
    /// `record e {x = a; y = b}`.  The [`KwRange`] is for `record`.
    RecUpdate(KwRange, Box<RecUpdate>),
    /// `record where { open M using (x; y) ; z arg = arg + x }`.
    RecWhere(KwRange, Box<RecWhere>),
    /// `record e where { open M using (x); y = x + 1 }`.
    RecUpdateWhere(KwRange, Box<RecUpdateWhere>),
    /// `let Ds in e`; the body is missing when parsing do-notation `let`.
    Let(Range, Box<Let>),
    /// `(e)`
    Paren(Range, Box<Expr>),
    /// `(| e1 | e2 | .. | en |)` or `(|)`
    IdiomBrackets(Range, Box<IdiomBrackets>),
    /// `do x <- m1; m2`.  The [`KwRange`] is for the `do` keyword.
    DoBlock(KwRange, Box<DoBlock>),
    /// `()` or `{}`, only in patterns.
    Absurd(Range),
    /// `x@p`, only in patterns.
    As(Range, Box<As>),
    /// `.p`, only in patterns.  The [`KwRange`] is for the dot.
    Dot(KwRange, Box<Expr>),
    /// `..A`, used for parsing `..A -> B`.
    DoubleDot(KwRange, Box<Expr>),
    /// `quote`; should be applied to a name.
    Quote(Range),
    /// `quoteTerm`; should be applied to a term.
    QuoteTerm(Range),
    /// `@(tactic t)`, used to declare tactic arguments.
    Tactic(Range, Box<Expr>),
    /// `unquote`; should be applied to a term of type `Term`.
    Unquote(Range),
    /// Used to print irrelevant things.
    DontCare(Box<Expr>),
    /// `a = b`, used internally in the parser.
    Equal(Range, Box<Equal>),
    /// `...`, used internally to parse patterns.
    Ellipsis(Range),
    /// An identifier coming from abstract syntax, whose syntactic highlighting
    /// class is known precisely (used in printing).
    KnownIdent(Box<Aspects>, Box<QName>),
    /// An operator application coming from abstract syntax, whose syntactic
    /// highlighting class is known precisely (used in printing).
    KnownOpApp(Box<KnownOpAppData>),
    /// An expression bundled with highlighting information from abstract (or
    /// internal) syntax.
    Highlighted(Box<Aspects>, Box<Expr>),
    /// An expression whose free variables have been generalized over.
    Generalized(Box<Expr>),
}

/// Derived-equivalent `Clone`, run through
/// [`agda_utils::stack::ensure_sufficient_stack`]: the tree is as deep as the
/// user's source nests, and a derived `clone` would recurse on the stack.
impl Clone for Expr {
    fn clone(&self) -> Self {
        agda_utils::stack::ensure_sufficient_stack(|| match self {
            Self::Ident(x0) => Self::Ident(x0.clone()),
            Self::Lit(x0, x1) => Self::Lit(x0.clone(), x1.clone()),
            Self::QuestionMark(x0, x1) => Self::QuestionMark(x0.clone(), x1.clone()),
            Self::Underscore(x0, x1) => Self::Underscore(x0.clone(), x1.clone()),
            Self::RawApp(x0, x1) => Self::RawApp(x0.clone(), x1.clone()),
            Self::App(x0, x1) => Self::App(x0.clone(), x1.clone()),
            Self::OpApp(x0, x1) => Self::OpApp(x0.clone(), x1.clone()),
            Self::WithApp(x0, x1) => Self::WithApp(x0.clone(), x1.clone()),
            Self::HiddenArg(x0, x1) => Self::HiddenArg(x0.clone(), x1.clone()),
            Self::InstanceArg(x0, x1) => Self::InstanceArg(x0.clone(), x1.clone()),
            Self::Lam(x0, x1) => Self::Lam(x0.clone(), x1.clone()),
            Self::AbsurdLam(x0, x1) => Self::AbsurdLam(x0.clone(), x1.clone()),
            Self::ExtendedLam(x0, x1) => Self::ExtendedLam(x0.clone(), x1.clone()),
            Self::Fun(x0, x1) => Self::Fun(x0.clone(), x1.clone()),
            Self::Pi(x0, x1) => Self::Pi(x0.clone(), x1.clone()),
            Self::Rec(x0, x1) => Self::Rec(x0.clone(), x1.clone()),
            Self::RecUpdate(x0, x1) => Self::RecUpdate(x0.clone(), x1.clone()),
            Self::RecWhere(x0, x1) => Self::RecWhere(x0.clone(), x1.clone()),
            Self::RecUpdateWhere(x0, x1) => Self::RecUpdateWhere(x0.clone(), x1.clone()),
            Self::Let(x0, x1) => Self::Let(x0.clone(), x1.clone()),
            Self::Paren(x0, x1) => Self::Paren(x0.clone(), x1.clone()),
            Self::IdiomBrackets(x0, x1) => Self::IdiomBrackets(x0.clone(), x1.clone()),
            Self::DoBlock(x0, x1) => Self::DoBlock(x0.clone(), x1.clone()),
            Self::Absurd(x0) => Self::Absurd(x0.clone()),
            Self::As(x0, x1) => Self::As(x0.clone(), x1.clone()),
            Self::Dot(x0, x1) => Self::Dot(x0.clone(), x1.clone()),
            Self::DoubleDot(x0, x1) => Self::DoubleDot(x0.clone(), x1.clone()),
            Self::Quote(x0) => Self::Quote(x0.clone()),
            Self::QuoteTerm(x0) => Self::QuoteTerm(x0.clone()),
            Self::Tactic(x0, x1) => Self::Tactic(x0.clone(), x1.clone()),
            Self::Unquote(x0) => Self::Unquote(x0.clone()),
            Self::DontCare(x0) => Self::DontCare(x0.clone()),
            Self::Equal(x0, x1) => Self::Equal(x0.clone(), x1.clone()),
            Self::Ellipsis(x0) => Self::Ellipsis(x0.clone()),
            Self::KnownIdent(x0, x1) => Self::KnownIdent(x0.clone(), x1.clone()),
            Self::KnownOpApp(x0) => Self::KnownOpApp(x0.clone()),
            Self::Highlighted(x0, x1) => Self::Highlighted(x0.clone(), x1.clone()),
            Self::Generalized(x0) => Self::Generalized(x0.clone()),
        })
    }
}

/// Payload of [`Expr::App`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct App {
    pub fun: Expr,
    pub arg: NamedArg<Expr>,
}

/// Payload of [`Expr::OpApp`].
///
/// `name` is possibly ambiguous, but it must correspond to one of the names in
/// `names`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpAppData {
    pub name: QName,
    pub names: Set1<a::Name>,
    pub args: OpAppArgs,
}

/// Payload of [`Expr::KnownOpApp`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KnownOpAppData {
    pub aspects: Aspects,
    pub range: Range,
    pub name: QName,
    pub names: Set1<a::Name>,
    pub args: OpAppArgs,
}

/// Payload of [`Expr::WithApp`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WithApp {
    pub head: Expr,
    /// The `| e` alternatives; at least one.
    pub alternatives: List1<Expr>,
}

/// Payload of [`Expr::Lam`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lam {
    pub bindings: List1<LamBinding>,
    pub body: Expr,
}

/// Payload of [`Expr::ExtendedLam`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtendedLam {
    pub erased: Erased,
    pub clauses: List1<LamClause>,
}

/// Payload of [`Expr::Fun`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fun {
    pub domain: Arg<Expr>,
    pub codomain: Expr,
}

/// Payload of [`Expr::Rec`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rec {
    /// Range of the whole expression, `record` keyword included.
    pub range: Range,
    pub assignments: Box<[RecordAssignment]>,
}

/// Payload of [`Expr::RecUpdate`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecUpdate {
    pub range: Range,
    pub expr: Expr,
    pub fields: Box<[FieldAssignment]>,
}

/// Payload of [`Expr::RecWhere`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecWhere {
    pub range: Range,
    pub decls: Box<[Declaration]>,
}

/// Payload of [`Expr::RecUpdateWhere`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecUpdateWhere {
    pub range: Range,
    pub expr: Expr,
    pub decls: Box<[Declaration]>,
}

/// Payload of [`Expr::Let`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Let {
    pub decls: List1<Declaration>,
    /// Missing when parsing a do-notation `let`.
    pub body: Option<Expr>,
}

/// Payload of [`Expr::IdiomBrackets`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IdiomBrackets {
    pub name: Option<QName>,
    pub exprs: Box<[Expr]>,
}

/// Payload of [`Expr::DoBlock`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DoBlock {
    pub name: Option<QName>,
    pub stmts: List1<DoStmt>,
}

/// Payload of [`Expr::As`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct As {
    pub name: Name,
    pub expr: Expr,
}

/// Payload of [`Expr::Equal`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Equal {
    pub lhs: Expr,
    pub rhs: Expr,
}

impl HasRange for Expr {
    fn range(&self) -> Range {
        use Expr::*;
        match self {
            Ident(x) => x.range(),
            Lit(r, _)
            | QuestionMark(r, _)
            | Underscore(r, _)
            | RawApp(r, _)
            | App(r, _)
            | OpApp(r, _)
            | WithApp(r, _)
            | HiddenArg(r, _)
            | InstanceArg(r, _)
            | Lam(r, _)
            | AbsurdLam(r, _)
            | ExtendedLam(r, _)
            | Fun(r, _)
            | Let(r, _)
            | Paren(r, _)
            | IdiomBrackets(r, _)
            | Absurd(r)
            | As(r, _)
            | Quote(r)
            | QuoteTerm(r)
            | Unquote(r)
            | Tactic(r, _)
            | Equal(r, _)
            | Ellipsis(r) => r.clone(),
            Pi(tel, e) => tel.range().fuse(&e.range()),
            Rec(_, b) => b.range.clone(),
            RecUpdate(_, b) => b.range.clone(),
            RecWhere(_, b) => b.range.clone(),
            RecUpdateWhere(_, b) => b.range.clone(),
            DoBlock(kwr, b) => range3(kwr, &b.name, b.stmts.as_slice()),
            Dot(kwr, e) => kwr.range().fuse(&e.range()),
            DoubleDot(kwr, e) => kwr.range().fuse(&e.range()),
            DontCare(_) => Range::None,
            Generalized(e) => e.range(),
            KnownIdent(_, q) => q.range(),
            KnownOpApp(b) => b.range.clone(),
            Highlighted(_, e) => e.range(),
        }
    }
}

impl KillRange for Expr {
    fn kill_range(self) -> Self {
        use Expr::*;
        match self {
            Ident(q) => Ident(q.kill_range()),
            Lit(_, l) => Lit(Range::None, l.kill_range()),
            QuestionMark(_, n) => QuestionMark(Range::None, n),
            Underscore(_, n) => Underscore(Range::None, n),
            RawApp(_, es) => RawApp(Range::None, Box::new(kill_list2(*es))),
            App(_, b) => App(
                Range::None,
                Box::new(self::App {
                    fun: b.fun.kill_range(),
                    arg: b.arg.kill_range(),
                }),
            ),
            OpApp(_, b) => OpApp(
                Range::None,
                Box::new(OpAppData {
                    name: b.name.kill_range(),
                    names: kill_list1(b.names),
                    args: kill_list1(b.args),
                }),
            ),
            WithApp(_, b) => WithApp(
                Range::None,
                Box::new(self::WithApp {
                    head: b.head.kill_range(),
                    alternatives: kill_list1(b.alternatives),
                }),
            ),
            HiddenArg(_, n) => HiddenArg(Range::None, n.kill_range()),
            InstanceArg(_, n) => InstanceArg(Range::None, n.kill_range()),
            Lam(_, b) => Lam(
                Range::None,
                Box::new(self::Lam {
                    bindings: kill_list1(b.bindings),
                    body: b.body.kill_range(),
                }),
            ),
            AbsurdLam(_, h) => AbsurdLam(Range::None, h),
            ExtendedLam(_, b) => ExtendedLam(
                Range::None,
                Box::new(self::ExtendedLam {
                    erased: b.erased.kill_range(),
                    clauses: kill_list1(b.clauses),
                }),
            ),
            Fun(_, b) => Fun(
                Range::None,
                Box::new(self::Fun {
                    domain: b.domain.kill_range(),
                    codomain: b.codomain.kill_range(),
                }),
            ),
            Pi(tel, e) => Pi(kill_list1(tel), e.kill_range()),
            Rec(kwr, b) => Rec(
                kwr.kill_range(),
                Box::new(self::Rec {
                    range: Range::None,
                    assignments: kill_slice(b.assignments),
                }),
            ),
            RecUpdate(kwr, b) => RecUpdate(
                kwr.kill_range(),
                Box::new(self::RecUpdate {
                    range: Range::None,
                    expr: b.expr.kill_range(),
                    fields: kill_slice(b.fields),
                }),
            ),
            RecWhere(kwr, b) => RecWhere(
                kwr.kill_range(),
                Box::new(self::RecWhere {
                    range: Range::None,
                    decls: kill_slice(b.decls),
                }),
            ),
            RecUpdateWhere(kwr, b) => RecUpdateWhere(
                kwr.kill_range(),
                Box::new(self::RecUpdateWhere {
                    range: Range::None,
                    expr: b.expr.kill_range(),
                    decls: kill_slice(b.decls),
                }),
            ),
            Let(_, b) => Let(
                Range::None,
                Box::new(self::Let {
                    decls: kill_list1(b.decls),
                    body: b.body.kill_range(),
                }),
            ),
            Paren(_, e) => Paren(Range::None, e.kill_range()),
            IdiomBrackets(_, b) => IdiomBrackets(
                Range::None,
                Box::new(self::IdiomBrackets {
                    name: b.name.kill_range(),
                    exprs: kill_slice(b.exprs),
                }),
            ),
            DoBlock(kwr, b) => DoBlock(
                kwr.kill_range(),
                Box::new(self::DoBlock {
                    name: b.name.kill_range(),
                    stmts: kill_list1(b.stmts),
                }),
            ),
            Absurd(_) => Absurd(Range::None),
            As(_, b) => As(
                Range::None,
                Box::new(self::As {
                    name: b.name.kill_range(),
                    expr: b.expr.kill_range(),
                }),
            ),
            Dot(kwr, e) => Dot(kwr.kill_range(), e.kill_range()),
            DoubleDot(kwr, e) => DoubleDot(kwr.kill_range(), e.kill_range()),
            Quote(_) => Quote(Range::None),
            QuoteTerm(_) => QuoteTerm(Range::None),
            Unquote(_) => Unquote(Range::None),
            Tactic(_, e) => Tactic(Range::None, e.kill_range()),
            DontCare(e) => DontCare(e.kill_range()),
            // As upstream: the sub-expressions are *not* killed here.
            Equal(_, b) => Equal(Range::None, b),
            Ellipsis(_) => Ellipsis(Range::None),
            Generalized(e) => Generalized(e.kill_range()),
            KnownIdent(a, q) => KnownIdent(a, q.kill_range()),
            KnownOpApp(b) => KnownOpApp(Box::new(KnownOpAppData {
                aspects: b.aspects,
                range: Range::None,
                name: b.name.kill_range(),
                names: kill_list1(b.names),
                args: kill_list1(b.args),
            })),
            Highlighted(a, e) => Highlighted(a, e.kill_range()),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Patterns                                                                   */
/* -------------------------------------------------------------------------- */

/// Concrete patterns.
///
/// Same size discipline as [`Expr`]: `size_of::<Pattern>() == 48`.
#[derive(Debug, PartialEq, Eq)]
pub enum Pattern {
    /// `c` or `x`.
    ///
    /// If the flag is `false` then the [`QName`] must *not* refer to a
    /// constructor or a pattern synonym.  `false` is used when a hidden
    /// argument pun is expanded.
    IdentP(bool, Box<QName>),
    /// `quote`
    QuoteP(Range),
    /// `p p'` or `p {x = p'}`
    AppP(Box<AppP>),
    /// `p1 .. pn`, before the operator parser has run.
    RawAppP(Range, Box<List2<Pattern>>),
    /// `p => p'` for the operator `_=>_`.
    OpAppP(Range, Box<OpAppP>),
    /// `{p}` or `{x = p}`
    HiddenP(Range, Box<Named_<Pattern>>),
    /// `{{p}}` or `{{x = p}}`
    InstanceP(Range, Box<Named_<Pattern>>),
    /// `(p)`
    ParenP(Range, Box<Pattern>),
    /// `_`
    WildP(Range),
    /// `()`
    AbsurdP(Range),
    /// `x@p`
    AsP(Range, Box<AsP>),
    /// `.e`.  The [`KwRange`] is for the dot; the payload's range covers the
    /// whole thing, dot included.
    DotP(KwRange, Box<DotP>),
    /// `0`, `1`, ...
    LitP(Range, Box<Literal>),
    /// `record {x = p; y = q}`.  The [`KwRange`] is for the `record` keyword.
    RecP(KwRange, Box<RecP>),
    /// `i = i1`, a cubical face lattice generator.
    EqualP(Range, Box<List1<(Expr, Expr)>>),
    /// `...`, only as the left-most pattern.  The payload is `None` before the
    /// ellipsis is expanded and `Some(p)` afterwards.
    EllipsisP(Range, Option<Box<Pattern>>),
    /// `| p`, for with-patterns.
    WithP(Range, Box<Pattern>),
}

/// Derived-equivalent `Clone`, run through
/// [`agda_utils::stack::ensure_sufficient_stack`]: the tree is as deep as the
/// user's source nests, and a derived `clone` would recurse on the stack.
impl Clone for Pattern {
    fn clone(&self) -> Self {
        agda_utils::stack::ensure_sufficient_stack(|| match self {
            Self::IdentP(x0, x1) => Self::IdentP(x0.clone(), x1.clone()),
            Self::QuoteP(x0) => Self::QuoteP(x0.clone()),
            Self::AppP(x0) => Self::AppP(x0.clone()),
            Self::RawAppP(x0, x1) => Self::RawAppP(x0.clone(), x1.clone()),
            Self::OpAppP(x0, x1) => Self::OpAppP(x0.clone(), x1.clone()),
            Self::HiddenP(x0, x1) => Self::HiddenP(x0.clone(), x1.clone()),
            Self::InstanceP(x0, x1) => Self::InstanceP(x0.clone(), x1.clone()),
            Self::ParenP(x0, x1) => Self::ParenP(x0.clone(), x1.clone()),
            Self::WildP(x0) => Self::WildP(x0.clone()),
            Self::AbsurdP(x0) => Self::AbsurdP(x0.clone()),
            Self::AsP(x0, x1) => Self::AsP(x0.clone(), x1.clone()),
            Self::DotP(x0, x1) => Self::DotP(x0.clone(), x1.clone()),
            Self::LitP(x0, x1) => Self::LitP(x0.clone(), x1.clone()),
            Self::RecP(x0, x1) => Self::RecP(x0.clone(), x1.clone()),
            Self::EqualP(x0, x1) => Self::EqualP(x0.clone(), x1.clone()),
            Self::EllipsisP(x0, x1) => Self::EllipsisP(x0.clone(), x1.clone()),
            Self::WithP(x0, x1) => Self::WithP(x0.clone(), x1.clone()),
        })
    }
}

/// Payload of [`Pattern::AppP`].  Carries no range of its own: upstream
/// computes it by fusing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AppP {
    pub fun: Pattern,
    pub arg: NamedArg<Pattern>,
}

/// Payload of [`Pattern::OpAppP`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpAppP {
    /// Possibly ambiguous, but it must correspond to one of `names`.
    pub name: QName,
    pub names: Set1<a::Name>,
    pub args: List1<NamedArg<Pattern>>,
}

/// Payload of [`Pattern::AsP`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AsP {
    pub name: Name,
    pub pattern: Pattern,
}

/// `IsProjectionPattern`: could this `.e` be a *postfix projection* rather
/// than a dot pattern?
///
/// Agda issue #3130.  `f .p = e` and `f .p = e` are the same tokens whether
/// `p` is a field or not, so the scope checker decides: `.x` is read as a
/// postfix projection exactly when `x` is an `Ident` that resolves to a field
/// name **and** the dot was written directly in front of it.  Writing
/// `.(p)`, `.{p}` or `.⦃ p ⦄` is a way of saying "I mean the dot pattern",
/// and this flag is how `exprToPattern` records which was written.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IsProjectionPattern {
    /// `CouldBeProjectionPattern`.
    CouldBeProjectionPattern,
    /// `CannotBeProjectionPattern`.
    CannotBeProjectionPattern,
}

/// Payload of [`Pattern::DotP`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DotP {
    /// Range of the whole pattern, dot included.
    pub range: Range,
    /// Upstream's second field of `C.DotP`.  Read by
    /// `concrete_to_abstract`'s pattern translation, which is the only
    /// consumer upstream has too.
    pub proj: IsProjectionPattern,
    pub expr: Expr,
}

/// Payload of [`Pattern::RecP`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecP {
    /// Range of the whole pattern, `record` keyword included.
    pub range: Range,
    pub fields: Box<[FieldAssignment<Pattern>]>,
}

impl HasRange for Pattern {
    fn range(&self) -> Range {
        use Pattern::*;
        match self {
            IdentP(_, x) => x.range(),
            AppP(b) => b.fun.range().fuse(&b.arg.range()),
            OpAppP(r, _)
            | RawAppP(r, _)
            | ParenP(r, _)
            | WildP(r)
            | AsP(r, _)
            | AbsurdP(r)
            | LitP(r, _)
            | QuoteP(r)
            | HiddenP(r, _)
            | InstanceP(r, _)
            | EqualP(r, _)
            | EllipsisP(r, _)
            | WithP(r, _) => r.clone(),
            DotP(_, b) => b.range.clone(),
            RecP(_, b) => b.range.clone(),
        }
    }
}

impl SetRange for Pattern {
    fn set_range(self, r: Range) -> Self {
        use Pattern::*;
        match self {
            IdentP(c, x) => IdentP(c, Box::new(x.set_range(r))),
            AppP(b) => AppP(Box::new(self::AppP {
                fun: b.fun.set_range(r.clone()),
                arg: b.arg.set_range(r),
            })),
            OpAppP(_, b) => OpAppP(r, b),
            RawAppP(_, ps) => RawAppP(r, ps),
            ParenP(_, p) => ParenP(r, p),
            WildP(_) => WildP(r),
            AsP(_, b) => AsP(
                r.clone(),
                Box::new(self::AsP {
                    name: b.name.set_range(r),
                    pattern: b.pattern,
                }),
            ),
            AbsurdP(_) => AbsurdP(r),
            LitP(_, l) => LitP(r, l),
            QuoteP(_) => QuoteP(r),
            HiddenP(_, p) => HiddenP(r, p),
            InstanceP(_, p) => InstanceP(r, p),
            DotP(_, b) => DotP(
                KwRange::default(),
                Box::new(self::DotP {
                    range: r,
                    proj: b.proj,
                    expr: b.expr,
                }),
            ),
            RecP(_, b) => RecP(
                KwRange::default(),
                Box::new(self::RecP {
                    range: r,
                    fields: b.fields,
                }),
            ),
            EqualP(_, es) => EqualP(r, es),
            EllipsisP(_, mp) => EllipsisP(r, mp),
            WithP(_, p) => WithP(r, p),
        }
    }
}

impl KillRange for Pattern {
    fn kill_range(self) -> Self {
        use Pattern::*;
        match self {
            IdentP(c, q) => IdentP(c, q.kill_range()),
            AppP(b) => AppP(Box::new(self::AppP {
                fun: b.fun.kill_range(),
                arg: b.arg.kill_range(),
            })),
            RawAppP(_, ps) => RawAppP(Range::None, Box::new(kill_list2(*ps))),
            OpAppP(_, b) => OpAppP(
                Range::None,
                Box::new(self::OpAppP {
                    name: b.name.kill_range(),
                    names: kill_list1(b.names),
                    args: kill_list1(b.args),
                }),
            ),
            HiddenP(_, n) => HiddenP(Range::None, n.kill_range()),
            InstanceP(_, n) => InstanceP(Range::None, n.kill_range()),
            ParenP(_, p) => ParenP(Range::None, p.kill_range()),
            WildP(_) => WildP(Range::None),
            AbsurdP(_) => AbsurdP(Range::None),
            AsP(_, b) => AsP(
                Range::None,
                Box::new(self::AsP {
                    name: b.name.kill_range(),
                    pattern: b.pattern.kill_range(),
                }),
            ),
            DotP(kwr, b) => DotP(
                kwr.kill_range(),
                Box::new(self::DotP {
                    range: Range::None,
                    proj: b.proj,
                    expr: b.expr.kill_range(),
                }),
            ),
            LitP(_, l) => LitP(Range::None, l.kill_range()),
            QuoteP(_) => QuoteP(Range::None),
            RecP(kwr, b) => RecP(
                kwr.kill_range(),
                Box::new(self::RecP {
                    range: Range::None,
                    fields: kill_slice(b.fields),
                }),
            ),
            EqualP(_, es) => EqualP(
                Range::None,
                Box::new(es.map(|(a, b)| (a.kill_range(), b.kill_range()))),
            ),
            EllipsisP(_, mp) => EllipsisP(Range::None, mp.kill_range()),
            WithP(_, p) => WithP(Range::None, p.kill_range()),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Do-notation                                                                */
/* -------------------------------------------------------------------------- */

/// A statement of a `do` block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DoStmt {
    /// `p <- e where cs`
    DoBind(Range, Box<DoBind>),
    /// `e`
    DoThen(Expr),
    /// `let ds`
    DoLet(Range, List1<Declaration>),
}

/// Payload of [`DoStmt::DoBind`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DoBind {
    pub pattern: Pattern,
    pub expr: Expr,
    pub clauses: Box<[LamClause]>,
}

impl HasRange for DoStmt {
    fn range(&self) -> Range {
        match self {
            DoStmt::DoBind(r, _) | DoStmt::DoLet(r, _) => r.clone(),
            DoStmt::DoThen(e) => e.range(),
        }
    }
}

impl KillRange for DoStmt {
    fn kill_range(self) -> Self {
        match self {
            DoStmt::DoBind(r, b) => DoStmt::DoBind(
                r.kill_range(),
                Box::new(DoBind {
                    pattern: b.pattern.kill_range(),
                    expr: b.expr.kill_range(),
                    clauses: kill_slice(b.clauses),
                }),
            ),
            DoStmt::DoThen(e) => DoStmt::DoThen(e.kill_range()),
            DoStmt::DoLet(r, ds) => DoStmt::DoLet(r.kill_range(), kill_list1(ds)),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Bindings                                                                   */
/* -------------------------------------------------------------------------- */

/// A binder `x@p`; the pattern is optional.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binder<A = BoundName> {
    pub pattern: Option<Box<Pattern>>,
    pub name_origin: BinderNameOrigin,
    pub name: A,
}

impl<A> Binder<A> {
    /// `mkBinder`.
    pub fn new(name: A) -> Self {
        Binder {
            pattern: None,
            name_origin: BinderNameOrigin::UserBinderName,
            name,
        }
    }
}

impl Binder<BoundName> {
    /// `mkBinder_`.
    pub fn from_name(x: Name) -> Self {
        Binder::new(BoundName::from_name(x))
    }
}

impl<A: HasRange> HasRange for Binder<A> {
    fn range(&self) -> Range {
        self.pattern.range().fuse(&self.name.range())
    }
}

impl<A: KillRange> KillRange for Binder<A> {
    fn kill_range(self) -> Self {
        Binder {
            pattern: self.pattern.kill_range(),
            name_origin: self.name_origin,
            name: self.name.kill_range(),
        }
    }
}

/// A bound name together with the attributes attached to its binding site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundName {
    pub name: Name,
    /// `bnameFixity`.
    pub fixity: Fixity_,
    /// `bnameTactic`: from an `@tactic` attribute.
    pub tactic: TacticAttribute,
    /// `bnameIsFinite`: `@finite` cannot be parsed, it comes from the builtin
    /// `Partial` only.
    pub is_finite: bool,
}

impl BoundName {
    /// `mkBoundName`.
    pub fn new(name: Name, fixity: Fixity_) -> Self {
        BoundName {
            name,
            fixity,
            tactic: TacticAttribute::default(),
            is_finite: false,
        }
    }

    /// `mkBoundName_`: no fixity declared.
    pub fn from_name(name: Name) -> Self {
        BoundName::new(name, Fixity_::NONE)
    }
}

impl HasRange for BoundName {
    fn range(&self) -> Range {
        self.name.range()
    }
}

impl KillRange for BoundName {
    fn kill_range(self) -> Self {
        BoundName {
            name: self.name.kill_range(),
            fixity: self.fixity.kill_range(),
            tactic: self.tactic.kill_range(),
            is_finite: self.is_finite,
        }
    }
}

/// The `@tactic e` attribute of a binding, if any.
///
/// Deviation: the `Ranged<A>` is boxed.  Upstream this newtype sits inside
/// every [`BoundName`], and `Ranged<Expr>` is 80 bytes there; boxing keeps a
/// tactic-free binding — the overwhelmingly common case — at one null word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TacticAttribute<A = Expr>(pub Option<Box<Ranged<A>>>);

impl<A> TacticAttribute<A> {
    /// `theTacticAttribute`.
    pub fn the_tactic_attribute(&self) -> Option<&Ranged<A>> {
        self.0.as_deref()
    }

    /// `null`.
    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }
}

impl<A> Default for TacticAttribute<A> {
    /// `empty`.
    fn default() -> Self {
        TacticAttribute(None)
    }
}

impl<A: HasRange> HasRange for TacticAttribute<A> {
    fn range(&self) -> Range {
        self.0.as_ref().map_or(Range::None, |r| r.range())
    }
}

impl<A: KillRange> KillRange for TacticAttribute<A> {
    fn kill_range(self) -> Self {
        TacticAttribute(self.0.kill_range())
    }
}

/// A lambda binding is either untyped (domain free) or typed.
///
/// Deviation: both payloads are boxed.  `NamedArg<Binder>` alone is well over a
/// hundred bytes, and telescopes are stored in `Box<[LamBinding]>`, so the
/// unboxed enum would dominate the size of every parameter list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LamBinding<A = TypedBinding> {
    /// `x`, `{x}`, `.x`, `.{x}`, `{.x}`, `x@p` or `(p)`.
    DomainFree(Box<NamedArg<Binder>>),
    /// `(xs : e)` or `{xs : e}`.
    DomainFull(Box<A>),
}

impl<A: HasRange> HasRange for LamBinding<A> {
    fn range(&self) -> Range {
        match self {
            LamBinding::DomainFree(x) => x.range(),
            LamBinding::DomainFull(b) => b.range(),
        }
    }
}

impl<A: KillRange> KillRange for LamBinding<A> {
    fn kill_range(self) -> Self {
        match self {
            LamBinding::DomainFree(b) => LamBinding::DomainFree(b.kill_range()),
            LamBinding::DomainFull(t) => LamBinding::DomainFull(t.kill_range()),
        }
    }
}

impl LensHiding for LamBinding {
    fn get_hiding(&self) -> Hiding {
        match self {
            LamBinding::DomainFree(x) => x.get_hiding(),
            LamBinding::DomainFull(a) => a.get_hiding(),
        }
    }

    fn map_hiding(&mut self, f: impl FnOnce(Hiding) -> Hiding) {
        match self {
            LamBinding::DomainFree(x) => x.map_hiding(f),
            LamBinding::DomainFull(a) => a.map_hiding(f),
        }
    }
}

/// A typed binding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypedBinding<E = Expr> {
    /// `(x1@p1 ... xn@pn : A)`.
    TBind(Range, Box<TBind<E>>),
    /// A let binding `(let Ds)` or `(open M args)`.
    TLet(Range, List1<Declaration>),
}

/// Payload of [`TypedBinding::TBind`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TBind<E = Expr> {
    pub binders: List1<NamedArg<Binder>>,
    pub ty: E,
}

impl<E> TypedBinding<E> {
    /// `mkTLet`: a `let` binding, unless there is nothing to bind.
    pub fn let_(r: Range, ds: Vec<Declaration>) -> Option<TypedBinding<E>> {
        List1::from_vec(ds).map(|ds| TypedBinding::TLet(r, ds))
    }
}

impl<E> HasRange for TypedBinding<E> {
    fn range(&self) -> Range {
        match self {
            TypedBinding::TBind(r, _) | TypedBinding::TLet(r, _) => r.clone(),
        }
    }
}

impl<E> SetRange for TypedBinding<E> {
    fn set_range(self, r: Range) -> Self {
        match self {
            TypedBinding::TBind(_, b) => TypedBinding::TBind(r, b),
            TypedBinding::TLet(_, ds) => TypedBinding::TLet(r, ds),
        }
    }
}

impl<E: KillRange> KillRange for TypedBinding<E> {
    fn kill_range(self) -> Self {
        match self {
            TypedBinding::TBind(_, b) => TypedBinding::TBind(
                Range::None,
                Box::new(TBind {
                    binders: kill_list1(b.binders),
                    ty: b.ty.kill_range(),
                }),
            ),
            TypedBinding::TLet(r, ds) => TypedBinding::TLet(r.kill_range(), kill_list1(ds)),
        }
    }
}

impl LensHiding for TypedBinding {
    /// Slightly dubious, as upstream: the hiding of the first binder.
    fn get_hiding(&self) -> Hiding {
        match self {
            TypedBinding::TBind(_, b) => b.binders.head().get_hiding(),
            TypedBinding::TLet(..) => Hiding::NotHidden,
        }
    }

    /// Deviation: upstream maps the function over each binder separately, but
    /// the trait here hands us an `FnOnce`.  All binders of one `TBind` sit
    /// inside the same pair of brackets and therefore share their hiding —
    /// which is exactly why `get_hiding` may look at the first one — so
    /// applying the function once and storing the result in every binder is
    /// the same thing on well-formed input.
    fn map_hiding(&mut self, f: impl FnOnce(Hiding) -> Hiding) {
        if let TypedBinding::TBind(_, b) = self {
            let h = f(b.binders.head().get_hiding());
            for x in b.binders.iter_mut() {
                x.set_hiding(h);
            }
        }
    }
}

impl LensRelevance for TypedBinding {
    /// Slightly dubious, as upstream: the relevance of the first binder.
    fn get_relevance(&self) -> Relevance {
        match self {
            TypedBinding::TBind(_, b) => b.binders.head().get_relevance(),
            TypedBinding::TLet(..) => Relevance::Relevant(OriginRelevant::ORelInferred),
        }
    }

    /// See [`LensHiding::map_hiding`] for why one application suffices.
    fn map_relevance(&mut self, f: impl FnOnce(Relevance) -> Relevance) {
        if let TypedBinding::TBind(_, b) = self {
            let rel = f(b.binders.head().get_relevance());
            for x in b.binders.iter_mut() {
                x.set_relevance(rel.clone());
            }
        }
    }
}

/// A telescope: a sequence of typed bindings, each in scope in the later types.
pub type Telescope = Box<[TypedBinding]>;
/// A non-empty telescope.
pub type Telescope1 = List1<TypedBinding>;
/// Parameters are sequences of typed or untyped bindings.
pub type Parameters = Box<[LamBinding]>;
/// Parameters supplied to `data` and `record` *definitions* (as opposed to
/// their signatures) are stripped of their type information.  They also cannot
/// contain `let` or pattern bindings or tactic attributes.
pub type DefParameters = Box<[WithHiding<Named_<Name>>]>;

/// `parametersToDefParameters`: drop type annotations and modalities.
///
/// Also drops let, patterns, fixity and tactics.
///
/// # `let` among the parameters
///
/// Upstream this case is `__IMPOSSIBLE__`:
///
/// ```haskell
/// parametersToDefParameters = concatMap \case
///     DomainFree x              -> [strip x]
///     DomainFull (TBind _ xs _) -> map strip $ List1.toList xs
///     DomainFull TLet{}         -> __IMPOSSIBLE__
/// ```
///
/// It never fires there because Haskell is lazy: the two call sites in
/// `Agda.Syntax.Concrete.Definitions` build `Just (parametersToDefParameters
/// tel, cs)` as a thunk, and on the inputs that can carry a parameter `let`
/// — `data D (let B = A) : … where …`, `Fail/TelescopingLet*.agda` — scope
/// checking rejects the *signature* with `IllegalLetInTelescope` before
/// anything forces it.
///
/// We are strict, so we must do something.  Dropping the binding is what
/// `niceDefParameters` (the sibling that *is* reachable, for a bare `data D
/// …` definition) does with the very same input, and it leaves the diagnosis
/// to the scope checker, which is where upstream diagnoses it.  Our scope
/// checker now does raise this, as `ScopeError::IllegalLetInTelescope`
/// (upstream `ensureNoLetStms`, which had never been ported), so the
/// diagnosis lands where upstream puts it rather than aborting here.
pub fn parameters_to_def_parameters(ps: Parameters) -> DefParameters {
    fn strip(x: NamedArg<Binder>) -> WithHiding<Named_<Name>> {
        un_arg_keep_hiding(x).map(|n| n.map(|b| b.name.name))
    }
    let mut out = Vec::new();
    for p in ps.into_vec() {
        match p {
            LamBinding::DomainFree(x) => out.push(strip(*x)),
            LamBinding::DomainFull(t) => match *t {
                TypedBinding::TBind(_, b) => out.extend(b.binders.into_vec().into_iter().map(strip)),
                // See the note on this function: upstream's
                // `__IMPOSSIBLE__` is never forced, and dropping is what its
                // reachable sibling `niceDefParameters` does.
                TypedBinding::TLet(..) => {}
            },
        }
    }
    out.into_boxed_slice()
}

/// `defParametersToParameters`.
pub fn def_parameters_to_parameters(ps: DefParameters) -> Parameters {
    ps.into_vec()
        .into_iter()
        .map(|wh| {
            let WithHiding { hiding, thing } = wh;
            let mut arg = default_arg(thing.map(Binder::from_name));
            arg.set_hiding(hiding);
            LamBinding::DomainFree(Box::new(arg))
        })
        .collect()
}

/// `parametersToTelescope`: manufacture an underscore type for any parameter
/// that has no annotation.
pub fn parameters_to_telescope(r: Range, ps: Parameters) -> Telescope {
    ps.into_vec()
        .into_iter()
        .map(|p| match p {
            LamBinding::DomainFull(t) => *t,
            LamBinding::DomainFree(nm) => TypedBinding::TBind(
                r.clone(),
                Box::new(TBind {
                    binders: List1::singleton(*nm),
                    ty: Expr::Underscore(r.clone(), None),
                }),
            ),
        })
        .collect()
}

/* -------------------------------------------------------------------------- */
/* Smart constructors                                                         */
/* -------------------------------------------------------------------------- */

impl Expr {
    /// `makePi`: a dependent function type, unless the telescope is empty.
    pub fn make_pi(tel: Telescope, e: Expr) -> Expr {
        match List1::from_vec(tel.into_vec()) {
            None => e,
            Some(tel) => Expr::Pi(tel, Box::new(e)),
        }
    }

    /// `mkLam`: a lambda, unless there is nothing to bind.
    pub fn make_lam(r: Range, bs: Vec<LamBinding>, e: Expr) -> Expr {
        match List1::from_vec(bs) {
            None => e,
            Some(bindings) => Expr::Lam(r, Box::new(Lam { bindings, body: e })),
        }
    }

    /// `mkLet`: a `let`, unless there is nothing to bind.
    pub fn make_let(r: Range, ds: Vec<Declaration>, e: Expr) -> Expr {
        match List1::from_vec(ds) {
            None => e,
            Some(decls) => Expr::Let(
                r,
                Box::new(Let {
                    decls,
                    body: Some(e),
                }),
            ),
        }
    }
}

/// `rawApp`: a juxtaposition, collapsing to the single element when there is
/// only one.
pub fn raw_app(es: List1<Expr>) -> Expr {
    let r = es.as_slice().range();
    let mut v = es.into_vec();
    if v.len() == 1 {
        v.pop().expect("non-empty")
    } else {
        Expr::RawApp(r, Box::new(List2::from_vec(v).expect("at least two")))
    }
}

/// `rawAppP`: as [`raw_app`], for patterns.
pub fn raw_app_p(ps: List1<Pattern>) -> Pattern {
    let r = ps.as_slice().range();
    let mut v = ps.into_vec();
    if v.len() == 1 {
        v.pop().expect("non-empty")
    } else {
        Pattern::RawAppP(r, Box::new(List2::from_vec(v).expect("at least two")))
    }
}

/* -------------------------------------------------------------------------- */
/* Left-hand sides                                                            */
/* -------------------------------------------------------------------------- */

/// Left-hand sides can be written in infix style, e.g.
///
/// ```text
/// n + suc m = suc (n + m)
/// (f ∘ g) x = f (g x)
/// ```
///
/// Fixity information tells us which name is actually being defined.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LHS {
    /// e.g. `f ps | wps`.
    pub original_pattern: Pattern,
    /// `(rewrite e | with p <- e in eq)` (many).
    pub rewrite_eqn: Box<[RewriteEqn]>,
    /// `with e1 in eq | {e2} | ...` (many).
    pub with_expr: Box<[WithExpr]>,
}

/// `RewriteEqn` specialised to concrete syntax.
pub type RewriteEqn = common::RewriteEqn<(), Name, Pattern, Expr>;
/// A `with` expression, possibly named (`with e in eq`).
pub type WithExpr = Named<Name, Arg<Expr>>;

impl HasRange for LHS {
    fn range(&self) -> Range {
        range3(&self.original_pattern, &self.rewrite_eqn[..], &self.with_expr[..])
    }
}

impl KillRange for LHS {
    fn kill_range(self) -> Self {
        LHS {
            original_pattern: self.original_pattern.kill_range(),
            rewrite_eqn: kill_slice(self.rewrite_eqn),
            with_expr: kill_slice(self.with_expr),
        }
    }
}

/// Processed (operator-parsed) intermediate form of the core `f ps` of an
/// [`LHS`].
///
/// Deviation: each variant's payload is boxed.  That both breaks the
/// `LHSCore -> NamedArg<LHSCore>` cycle without an extra indirection inside
/// `NamedArg` and keeps the enum at one word.  The `pats` fields stay `Vec`,
/// not `Box<[_]>`, because [`pattern::lhs_core_add_spine`] appends to them while the
/// operator parser is still running.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LHSCore {
    LHSHead(Box<LHSHead>),
    LHSProj(Box<LHSProj>),
    LHSWith(Box<LHSWith>),
    /// A pattern expanded from an ellipsis `...`, and the range of the `...`.
    LHSEllipsis(Range, Box<LHSCore>),
}

/// `f ps`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LHSHead {
    /// `f`
    pub def_name: QName,
    /// `ps`
    pub pats: Vec<NamedArg<Pattern>>,
}

/// A copattern: a record projection applied to a left-hand side.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LHSProj {
    /// The record projection.
    pub destructor: QName,
    /// Patterns for record indices (currently none).
    pub pats_left: Vec<NamedArg<Pattern>>,
    /// Main argument.
    pub focus: NamedArg<LHSCore>,
    /// More application patterns.
    pub pats: Vec<NamedArg<Pattern>>,
}

/// A left-hand side with `with` patterns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LHSWith {
    pub head: LHSCore,
    /// At least one `(| p)`.
    pub with_patterns: List1<Pattern>,
    /// More application patterns.
    pub pats: Vec<NamedArg<Pattern>>,
}

impl LHSCore {
    /// The `lhsPats` field, shared by three of the four constructors.
    pub fn pats_mut(&mut self) -> Option<&mut Vec<NamedArg<Pattern>>> {
        match self {
            LHSCore::LHSHead(b) => Some(&mut b.pats),
            LHSCore::LHSProj(b) => Some(&mut b.pats),
            LHSCore::LHSWith(b) => Some(&mut b.pats),
            LHSCore::LHSEllipsis(..) => None,
        }
    }
}

impl HasRange for LHSCore {
    fn range(&self) -> Range {
        match self {
            LHSCore::LHSHead(b) => b.def_name.range().fuse(&b.pats.range()),
            LHSCore::LHSProj(b) => fuse_ranges([
                b.destructor.range(),
                b.pats_left.range(),
                b.focus.range(),
                b.pats.range(),
            ]),
            LHSCore::LHSWith(b) => range3(&b.head, b.with_patterns.as_slice(), &b.pats),
            LHSCore::LHSEllipsis(r, _) => r.clone(),
        }
    }
}

/// The right-hand side of a clause.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RHS<E = Expr> {
    /// No right-hand side, because of an absurd match.
    AbsurdRHS,
    RHS(E),
}

impl<E: HasRange> HasRange for RHS<E> {
    fn range(&self) -> Range {
        match self {
            RHS::AbsurdRHS => Range::None,
            RHS::RHS(e) => e.range(),
        }
    }
}

impl<E: KillRange> KillRange for RHS<E> {
    fn kill_range(self) -> Self {
        match self {
            RHS::AbsurdRHS => RHS::AbsurdRHS,
            RHS::RHS(e) => RHS::RHS(e.kill_range()),
        }
    }
}

/// A `where` block following a clause.
///
/// The generalisation over `decls` is for the sake of `Agda.Concrete.Generic`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WhereClause<D = Box<[Declaration]>> {
    /// No `where` clauses.
    NoWhere,
    /// Ordinary `where`; the [`Range`] is that of the `where` keyword.  The
    /// list of declarations may be empty.
    AnyWhere(Range, D),
    /// Named where: `module M where ds`.
    SomeWhere(Range, Box<SomeWhere<D>>),
}

/// Payload of [`WhereClause::SomeWhere`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SomeWhere<D = Box<[Declaration]>> {
    pub erased: Erased,
    pub name: Name,
    /// Applies to the `name` (not the module contents!) and is propagated from
    /// the parent function.
    pub access: Access,
    pub decls: D,
}

impl<D> Default for WhereClause<D> {
    /// `empty`.
    fn default() -> Self {
        WhereClause::NoWhere
    }
}

impl<D> WhereClause<D> {
    /// `null`: true when the `where` keyword is absent.  An empty list of
    /// declarations does *not* count as null here.
    pub fn is_empty(&self) -> bool {
        matches!(self, WhereClause::NoWhere)
    }

    /// `whereClause_`.
    pub fn kind(&self) -> WhereClause_ {
        match self {
            WhereClause::NoWhere => WhereClause_::NoWhere_,
            WhereClause::AnyWhere(..) => WhereClause_::AnyWhere_,
            WhereClause::SomeWhere(..) => WhereClause_::SomeWhere_,
        }
    }
}

impl HasRange for WhereClause {
    fn range(&self) -> Range {
        match self {
            WhereClause::NoWhere => Range::None,
            WhereClause::AnyWhere(r, ds) => r.range().fuse(&ds.range()),
            WhereClause::SomeWhere(r, b) => {
                fuse_ranges([r.clone(), b.erased.range(), b.name.range(), b.decls.range()])
            }
        }
    }
}

impl KillRange for WhereClause {
    fn kill_range(self) -> Self {
        match self {
            WhereClause::NoWhere => WhereClause::NoWhere,
            WhereClause::AnyWhere(_, ds) => WhereClause::AnyWhere(Range::None, kill_slice(ds)),
            WhereClause::SomeWhere(_, b) => WhereClause::SomeWhere(
                Range::None,
                Box::new(SomeWhere {
                    erased: b.erased.kill_range(),
                    name: b.name.kill_range(),
                    access: b.access.kill_range(),
                    decls: kill_slice(b.decls),
                }),
            ),
        }
    }
}

/// The kind of a `where` block, without its contents.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
#[allow(non_camel_case_types)]
pub enum WhereClause_ {
    /// No `where` clauses.
    #[default]
    NoWhere_,
    /// Ordinary `where`.
    AnyWhere_,
    /// Named where: `module M where ...`.
    SomeWhere_,
}

impl WhereClause_ {
    /// `null`.
    pub fn is_empty(self) -> bool {
        matches!(self, WhereClause_::NoWhere_)
    }
}

/// One clause of an extended lambda `\ { ... }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LamClause {
    /// Possibly empty sequence.
    pub lhs: Box<[Pattern]>,
    pub rhs: RHS,
    pub catchall: Catchall,
}

impl HasRange for LamClause {
    fn range(&self) -> Range {
        self.lhs.range().fuse(&self.rhs.range())
    }
}

impl KillRange for LamClause {
    fn kill_range(self) -> Self {
        LamClause {
            lhs: kill_slice(self.lhs),
            rhs: self.rhs.kill_range(),
            catchall: self.catchall.kill_range(),
        }
    }
}

/// An expression followed by a `where` clause.
///
/// Currently only used to give a better error message in interaction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExprWhere {
    pub expr: Expr,
    pub where_clause: WhereClause,
}

/* -------------------------------------------------------------------------- */
/* Import directives                                                          */
/* -------------------------------------------------------------------------- */

/// The things you may say when shuffling names between name spaces (in
/// `import`, `namespace` or `open` declarations).
pub type ImportDirective = common::ImportDirective<Name, Name>;
pub type Using = common::Using<Name, Name>;
pub type Renaming = common::Renaming<Name, Name>;
pub type RenamingDirective = common::RenamingDirective<Name, Name>;
/// `Hiding` is already taken by [`crate::common::Hiding`].
pub type HidingDirective = common::HidingDirective<Name, Name>;
/// An imported name can be a module or a defined name.
pub type ImportedName = common::ImportedName<Name, Name>;

/// The content of the `as` clause of an `import` statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AsName<A = Name> {
    /// The "as" name.
    pub name: A,
    /// The range of the `as` keyword.  Retained for highlighting purposes.
    pub range: Range,
}

impl<A: HasRange> HasRange for AsName<A> {
    fn range(&self) -> Range {
        self.range.fuse(&self.name.range())
    }
}

impl<A: KillRange> KillRange for AsName<A> {
    fn kill_range(self) -> Self {
        AsName {
            name: self.name.kill_range(),
            range: Range::None,
        }
    }
}

/// Expressions instantiating module parameters, as in
/// `open import Monoid Carrier _==_`.
///
/// These might also encode an `as` clause, as in `open import File as M`; the
/// parser does not distinguish the two, so the nicifier does.
pub type RawOpenArgs = Box<[Expr]>;

/// Whether an `import` also opens the module.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub enum OpenShortHand {
    /// Range of the `open` keyword.
    DoOpen(KwRange),
    #[default]
    DontOpen,
}

impl HasRange for OpenShortHand {
    fn range(&self) -> Range {
        match self {
            OpenShortHand::DoOpen(kwr) => kwr.range(),
            OpenShortHand::DontOpen => Range::None,
        }
    }
}

impl KillRange for OpenShortHand {
    fn kill_range(self) -> Self {
        match self {
            OpenShortHand::DoOpen(kwr) => OpenShortHand::DoOpen(kwr.kill_range()),
            OpenShortHand::DontOpen => OpenShortHand::DontOpen,
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Declarations                                                               */
/* -------------------------------------------------------------------------- */

/// Just type signatures.
pub type TypeSignature = Declaration;
/// Just field signatures.
pub type FieldSignature = Declaration;
/// Just type signatures or instance blocks.
pub type TypeSignatureOrInstanceBlock = Declaration;

/// An isolated record directive, parsed as a declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecordDirective {
    /// Range of the `[co]inductive` keyword.
    Induction(Ranged<Induction>),
    Constructor(Name, IsInstance),
    /// Range of the `[no-]eta-equality` keyword.
    Eta(Ranged<common::HasEta0>),
    /// If the declaration `pattern` is present, its range.
    PatternOrCopattern(Range),
}

/// The gathered form of the record directives of one record.
pub type RecordDirectives = common::RecordDirectives<Option<(Name, IsInstance)>>;

/// `ungatherRecordDirectives`.
pub fn ungather_record_directives(d: RecordDirectives) -> Vec<RecordDirective> {
    let mut out = Vec::new();
    if let Some(i) = d.inductive {
        out.push(RecordDirective::Induction(i));
    }
    if let Some(e) = d.has_eta {
        out.push(RecordDirective::Eta(e));
    }
    if let Some(r) = d.pattern {
        out.push(RecordDirective::PatternOrCopattern(r));
    }
    if let Some((n, i)) = d.constructor {
        out.push(RecordDirective::Constructor(n, i));
    }
    out
}

impl HasRange for RecordDirective {
    fn range(&self) -> Range {
        match self {
            RecordDirective::Induction(a) => a.range(),
            RecordDirective::Eta(a) => a.range(),
            RecordDirective::Constructor(a, b) => a.range().fuse(&b.range()),
            RecordDirective::PatternOrCopattern(r) => r.clone(),
        }
    }
}

impl KillRange for RecordDirective {
    fn kill_range(self) -> Self {
        match self {
            RecordDirective::Induction(a) => RecordDirective::Induction(a.kill_range()),
            RecordDirective::Eta(a) => RecordDirective::Eta(a.kill_range()),
            RecordDirective::Constructor(a, b) => {
                RecordDirective::Constructor(a.kill_range(), b.kill_range())
            }
            RecordDirective::PatternOrCopattern(_) => {
                RecordDirective::PatternOrCopattern(Range::None)
            }
        }
    }
}

/// The representation type of a declaration.
///
/// Same size discipline as [`Expr`], relaxed by one word: a block declaration
/// is a `KwRange` plus a `Box<[Declaration]>`, so
/// `size_of::<Declaration>() == 56`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Declaration {
    /// Axioms and functions can be irrelevant; the [`ArgInfo`]'s `Hiding`
    /// should be `NotHidden`.  The [`TacticAttribute`] only makes sense in
    /// `Generalize` blocks.
    TypeSig(Box<TypeSig>),
    FieldSig(Box<FieldSig>),
    /// Variables to be generalized; they can be hidden and/or irrelevant.
    Generalize(KwRange, Box<[TypeSignature]>),
    Field(KwRange, Box<[FieldSignature]>),
    /// Only the `Modality` of the [`ArgInfo`] is used.
    FunClause(Box<FunClause>),
    /// A lone `data` signature in a mutual block.
    DataSig(Range, Box<DataSig>),
    Data(Range, Box<Data>),
    DataDef(Range, Box<DataDef>),
    /// A lone `record` signature in a mutual block.
    RecordSig(Range, Box<RecordSig>),
    RecordDef(Range, Box<RecordDef>),
    Record(Range, Box<Record>),
    Infix(Box<Infix>),
    /// A notation declaration for a name.
    Syntax(Box<Syntax>),
    PatternSyn(Range, Box<PatternSyn>),
    Mutual(KwRange, Box<[Declaration]>),
    InterleavedMutual(KwRange, Box<[Declaration]>),
    Abstract(KwRange, Box<[Declaration]>),
    /// `Agda.Syntax.Concrete.Definitions` generates private blocks
    /// temporarily, which must be treated differently from user-declared
    /// private blocks; hence the [`Origin`].
    Private(KwRange, Origin, Box<[Declaration]>),
    /// The [`KwRange`] refers only to the `instance` keyword; the range of the
    /// whole block is that fused with the declarations'.
    InstanceB(KwRange, Box<[Declaration]>),
    LoneConstructor(KwRange, Box<[Declaration]>),
    Macro(KwRange, Box<[Declaration]>),
    Postulate(KwRange, Box<[TypeSignatureOrInstanceBlock]>),
    Primitive(KwRange, Box<[TypeSignature]>),
    Open(KwRange, Box<Open>),
    Import(Box<Import>),
    ModuleMacro(Range, Box<ModuleMacro>),
    Module(Range, Box<ModuleDecl>),
    /// `unquoteDecl xs = e`
    UnquoteDecl(Range, Box<Unquote>),
    /// `unquoteDef xs = e`
    UnquoteDef(Range, Box<Unquote>),
    /// `unquoteDecl data d constructor xs = e`
    UnquoteData(Range, Box<UnquoteData>),
    Pragma(Box<Pragma>),
    /// `opaque ...`
    Opaque(KwRange, Box<[Declaration]>),
    /// `unfolding ...`
    Unfolding(KwRange, Box<[QName]>),
}

/// Payload of [`Declaration::TypeSig`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeSig {
    pub info: ArgInfo,
    pub tactic: TacticAttribute,
    pub name: Name,
    pub ty: Expr,
}

/// Payload of [`Declaration::FieldSig`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldSig {
    pub instance: IsInstance,
    pub tactic: TacticAttribute,
    pub name: Name,
    pub ty: Arg<Expr>,
}

/// Payload of [`Declaration::FunClause`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunClause {
    pub info: ArgInfo,
    pub lhs: LHS,
    pub rhs: RHS,
    pub where_clause: WhereClause,
    pub catchall: Catchall,
}

/// Payload of [`Declaration::DataSig`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DataSig {
    pub erased: Erased,
    pub name: Name,
    pub params: Parameters,
    pub ty: Expr,
}

/// Payload of [`Declaration::Data`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Data {
    pub erased: Erased,
    pub name: Name,
    pub params: Parameters,
    pub ty: Expr,
    pub constructors: Box<[TypeSignatureOrInstanceBlock]>,
}

/// Payload of [`Declaration::DataDef`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DataDef {
    pub name: Name,
    pub params: Parameters,
    pub constructors: Box<[TypeSignatureOrInstanceBlock]>,
}

/// Payload of [`Declaration::RecordSig`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordSig {
    pub erased: Erased,
    pub name: Name,
    pub params: Parameters,
    pub ty: Expr,
}

/// Payload of [`Declaration::RecordDef`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordDef {
    pub name: Name,
    pub directives: Box<[RecordDirective]>,
    pub params: Parameters,
    pub decls: Box<[Declaration]>,
}

/// Payload of [`Declaration::Record`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    pub erased: Erased,
    pub name: Name,
    pub directives: Box<[RecordDirective]>,
    pub params: Parameters,
    pub ty: Expr,
    pub decls: Box<[Declaration]>,
}

/// Payload of [`Declaration::Infix`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Infix {
    pub fixity: Fixity,
    pub names: List1<Name>,
}

/// Payload of [`Declaration::Syntax`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Syntax {
    pub name: Name,
    pub notation: Notation,
}

/// Payload of [`Declaration::PatternSyn`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PatternSyn {
    pub name: Name,
    pub args: Box<[WithHiding<Name>]>,
    pub pattern: Pattern,
}

/// Payload of [`Declaration::Open`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Open {
    pub name: QName,
    pub directive: ImportDirective,
}

/// Payload of [`Declaration::Import`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Import {
    pub open: OpenShortHand,
    pub kw: KwRange,
    pub name: QName,
    /// Either an `as` clause or arguments for the module.
    pub as_or_args: ImportAs,
    pub directive: ImportDirective,
}

/// Deviation: upstream `Either AsName RawOpenArgs`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ImportAs {
    /// `Left`: `import M as N`.
    AsName(AsName),
    /// `Right`: `open import M args`.
    RawOpenArgs(RawOpenArgs),
}

impl HasRange for ImportAs {
    fn range(&self) -> Range {
        match self {
            ImportAs::AsName(a) => a.range(),
            ImportAs::RawOpenArgs(es) => es.range(),
        }
    }
}

impl KillRange for ImportAs {
    fn kill_range(self) -> Self {
        match self {
            ImportAs::AsName(a) => ImportAs::AsName(a.kill_range()),
            ImportAs::RawOpenArgs(es) => ImportAs::RawOpenArgs(kill_slice(es)),
        }
    }
}

/// Payload of [`Declaration::ModuleMacro`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleMacro {
    pub erased: Erased,
    pub name: Name,
    pub application: ModuleApplication,
    pub open: OpenShortHand,
    pub directive: ImportDirective,
}

/// Payload of [`Declaration::Module`].
///
/// Named `ModuleDecl` to leave the name [`Module`] for the top-level module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleDecl {
    pub erased: Erased,
    pub name: QName,
    pub telescope: Telescope,
    pub decls: Box<[Declaration]>,
}

/// Payload of [`Declaration::UnquoteDecl`] and [`Declaration::UnquoteDef`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unquote {
    pub names: Box<[Name]>,
    pub expr: Expr,
}

/// Payload of [`Declaration::UnquoteData`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnquoteData {
    pub name: Name,
    pub constructors: Box<[Name]>,
    pub expr: Expr,
}

/// How a module macro's right-hand side was written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ModuleApplication {
    /// `tel M exprs`, where `M exprs` is a [`Expr::RawApp`] just after parsing.
    SectionApp(Range, Box<SectionApp>),
    /// `M {{...}}`
    RecordModuleInstance(Range, Box<QName>),
}

/// Payload of [`ModuleApplication::SectionApp`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SectionApp {
    pub telescope: Telescope,
    pub name: QName,
    pub args: Box<[Expr]>,
}

impl HasRange for ModuleApplication {
    fn range(&self) -> Range {
        match self {
            ModuleApplication::SectionApp(r, _) | ModuleApplication::RecordModuleInstance(r, _) => {
                r.clone()
            }
        }
    }
}

impl KillRange for ModuleApplication {
    fn kill_range(self) -> Self {
        match self {
            ModuleApplication::SectionApp(_, b) => ModuleApplication::SectionApp(
                Range::None,
                Box::new(SectionApp {
                    telescope: kill_slice(b.telescope),
                    name: b.name.kill_range(),
                    args: kill_slice(b.args),
                }),
            ),
            ModuleApplication::RecordModuleInstance(_, q) => {
                ModuleApplication::RecordModuleInstance(Range::None, q.kill_range())
            }
        }
    }
}

impl Declaration {
    /// `isPragma`: the pragma, if this declaration is one.
    ///
    /// Deviation: upstream is generic in a `CMaybe` so that it can also be used
    /// at `[Pragma]`; the two instantiations differ only in the container.
    pub fn is_pragma(&self) -> Option<&Pragma> {
        match self {
            Declaration::Pragma(p) => Some(p),
            _ => None,
        }
    }
}

impl HasRange for Declaration {
    fn range(&self) -> Range {
        use Declaration::*;
        match self {
            TypeSig(b) => b.name.range().fuse(&b.ty.range()),
            FieldSig(b) => b.name.range().fuse(&b.ty.range()),
            Field(kwr, ds) => kwr.range().fuse(&ds.range()),
            FunClause(b) => fuse_ranges([
                b.info.range(),
                b.lhs.range(),
                b.rhs.range(),
                b.where_clause.range(),
            ]),
            DataSig(r, _)
            | Data(r, _)
            | DataDef(r, _)
            | RecordSig(r, _)
            | RecordDef(r, _)
            | Record(r, _)
            | ModuleMacro(r, _)
            | Module(r, _)
            | PatternSyn(r, _)
            | UnquoteDecl(r, _)
            | UnquoteDef(r, _)
            | UnquoteData(r, _) => r.clone(),
            Mutual(kwr, ds)
            | InterleavedMutual(kwr, ds)
            | LoneConstructor(kwr, ds)
            | Abstract(kwr, ds)
            | Generalize(kwr, ds)
            | Macro(kwr, ds)
            | Postulate(kwr, ds)
            | Primitive(kwr, ds)
            | Opaque(kwr, ds) => kwr.range().fuse(&ds.range()),
            Private(kwr, _, ds) => kwr.range().fuse(&ds.range()),
            Unfolding(kwr, qs) => kwr.range().fuse(&qs.range()),
            Open(kwr, b) => range3(kwr, &b.name, &b.directive),
            Import(b) => fuse_ranges([
                b.open.range(),
                b.kw.range(),
                b.name.range(),
                b.as_or_args.range(),
                b.directive.range(),
            ]),
            // As upstream: only the keyword, not the block.
            InstanceB(kwr, _) => kwr.range(),
            Infix(b) => b.fixity.range(),
            Syntax(b) => b.name.range(),
            Pragma(p) => p.range(),
        }
    }
}

impl KillRange for Declaration {
    fn kill_range(self) -> Self {
        use Declaration::*;
        match self {
            TypeSig(b) => TypeSig(Box::new(self::TypeSig {
                info: b.info.kill_range(),
                tactic: b.tactic.kill_range(),
                name: b.name.kill_range(),
                ty: b.ty.kill_range(),
            })),
            FieldSig(b) => FieldSig(Box::new(self::FieldSig {
                instance: b.instance.kill_range(),
                tactic: b.tactic.kill_range(),
                name: b.name.kill_range(),
                ty: b.ty.kill_range(),
            })),
            Generalize(kwr, ds) => Generalize(kwr.kill_range(), kill_slice(ds)),
            Field(kwr, ds) => Field(kwr.kill_range(), kill_slice(ds)),
            FunClause(b) => FunClause(Box::new(self::FunClause {
                info: b.info.kill_range(),
                lhs: b.lhs.kill_range(),
                rhs: b.rhs.kill_range(),
                where_clause: b.where_clause.kill_range(),
                catchall: b.catchall.kill_range(),
            })),
            DataSig(_, b) => DataSig(
                Range::None,
                Box::new(self::DataSig {
                    erased: b.erased.kill_range(),
                    name: b.name.kill_range(),
                    params: kill_slice(b.params),
                    ty: b.ty.kill_range(),
                }),
            ),
            Data(_, b) => Data(
                Range::None,
                Box::new(self::Data {
                    erased: b.erased.kill_range(),
                    name: b.name.kill_range(),
                    params: kill_slice(b.params),
                    ty: b.ty.kill_range(),
                    constructors: kill_slice(b.constructors),
                }),
            ),
            DataDef(_, b) => DataDef(
                Range::None,
                Box::new(self::DataDef {
                    name: b.name.kill_range(),
                    params: kill_slice(b.params),
                    constructors: kill_slice(b.constructors),
                }),
            ),
            RecordSig(_, b) => RecordSig(
                Range::None,
                Box::new(self::RecordSig {
                    erased: b.erased.kill_range(),
                    name: b.name.kill_range(),
                    params: kill_slice(b.params),
                    ty: b.ty.kill_range(),
                }),
            ),
            RecordDef(_, b) => RecordDef(
                Range::None,
                Box::new(self::RecordDef {
                    name: b.name.kill_range(),
                    directives: kill_slice(b.directives),
                    params: kill_slice(b.params),
                    decls: kill_slice(b.decls),
                }),
            ),
            Record(_, b) => Record(
                Range::None,
                Box::new(self::Record {
                    erased: b.erased.kill_range(),
                    name: b.name.kill_range(),
                    directives: kill_slice(b.directives),
                    params: kill_slice(b.params),
                    ty: b.ty.kill_range(),
                    decls: kill_slice(b.decls),
                }),
            ),
            Infix(b) => Infix(Box::new(self::Infix {
                fixity: b.fixity.kill_range(),
                names: kill_list1(b.names),
            })),
            Syntax(b) => Syntax(Box::new(self::Syntax {
                name: b.name.kill_range(),
                notation: b.notation,
            })),
            PatternSyn(_, b) => PatternSyn(
                Range::None,
                Box::new(self::PatternSyn {
                    name: b.name.kill_range(),
                    args: kill_slice(b.args),
                    pattern: b.pattern.kill_range(),
                }),
            ),
            Mutual(kwr, ds) => Mutual(kwr.kill_range(), kill_slice(ds)),
            InterleavedMutual(kwr, ds) => InterleavedMutual(kwr.kill_range(), kill_slice(ds)),
            LoneConstructor(kwr, ds) => LoneConstructor(kwr.kill_range(), kill_slice(ds)),
            Abstract(kwr, ds) => Abstract(kwr.kill_range(), kill_slice(ds)),
            Private(kwr, o, ds) => Private(kwr.kill_range(), o, kill_slice(ds)),
            InstanceB(kwr, ds) => InstanceB(kwr.kill_range(), kill_slice(ds)),
            Macro(kwr, ds) => Macro(kwr.kill_range(), kill_slice(ds)),
            Postulate(kwr, ds) => Postulate(kwr.kill_range(), kill_slice(ds)),
            Primitive(kwr, ds) => Primitive(kwr.kill_range(), kill_slice(ds)),
            Opaque(kwr, ds) => Opaque(kwr.kill_range(), kill_slice(ds)),
            Unfolding(kwr, qs) => Unfolding(kwr.kill_range(), kill_slice(qs)),
            Open(kwr, b) => Open(
                kwr.kill_range(),
                Box::new(self::Open {
                    name: b.name.kill_range(),
                    directive: b.directive.kill_range(),
                }),
            ),
            Import(b) => Import(Box::new(self::Import {
                open: b.open.kill_range(),
                kw: b.kw.kill_range(),
                name: b.name.kill_range(),
                as_or_args: b.as_or_args.kill_range(),
                directive: b.directive.kill_range(),
            })),
            ModuleMacro(_, b) => ModuleMacro(
                Range::None,
                Box::new(self::ModuleMacro {
                    erased: b.erased.kill_range(),
                    name: b.name.kill_range(),
                    application: b.application.kill_range(),
                    // As upstream: the `open` shorthand is preserved as-is.
                    open: b.open,
                    directive: b.directive.kill_range(),
                }),
            ),
            Module(_, b) => Module(
                Range::None,
                Box::new(self::ModuleDecl {
                    erased: b.erased.kill_range(),
                    name: b.name.kill_range(),
                    telescope: kill_slice(b.telescope),
                    decls: kill_slice(b.decls),
                }),
            ),
            UnquoteDecl(_, b) => UnquoteDecl(Range::None, Box::new(kill_unquote(*b))),
            UnquoteDef(_, b) => UnquoteDef(Range::None, Box::new(kill_unquote(*b))),
            UnquoteData(_, b) => UnquoteData(
                Range::None,
                Box::new(self::UnquoteData {
                    name: b.name.kill_range(),
                    constructors: kill_slice(b.constructors),
                    expr: b.expr.kill_range(),
                }),
            ),
            Pragma(p) => Pragma(p.kill_range()),
        }
    }
}

fn kill_unquote(u: Unquote) -> Unquote {
    Unquote {
        names: kill_slice(u.names),
        expr: u.expr.kill_range(),
    }
}

/* -------------------------------------------------------------------------- */
/* Pragmas                                                                    */
/* -------------------------------------------------------------------------- */

/// A pragma, as written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pragma {
    OptionsPragma(Range, Box<[String]>),
    BuiltinPragma(Range, RString, Box<QName>),
    /// The second [`Range`] is that of the `REWRITE` keyword.
    RewritePragma(Range, Range, Box<[QName]>),
    ForeignPragma(Range, Box<ForeignPragma>),
    CompilePragma(Range, Box<CompilePragma>),
    StaticPragma(Range, Box<QName>),
    /// `INLINE` (`true`) or `NOINLINE` (`false`).
    InlinePragma(Range, bool, Box<QName>),
    /// Throws an internal error in the scope checker.  The strings are words to
    /// be displayed with the error.
    ImpossiblePragma(Range, Box<[String]>),
    /// For coinductive records, used instead of a regular `eta-equality`
    /// definition (which might make Agda loop).
    EtaPragma(Range, Box<QName>),
    /// `ETA_EQUALITY`.  Upstream `Concrete.hs:689`; it replaces the older
    /// `EtaPragma`, which upstream marks "Removed".
    EtaEqualityPragma(Range),
    /// Applies to the named function.
    WarningOnUsage(Range, Box<QName>, Box<str>),
    /// Applies to the current module.
    WarningOnImport(Range, Box<str>),
    /// Mark a definition as injective for the pattern matching unifier.
    InjectivePragma(Range, Box<QName>),
    /// Mark a definition as injective for the conversion checker.
    InjectiveForInferencePragma(Range, Box<QName>),
    /// Display the left-hand side as the right-hand side (modifies the
    /// printer).
    DisplayPragma(Range, Box<DisplayPragma>),
    /// Applies to the following function clause.
    CatchallPragma(Range),
    /// Applies to the following function (and everything mutually recursive
    /// with it), or to the functions of the following mutual block.
    TerminationCheckPragma(Range, Box<TerminationCheck<Name>>),
    /// Applies to the following function (and everything mutually recursive
    /// with it), or to the functions of the following mutual block.
    NoCoverageCheckPragma(Range),
    /// Applies to the following data/record type or mutual block.
    NoPositivityCheckPragma(Range),
    PolarityPragma(Range, Box<PolarityPragma>),
    /// Applies to the following data/record type.
    NoUniverseCheckPragma(Range),
    /// Applies to the stated function.
    NotProjectionLikePragma(Range, Box<QName>),
    /// Applies to the given instance name(s).
    OverlapPragma(Range, Box<[QName]>, OverlapMode),
}

/// Payload of [`Pragma::ForeignPragma`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForeignPragma {
    pub backend: Ranged<BackendName>,
    /// Verbatim foreign code.
    pub code: String,
}

/// Payload of [`Pragma::CompilePragma`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompilePragma {
    pub backend: Ranged<BackendName>,
    pub name: QName,
    /// Verbatim backend-specific text.
    pub text: String,
}

/// Payload of [`Pragma::DisplayPragma`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DisplayPragma {
    pub lhs: Pattern,
    pub rhs: Expr,
}

/// Payload of [`Pragma::PolarityPragma`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolarityPragma {
    pub name: Name,
    pub occurrences: Box<[Ranged<Occurrence>]>,
}

impl HasRange for Pragma {
    fn range(&self) -> Range {
        use Pragma::*;
        match self {
            OptionsPragma(r, _)
            | BuiltinPragma(r, _, _)
            | RewritePragma(r, _, _)
            | CompilePragma(r, _)
            | ForeignPragma(r, _)
            | StaticPragma(r, _)
            | InjectivePragma(r, _)
            | InjectiveForInferencePragma(r, _)
            | InlinePragma(r, _, _)
            | ImpossiblePragma(r, _)
            | EtaPragma(r, _)
            | EtaEqualityPragma(r)
            | TerminationCheckPragma(r, _)
            | NoCoverageCheckPragma(r)
            | WarningOnUsage(r, _, _)
            | WarningOnImport(r, _)
            | CatchallPragma(r)
            | DisplayPragma(r, _)
            | NoPositivityCheckPragma(r)
            | PolarityPragma(r, _)
            | NoUniverseCheckPragma(r)
            | NotProjectionLikePragma(r, _)
            | OverlapPragma(r, _, _) => r.clone(),
        }
    }
}

impl KillRange for Pragma {
    fn kill_range(self) -> Self {
        use Pragma::*;
        match self {
            OptionsPragma(_, s) => OptionsPragma(Range::None, s),
            BuiltinPragma(_, s, e) => BuiltinPragma(Range::None, s, e.kill_range()),
            RewritePragma(_, _, qs) => RewritePragma(Range::None, Range::None, kill_slice(qs)),
            StaticPragma(_, q) => StaticPragma(Range::None, q.kill_range()),
            InjectivePragma(_, q) => InjectivePragma(Range::None, q.kill_range()),
            InjectiveForInferencePragma(_, q) => {
                InjectiveForInferencePragma(Range::None, q.kill_range())
            }
            InlinePragma(_, b, q) => InlinePragma(Range::None, b, q.kill_range()),
            CompilePragma(_, b) => CompilePragma(
                Range::None,
                Box::new(self::CompilePragma {
                    backend: b.backend,
                    name: b.name.kill_range(),
                    text: b.text,
                }),
            ),
            ForeignPragma(_, b) => ForeignPragma(Range::None, b),
            ImpossiblePragma(_, strs) => ImpossiblePragma(Range::None, strs),
            TerminationCheckPragma(_, t) => TerminationCheckPragma(Range::None, t.kill_range()),
            NoCoverageCheckPragma(_) => NoCoverageCheckPragma(Range::None),
            WarningOnUsage(_, nm, s) => WarningOnUsage(Range::None, nm.kill_range(), s),
            WarningOnImport(_, s) => WarningOnImport(Range::None, s),
            CatchallPragma(_) => CatchallPragma(Range::None),
            DisplayPragma(_, b) => DisplayPragma(
                Range::None,
                Box::new(self::DisplayPragma {
                    lhs: b.lhs.kill_range(),
                    rhs: b.rhs.kill_range(),
                }),
            ),
            EtaPragma(_, q) => EtaPragma(Range::None, q.kill_range()),
            EtaEqualityPragma(_) => EtaEqualityPragma(Range::None),
            NoPositivityCheckPragma(_) => NoPositivityCheckPragma(Range::None),
            PolarityPragma(_, b) => PolarityPragma(
                Range::None,
                Box::new(self::PolarityPragma {
                    name: b.name.kill_range(),
                    occurrences: b.occurrences,
                }),
            ),
            NoUniverseCheckPragma(_) => NoUniverseCheckPragma(Range::None),
            NotProjectionLikePragma(_, q) => NotProjectionLikePragma(Range::None, q),
            OverlapPragma(_, qs, i) => OverlapPragma(Range::None, qs, i),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Modules                                                                    */
/* -------------------------------------------------------------------------- */

/// A module: top-level pragmas plus other top-level declarations.
///
/// The Haskell constructor is called `Mod`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Module {
    /// The module name as inferred by the parser.  Could be `_` if the parser
    /// inserted a top-level module declaration.
    pub name: QName,
    /// The top-level `OPTIONS` pragmas.
    pub pragmas: Box<[Pragma]>,
    /// All the other declarations, including the top-level module.
    pub decls: Box<[Declaration]>,
}

/// `isAllowedBeforeModule`: may this declaration precede the top-level module
/// declaration?
///
/// Upstream this is the `where`-bound predicate of `spanAllowedBeforeModule`;
/// it is `pub` here because `parser::helpers` needs it as an index predicate
/// (`Agda.Syntax.Parser.Helpers` gets at it through `span`).
pub fn is_allowed_before_module(d: &Declaration) -> bool {
    match d {
        Declaration::Pragma(p) => matches!(**p, Pragma::OptionsPragma(..) | Pragma::BuiltinPragma(..)),
        Declaration::Private(_, _, ds) => ds.iter().all(is_allowed_before_module),
        Declaration::Import(_) | Declaration::ModuleMacro(..) | Declaration::Open(..) => true,
        _ => false,
    }
}

/// `spanAllowedBeforeModule`: split off the declarations (imports and a few
/// pragmas) that may precede the top-level module declaration.
///
/// After a successful parse, the first non-allowed declaration should be a
/// module declaration.
pub fn span_allowed_before_module(
    ds: Vec<Declaration>,
) -> (Vec<Declaration>, Vec<Declaration>) {
    let n = ds.iter().take_while(|d| is_allowed_before_module(d)).count();
    let mut ds = ds;
    let rest = ds.split_off(n);
    (ds, rest)
}

/* -------------------------------------------------------------------------- */
/* Things we parse but that are not part of the Agda file syntax              */
/* -------------------------------------------------------------------------- */

/// Extended content of an interaction hole.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HoleContent<Qn = (), Nm = Name, P = Pattern, E = Expr> {
    /// `e`
    HoleContentExpr(E),
    /// `(rewrite | invert) e0 | ... | en`
    HoleContentRewrite(Box<[common::RewriteEqn<Qn, Nm, P, E>]>),
}

/* -------------------------------------------------------------------------- */
/* Views                                                                      */
/* -------------------------------------------------------------------------- */

/// An expression that is not itself an application, applied to arguments.
///
/// Deviation: `args` is a `Vec`, not a `Box<[_]>`; the view is a transient
/// builder, not part of the stored tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AppView {
    pub head: Expr,
    pub args: Vec<NamedArg<Expr>>,
}

impl Expr {
    /// `appView`: peel off applications, flattening a [`Expr::RawApp`] head.
    ///
    /// Deviation: iterative rather than recursive, so that a left-nested spine
    /// of user-controlled depth cannot blow the stack.
    pub fn app_view(self) -> AppView {
        let mut spine: Vec<NamedArg<Expr>> = Vec::new();
        let mut cur = self;
        while let Expr::App(_, b) = cur {
            let App { fun, arg } = *b;
            spine.push(arg);
            cur = fun;
        }
        spine.reverse();
        match cur {
            Expr::RawApp(_, es) => {
                let mut v = es.into_vec();
                let head = v.remove(0);
                let mut args: Vec<NamedArg<Expr>> = v.into_iter().map(to_named_arg).collect();
                args.append(&mut spine);
                AppView { head, args }
            }
            head => AppView { head, args: spine },
        }
    }
}

impl AppView {
    /// `unAppView`.
    pub fn un_app_view(self) -> Expr {
        let AppView { head, args } = self;
        let mut es = vec![head];
        es.extend(args.into_iter().map(un_named_arg));
        raw_app(List1::from_vec(es).expect("non-empty"))
    }
}

/// `toNamedArg`: parse outermost hiding information.
pub fn to_named_arg(e: Expr) -> NamedArg<Expr> {
    match e {
        Expr::HiddenArg(_, n) => {
            let mut a = default_arg(*n);
            hide(&mut a);
            a
        }
        Expr::InstanceArg(_, n) => {
            let mut a = default_arg(*n);
            make_instance(&mut a);
            a
        }
        e => default_named_arg(e),
    }
}

/// `unNamedArg`: unparse hiding information.
pub fn un_named_arg(narg: NamedArg<Expr>) -> Expr {
    let r = narg.range();
    match narg.get_hiding() {
        Hiding::Hidden => Expr::HiddenArg(r, Box::new(narg.thing)),
        Hiding::Instance(_) => Expr::InstanceArg(r, Box::new(narg.thing)),
        Hiding::NotHidden => narg.thing.thing,
    }
}

/// `traverse` for a [`NamedArg`], which `crate::common` does not provide.
fn try_map_named_arg<A, B>(
    a: NamedArg<A>,
    f: impl FnOnce(A) -> Option<B>,
) -> Option<NamedArg<B>> {
    let Arg { info, thing } = a;
    Some(Arg {
        info,
        thing: try_map_named(thing, f)?,
    })
}

/// `traverse` for a [`Named`].
fn try_map_named<N, A, B>(
    n: Named<N, A>,
    f: impl FnOnce(A) -> Option<B>,
) -> Option<Named<N, B>> {
    Some(Named {
        name: n.name,
        thing: f(n.thing)?,
    })
}

/// `isSingleIdentifierP`.
pub fn is_single_identifier_p(p: &Pattern) -> Option<Name> {
    match p {
        Pattern::IdentP(_, q) => q.is_unqualified().cloned(),
        Pattern::WildP(r) => Some(Name::no_name(r.clone())),
        Pattern::ParenP(_, p) => is_single_identifier_p(p),
        _ => None,
    }
}

/// `removeParenP`.
pub fn remove_paren_p(p: Pattern) -> Pattern {
    match p {
        Pattern::ParenP(_, p) => remove_paren_p(*p),
        p => p,
    }
}

/// `observeHiding`: the hiding status of an expression.
pub fn observe_hiding(e: Expr) -> WithHiding<Expr> {
    match e {
        Expr::HiddenArg(_, n) if n.name.is_none() => WithHiding {
            hiding: Hiding::Hidden,
            thing: n.thing,
        },
        Expr::InstanceArg(_, n) if n.name.is_none() => WithHiding {
            hiding: Hiding::Instance(Overlappable::NoOverlap),
            thing: n.thing,
        },
        e => WithHiding {
            hiding: Hiding::NotHidden,
            thing: e,
        },
    }
}

/// `observeRelevance`: the relevance status of an expression.
pub fn observe_relevance(e: Expr) -> (Relevance, Expr) {
    match e {
        Expr::Dot(kwr, e) => (
            Relevance::Irrelevant(OriginIrrelevant::OIrrDot(kwr.range())),
            *e,
        ),
        Expr::DoubleDot(kwr, e) => (
            Relevance::ShapeIrrelevant(OriginShapeIrrelevant::OShIrrDotDot(kwr.range())),
            *e,
        ),
        e => (Relevance::Relevant(OriginRelevant::ORelInferred), e),
    }
}

/// `observeModifiers`: the modifiers applied to an expression.
pub fn observe_modifiers(e: Expr) -> Arg<Expr> {
    let (rel, e) = observe_relevance(e);
    let WithHiding { hiding, thing } = observe_hiding(e);
    let mut a = default_arg(thing);
    a.set_relevance(rel);
    a.set_hiding(hiding);
    a
}

/// `returnExpr`: the codomain of a (possibly nested) function type.
pub fn return_expr(e: &Expr) -> Option<&Expr> {
    match e {
        Expr::Pi(_, e) => return_expr(e),
        Expr::Fun(_, b) => return_expr(&b.codomain),
        Expr::Let(_, b) => b.body.as_ref().and_then(return_expr),
        Expr::Paren(_, e) => return_expr(e),
        Expr::Generalized(e) => return_expr(e),
        e => Some(e),
    }
}

/// `isPattern`: turn an expression into a pattern, failing if it is not one.
pub fn is_pattern(e: Expr) -> Option<Pattern> {
    expr_to_pattern(e, &|_| None)
}

/// Would [`is_pattern`] succeed?  One allocation-free traversal, for callers
/// that hold a `&Expr` and must report an error on the original expression if
/// the answer is no.
///
/// # Deviation from the Haskell original
///
/// No counterpart upstream, where `isPattern e` is free to examine `e` and
/// still hand it back: the conversion shares the whole tree with its input.
/// [`expr_to_pattern`] takes its argument **by value** on purpose — it moves
/// the boxed payloads straight into the `Pattern` (`Expr::Ident(x)` becomes
/// `Pattern::IdentP(true, x)`, reusing the `Box<QName>`), which is the
/// allocation-free path and must stay that way.  A caller that only has a
/// borrow would otherwise have to clone the whole expression just to ask the
/// question; this answers it without touching the heap.
///
/// `is_pattern_shape(&e) == is_pattern(e.clone()).is_some()` for every `e`;
/// `tests::is_pattern_shape_agrees_with_is_pattern` holds the two together.
pub fn is_pattern_shape(e: &Expr) -> bool {
    match e {
        Expr::Ident(_) => true,
        Expr::App(_, b) => is_pattern_shape(&b.fun) && is_pattern_shape(&b.arg.thing.thing),
        Expr::Paren(_, e) => is_pattern_shape(e),
        Expr::Underscore(..) => true,
        Expr::Absurd(_) => true,
        Expr::As(_, b) => is_pattern_shape(&b.expr),
        // `pushDotUnderBraces` is total, so a `Dot` always converts.
        Expr::Dot(..) => true,
        // Float patterns are disallowed; see `expr_to_pattern`.
        Expr::Lit(_, l) => !matches!(**l, Literal::LitFloat(_)),
        Expr::HiddenArg(_, n) => is_pattern_shape(&n.thing),
        Expr::InstanceArg(_, n) => is_pattern_shape(&n.thing),
        Expr::RawApp(_, es) => es.as_slice().iter().all(is_pattern_shape),
        Expr::Quote(_) => true,
        // The two sides stay expressions, so they need no check.
        Expr::Equal(..) => true,
        Expr::Ellipsis(_) => true,
        // Record expressions with module parts cannot be translated.
        Expr::Rec(_, b) => {
            b.assignments
                .iter()
                .all(RecordAssignment::is_field_assignment)
                && b.assignments.iter().all(|a| match a {
                    RecordAssignment::FieldAssignment(f) => is_pattern_shape(&f.expr),
                    RecordAssignment::ModuleAssignment(_) => false,
                })
        }
        Expr::WithApp(_, b) => {
            is_pattern_shape(&b.head) && b.alternatives.iter().all(is_pattern_shape)
        }
        _ => false,
    }
}

/// `exprToPatternWithHoles`: turn an expression into a pattern, replacing
/// non-pattern subexpressions by `_`.
pub fn expr_to_pattern_with_holes(e: Expr) -> Pattern {
    expr_to_pattern(e, &|e| Some(Pattern::WildP(e.range()))).expect("fallback is total")
}

/// `exprToPattern`: generic expression-to-pattern conversion.
///
/// Deviation: upstream is generic in an `Applicative`, instantiated at
/// `Maybe` and `Identity`.  Here the effect is fixed to `Option` and the
/// fallback is a closure; `Identity` is recovered by a fallback that always
/// returns `Some`.
pub fn expr_to_pattern(e: Expr, fallback: &dyn Fn(Expr) -> Option<Pattern>) -> Option<Pattern> {
    // `pushUnderBracesP`.
    fn push_under_braces_p(r: Range, f: &dyn Fn(Pattern) -> Pattern, p: Pattern) -> Pattern {
        match p {
            Pattern::HiddenP(_, n) => Pattern::HiddenP(r, Box::new(n.map(f))),
            Pattern::InstanceP(_, n) => Pattern::InstanceP(r, Box::new(n.map(f))),
            p => f(p),
        }
    }

    // There is deliberately no `pushUnderBracesE` here.  An older `agda` had
    // one; 2.9.0 does not — `grep -rn pushUnderBracesE ~/agda/src` is empty,
    // and `exprToPattern` (`Concrete.hs:864`) uses `pushUnderBracesP` for the
    // `As` arm and `pushDotUnderBraces` for the `Dot` arm.  This port carried
    // the removed function forward for a while with nothing calling it; the
    // `Dot` arm below is *not* `pushUnderBracesE` with a constant function,
    // for the reason its own comment gives.

    match e {
        Expr::Ident(x) => Some(Pattern::IdentP(true, x)),
        Expr::App(_, b) => {
            let App { fun, arg } = *b;
            let f = expr_to_pattern(fun, fallback)?;
            let a = try_map_named_arg(arg, |e| expr_to_pattern(e, fallback))?;
            Some(Pattern::AppP(Box::new(AppP { fun: f, arg: a })))
        }
        Expr::Paren(r, e) => Some(Pattern::ParenP(
            r,
            Box::new(expr_to_pattern(*e, fallback)?),
        )),
        Expr::Underscore(r, _) => Some(Pattern::WildP(r)),
        Expr::Absurd(r) => Some(Pattern::AbsurdP(r)),
        Expr::As(r, b) => {
            let As { name, expr } = *b;
            let p = expr_to_pattern(expr, fallback)?;
            let r2 = r.clone();
            Some(push_under_braces_p(
                r.clone(),
                &move |p| {
                    Pattern::AsP(
                        r2.clone(),
                        Box::new(AsP {
                            name: name.clone(),
                            pattern: p,
                        }),
                    )
                },
                p,
            ))
        }
        // `pushDotUnderBraces`, which is *not* `pushUnderBracesE` with a
        // constant function: the three arms that push the dot inside a brace
        // or a paren also mark the result `CannotBeProjectionPattern`, and
        // only the fall-through arm may be a postfix projection (issue #3130).
        //
        // ```haskell
        // pushDotUnderBraces kwr r = \case
        //   HiddenArg   _ e -> HiddenP   r $ fmap (DotP kwr r CannotBeProjectionPattern) e
        //   InstanceArg _ e -> InstanceP r $ fmap (DotP kwr r CannotBeProjectionPattern) e
        //   Paren       _ e -> DotP kwr r CannotBeProjectionPattern e
        //   e               -> DotP kwr r CouldBeProjectionPattern e
        // ```
        e0 @ Expr::Dot(..) => {
            let r = e0.range();
            let Expr::Dot(kwr, e) = e0 else {
                unreachable!()
            };
            let mk = |proj: IsProjectionPattern, r: Range, e: Expr| {
                Pattern::DotP(
                    kwr.clone(),
                    Box::new(DotP {
                        range: r,
                        proj,
                        expr: e,
                    }),
                )
            };
            use IsProjectionPattern::{CannotBeProjectionPattern, CouldBeProjectionPattern};
            Some(match *e {
                Expr::HiddenArg(_, n) => {
                    let r2 = r.clone();
                    Pattern::HiddenP(
                        r,
                        Box::new(n.map(|e| mk(CannotBeProjectionPattern, r2.clone(), e))),
                    )
                }
                Expr::InstanceArg(_, n) => {
                    let r2 = r.clone();
                    Pattern::InstanceP(
                        r,
                        Box::new(n.map(|e| mk(CannotBeProjectionPattern, r2.clone(), e))),
                    )
                }
                e @ Expr::Paren(..) => mk(CannotBeProjectionPattern, r, e),
                e => mk(CouldBeProjectionPattern, r, e),
            })
        }
        // Float patterns are disallowed: equality on floating point numbers is
        // not stable across architectures and compiler flags.
        Expr::Lit(r, l) => {
            if matches!(*l, Literal::LitFloat(_)) {
                fallback(Expr::Lit(r, l))
            } else {
                Some(Pattern::LitP(r, l))
            }
        }
        Expr::HiddenArg(r, n) => Some(Pattern::HiddenP(
            r,
            Box::new(try_map_named(*n, |e| expr_to_pattern(e, fallback))?),
        )),
        Expr::InstanceArg(r, n) => Some(Pattern::InstanceP(
            r,
            Box::new(try_map_named(*n, |e| expr_to_pattern(e, fallback))?),
        )),
        Expr::RawApp(r, es) => Some(Pattern::RawAppP(
            r,
            Box::new(es.try_map(|e| expr_to_pattern(e, fallback))?),
        )),
        Expr::Quote(r) => Some(Pattern::QuoteP(r)),
        Expr::Equal(r, b) => {
            let Equal { lhs, rhs } = *b;
            Some(Pattern::EqualP(
                r,
                Box::new(List1::singleton((lhs, rhs))),
            ))
        }
        Expr::Ellipsis(r) => Some(Pattern::EllipsisP(r, None)),
        // We cannot translate record expressions with module parts.
        Expr::Rec(kwr, b) if b.assignments.iter().all(RecordAssignment::is_field_assignment) => {
            let Rec { range, assignments } = *b;
            let mut fields = Vec::with_capacity(assignments.len());
            for a in assignments.into_vec() {
                let f = a.field_assignment().expect("checked above");
                fields.push(FieldAssignment {
                    name: f.name,
                    expr: expr_to_pattern(f.expr, fallback)?,
                });
            }
            Some(Pattern::RecP(
                kwr,
                Box::new(RecP {
                    range,
                    fields: fields.into_boxed_slice(),
                }),
            ))
        }
        // `WithApp` has already lost the range information of the bars `|`.
        Expr::WithApp(_, b) => {
            let WithApp { head, alternatives } = *b;
            let mut p = expr_to_pattern(head, fallback)?;
            for e in alternatives {
                // TODO (Agda issue #2822): the range should be that of the bar.
                let r = e.range();
                let q = expr_to_pattern(e, fallback)?;
                let arg = default_named_arg(Pattern::WithP(r, Box::new(q)));
                p = Pattern::AppP(Box::new(AppP { fun: p, arg }));
            }
            Some(p)
        }
        e => fallback(e),
    }
}

/// `isAbsurdP`: is this an absurd pattern, and if so, how is it hidden?
pub fn is_absurd_p(p: &Pattern) -> Option<(Range, Hiding)> {
    match p {
        Pattern::AbsurdP(r) => Some((r.clone(), Hiding::NotHidden)),
        Pattern::AsP(_, b) => is_absurd_p(&b.pattern),
        Pattern::ParenP(_, p) => is_absurd_p(p),
        Pattern::HiddenP(_, np) => is_absurd_p(&np.thing).map(|(r, _)| (r, Hiding::Hidden)),
        Pattern::InstanceP(_, np) => is_absurd_p(&np.thing)
            .map(|(r, _)| (r, Hiding::Instance(Overlappable::YesOverlap))),
        _ => None,
    }
}

/// `isBinderP`: read a pattern as a binder, if it is one.
pub fn is_binder_p(p: &Pattern) -> Option<Binder> {
    match p {
        Pattern::IdentP(_, qn) => qn.is_unqualified().cloned().map(Binder::from_name),
        Pattern::WildP(r) => Some(Binder::from_name(name::simple_hole().set_range(r.clone()))),
        Pattern::AsP(_, b) => Some(Binder {
            pattern: Some(Box::new(b.pattern.clone())),
            name_origin: BinderNameOrigin::UserBinderName,
            name: BoundName::from_name(b.name.clone()),
        }),
        Pattern::ParenP(r, p) => Some(Binder {
            pattern: Some(p.clone()),
            name_origin: BinderNameOrigin::UserBinderName,
            name: BoundName::from_name(name::simple_hole().set_range(r.clone())),
        }),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::mem::size_of;

    /// The size discipline described in the module documentation.  These are
    /// deliberately exact: a variant that grows should be caught here and
    /// boxed, not silently paid for on every node.
    #[test]
    fn nodes_are_small() {
        assert_eq!(size_of::<Range>(), 32, "the Range budget these rest on");
        assert_eq!(size_of::<Expr>(), 48);
        assert_eq!(size_of::<Pattern>(), 48);
        assert_eq!(size_of::<Declaration>(), 56);
        // A list in the stored tree is a boxed slice, not a Vec.
        assert_eq!(size_of::<Box<[Expr]>>(), 16);
        assert_eq!(size_of::<List2<Expr>>(), 16);
    }

    fn r(a: u32, b: u32) -> Range {
        use crate::position::{Interval, Position, SrcFile};
        Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(a, 1, a), Position::new(b, 1, b)),
        )
    }

    fn und(a: u32, b: u32) -> Expr {
        Expr::Underscore(r(a, b), None)
    }

    /// [`is_pattern_shape`] duplicates [`expr_to_pattern`]'s case analysis, so
    /// it is checked against it on a corpus covering every arm of both — every
    /// `Expr` constructor that converts, every one that does not, and the two
    /// conditional cases (a float literal, and a record expression with a
    /// module part).
    #[test]
    fn is_pattern_shape_agrees_with_is_pattern() {
        use crate::common::{default_named_arg, unnamed, KwRange};
        let x = || Expr::Ident(Box::new(QName::QName(name::simple_name("x"))));
        let bad = || Expr::QuoteTerm(Range::None);

        let corpus: Vec<Expr> = vec![
            // Converts.
            x(),
            und(1, 2),
            Expr::Absurd(Range::None),
            Expr::Quote(Range::None),
            Expr::Ellipsis(Range::None),
            Expr::Lit(Range::None, Box::new(Literal::LitNat(1u32.into()))),
            Expr::Paren(Range::None, Box::new(x())),
            Expr::Dot(KwRange::default(), Box::new(bad())),
            Expr::As(
                Range::None,
                Box::new(As {
                    name: name::simple_name("y"),
                    expr: x(),
                }),
            ),
            Expr::HiddenArg(Range::None, Box::new(unnamed(x()))),
            Expr::InstanceArg(Range::None, Box::new(unnamed(x()))),
            raw_app(List1::cons(x(), vec![und(1, 2)])),
            Expr::App(
                Range::None,
                Box::new(App {
                    fun: x(),
                    arg: default_named_arg(x()),
                }),
            ),
            Expr::Equal(
                Range::None,
                Box::new(Equal { lhs: x(), rhs: x() }),
            ),
            Expr::WithApp(
                Range::None,
                Box::new(WithApp {
                    head: x(),
                    alternatives: List1::singleton(x()),
                }),
            ),
            Expr::Rec(
                KwRange::default(),
                Box::new(Rec {
                    range: Range::None,
                    assignments: vec![RecordAssignment::FieldAssignment(FieldAssignment {
                        name: name::simple_name("f"),
                        expr: x(),
                    })]
                    .into_boxed_slice(),
                }),
            ),
            // Does not convert.
            bad(),
            // A float literal is rejected even though `Lit` converts.
            Expr::Lit(Range::None, Box::new(Literal::LitFloat(1.5))),
            // A record expression with a module part is rejected even though
            // `Rec` converts.
            Expr::Rec(
                KwRange::default(),
                Box::new(Rec {
                    range: Range::None,
                    assignments: vec![RecordAssignment::ModuleAssignment(ModuleAssignment {
                        qname: QName::QName(name::simple_name("M")),
                        expr: Box::new([]),
                        import_dir: ImportDirective::default(),
                    })]
                    .into_boxed_slice(),
                }),
            ),
            // Failure propagates out of every recursive position.
            Expr::Paren(Range::None, Box::new(bad())),
            Expr::App(
                Range::None,
                Box::new(App {
                    fun: bad(),
                    arg: default_named_arg(x()),
                }),
            ),
            Expr::App(
                Range::None,
                Box::new(App {
                    fun: x(),
                    arg: default_named_arg(bad()),
                }),
            ),
            Expr::As(
                Range::None,
                Box::new(As {
                    name: name::simple_name("y"),
                    expr: bad(),
                }),
            ),
            Expr::HiddenArg(Range::None, Box::new(unnamed(bad()))),
            Expr::InstanceArg(Range::None, Box::new(unnamed(bad()))),
            raw_app(List1::cons(x(), vec![bad()])),
            Expr::WithApp(
                Range::None,
                Box::new(WithApp {
                    head: x(),
                    alternatives: List1::singleton(bad()),
                }),
            ),
            Expr::Rec(
                KwRange::default(),
                Box::new(Rec {
                    range: Range::None,
                    assignments: vec![RecordAssignment::FieldAssignment(FieldAssignment {
                        name: name::simple_name("f"),
                        expr: bad(),
                    })]
                    .into_boxed_slice(),
                }),
            ),
        ];

        for e in corpus {
            assert_eq!(
                is_pattern_shape(&e),
                is_pattern(e.clone()).is_some(),
                "disagreement on {e:?}"
            );
        }
    }

    #[test]
    fn list2_rejects_short_lists() {
        assert!(List2::from_vec(vec![und(1, 2)]).is_none());
        assert!(List2::from_vec(vec![und(1, 2), und(3, 4)]).is_some());
        assert!(List2::new(und(1, 2), und(3, 4), vec![]).invariant());
    }

    #[test]
    fn raw_app_collapses_singletons() {
        let e = raw_app(List1::singleton(und(1, 2)));
        assert!(matches!(e, Expr::Underscore(..)));
        let e = raw_app(List1::cons(und(1, 2), vec![und(3, 4)]));
        assert!(matches!(e, Expr::RawApp(..)));
    }

    #[test]
    fn raw_app_range_spans_its_arguments() {
        let e = raw_app(List1::cons(und(1, 2), vec![und(5, 7)]));
        assert_eq!(e.range().to_interval().map(|i| i.start.pos), Some(1));
        assert_eq!(e.range().to_interval().map(|i| i.end.pos), Some(7));
    }

    #[test]
    fn pi_range_fuses_telescope_and_body() {
        let tel = List1::singleton(TypedBinding::TLet(
            r(1, 3),
            List1::singleton(Declaration::Opaque(KwRange::default(), Box::new([]))),
        ));
        let e = Expr::Pi(tel, Box::new(und(8, 9)));
        let iv = e.range().to_interval().expect("non-empty");
        assert_eq!((iv.start.pos, iv.end.pos), (1, 9));
    }

    #[test]
    fn kill_range_erases_ranges() {
        let e = raw_app(List1::cons(und(1, 2), vec![und(3, 4)])).kill_range();
        assert!(e.range().is_none());
        match e {
            Expr::RawApp(_, es) => assert!(es.iter().all(|e| e.range().is_none())),
            _ => panic!("expected RawApp"),
        }
    }

    #[test]
    fn app_view_flattens_raw_apps() {
        let e = raw_app(List1::cons(und(1, 2), vec![und(3, 4), und(5, 6)]));
        let v = e.app_view();
        assert_eq!(v.args.len(), 2);
        assert!(matches!(v.head, Expr::Underscore(..)));
    }

    #[test]
    fn app_view_round_trips_through_raw_app() {
        let e = raw_app(List1::cons(und(1, 2), vec![und(3, 4), und(5, 6)]));
        let back = e.clone().app_view().un_app_view();
        assert_eq!(e, back);
    }

    #[test]
    fn is_single_identifier_p_sees_through_parens() {
        let p = Pattern::ParenP(r(1, 5), Box::new(Pattern::WildP(r(2, 3))));
        assert!(is_single_identifier_p(&p).is_some());
        let p = Pattern::AbsurdP(r(1, 2));
        assert!(is_single_identifier_p(&p).is_none());
    }

    #[test]
    fn remove_paren_p_strips_all_layers() {
        let p = Pattern::ParenP(
            r(1, 9),
            Box::new(Pattern::ParenP(r(2, 8), Box::new(Pattern::WildP(r(3, 4))))),
        );
        assert!(matches!(remove_paren_p(p), Pattern::WildP(_)));
    }

    #[test]
    fn is_absurd_p_reports_hiding() {
        let p = Pattern::AbsurdP(r(1, 2));
        assert_eq!(is_absurd_p(&p).map(|x| x.1), Some(Hiding::NotHidden));
        let p = Pattern::ParenP(r(1, 4), Box::new(Pattern::AbsurdP(r(2, 3))));
        assert_eq!(is_absurd_p(&p).map(|x| x.1), Some(Hiding::NotHidden));
        assert!(is_absurd_p(&Pattern::WildP(r(1, 2))).is_none());
    }

    #[test]
    fn expr_to_pattern_with_holes_is_total() {
        // `quoteTerm` is not a pattern, so it becomes a wildcard.
        let p = expr_to_pattern_with_holes(Expr::QuoteTerm(r(1, 2)));
        assert!(matches!(p, Pattern::WildP(_)));
        assert!(is_pattern(Expr::QuoteTerm(r(1, 2))).is_none());
    }

    #[test]
    fn block_declaration_ranges_fuse_keyword_and_body() {
        // `Opaque` fuses the keyword with the block ...
        let inner = Declaration::Unfolding(KwRange::default(), Box::new([]));
        let d = Declaration::Opaque(
            crate::common::kw_range(&r(1, 7)),
            vec![Declaration::Pragma(Box::new(Pragma::CatchallPragma(r(9, 20))))]
                .into_boxed_slice(),
        );
        let iv = d.range().to_interval().expect("non-empty");
        assert_eq!((iv.start.pos, iv.end.pos), (1, 20));
        // ... whereas `InstanceB`, as upstream, is the keyword alone.
        let d = Declaration::InstanceB(
            crate::common::kw_range(&r(1, 9)),
            vec![inner].into_boxed_slice(),
        );
        let iv = d.range().to_interval().expect("non-empty");
        assert_eq!((iv.start.pos, iv.end.pos), (1, 9));
    }

    #[test]
    fn observe_relevance_reads_the_dots_off_an_expression() {
        let (rel, e) = observe_relevance(Expr::Dot(
            crate::common::kw_range(&r(1, 2)),
            Box::new(und(2, 3)),
        ));
        assert!(matches!(rel, Relevance::Irrelevant(OriginIrrelevant::OIrrDot(_))));
        assert!(matches!(e, Expr::Underscore(..)));

        let (rel, e) = observe_relevance(Expr::DoubleDot(
            crate::common::kw_range(&r(1, 3)),
            Box::new(und(3, 4)),
        ));
        assert!(matches!(
            rel,
            Relevance::ShapeIrrelevant(OriginShapeIrrelevant::OShIrrDotDot(_))
        ));
        // An expression with no modifier is relevant and visible.
        let a = observe_modifiers(e);
        assert_eq!(a.get_hiding(), Hiding::NotHidden);
        assert!(matches!(
            a.get_relevance(),
            Relevance::Relevant(OriginRelevant::ORelInferred)
        ));
    }

    /// `Fail/TelescopingLetDataRecord.agda`: `data D (A : Set) (let B = A) :
    /// … where …` puts a `TLet` among the parameters of a `data` that carries
    /// its signature and its definition at once.  Upstream's
    /// `parametersToDefParameters` has `__IMPOSSIBLE__` there, but never
    /// forces it — scope checking rejects the signature first.  We are
    /// strict, so the binding is dropped instead of aborting the process.
    #[test]
    fn a_let_among_data_parameters_is_dropped_not_fatal() {
        use crate::common::{default_named_arg, WithHiding};
        let bind = |s: &str| {
            LamBinding::DomainFull(Box::new(TypedBinding::TBind(
                Range::None,
                Box::new(TBind {
                    binders: List1::singleton(default_named_arg(Binder::from_name(
                        name::simple_name(s),
                    ))),
                    ty: und(1, 2),
                }),
            )))
        };
        let tlet = LamBinding::DomainFull(Box::new(TypedBinding::TLet(
            Range::None,
            List1::singleton(Declaration::Postulate(
                crate::common::kw_range(&Range::None),
                Box::new([]),
            )),
        )));
        let ps: Parameters = vec![bind("A"), tlet, bind("C")].into_boxed_slice();
        let out = parameters_to_def_parameters(ps);
        let names: Vec<String> = out
            .iter()
            .map(|WithHiding { thing, .. }| thing.thing.to_string())
            .collect();
        assert_eq!(names, vec!["A".to_owned(), "C".to_owned()]);
    }

    #[test]
    fn where_clause_null_is_about_the_keyword() {
        let w: WhereClause = WhereClause::NoWhere;
        assert!(w.is_empty());
        let w: WhereClause = WhereClause::AnyWhere(r(1, 2), Box::new([]));
        assert!(!w.is_empty(), "an empty `where` block is not null");
        assert_eq!(w.kind(), WhereClause_::AnyWhere_);
    }
}
