//! Mirrors `Agda.Syntax.Abstract.Views`: views on abstract expressions, the
//! generic expression traversal, and the collection of declared names.
//!
//! # The `ExprLike` traversal
//!
//! Upstream, `ExprLike` has one primitive method,
//!
//! ```haskell
//! recurseExpr :: Applicative m => (Expr -> m Expr -> m Expr) -> a -> m a
//! ```
//!
//! from which `foldExpr`, `traverseExpr` and `mapExpr` all fall out by
//! choosing the applicative: `Const m` gives the fold, `Identity` gives the
//! map, an arbitrary monad gives the traversal.  Rust cannot quantify over an
//! applicative, so that factoring is not available.
//!
//! This port therefore makes the two *derived* operations the primitives of
//! the trait — which is exactly what upstream's hand-written instances (for
//! `Expr`, `LamBinding`, `LetBinding`, `TypedBinding`, ...) already spell out
//! by hand anyway:
//!
//! * [`ExprLike::fold_expr`] — the `Const` instantiation.  The monoid becomes
//!   a `&mut dyn FnMut(&Expr)` sink that the caller accumulates into, so there
//!   is no allocation and no `Monoid` trait to invent.  It visits every
//!   subexpression **outside-in**, calling the sink on a node before its
//!   children, which is what `Const (f pre) <* post` computes.
//! * [`ExprLike::traverse_expr`] — the monadic instantiation, specialised to
//!   the failure monad `Result<_, E>`.  `E` is a free type parameter, so
//!   `Infallible` recovers `mapExpr` (provided as [`ExprLike::map_expr`]) and
//!   any error type recovers the fallible uses.  It rewrites every
//!   subexpression **inside-out**, applying the function to a node after its
//!   children, which is what `f =<< Con <$> trav ...` computes.
//!
//! A trait with per-type impls is used rather than an explicit visitor struct
//! because the traversal is *type-directed*: upstream's instance list includes
//! several generic containers (`Arg`, `Named`, `[]`, `List1`, `Maybe`, `(,)`,
//! `Either`, `FieldAssignment'`, `RewriteEqn'`) whose instances are parametric
//! in the element type.  A visitor would have to be monomorphised by hand for
//! each of those, and would lose the property that a new container type can
//! join the traversal by writing one impl.  The cost is that
//! [`ExprLike::traverse_expr`] is generic, so the trait is not object-safe;
//! nothing here needs `dyn ExprLike`.
//!
//! Every type upstream declares an `ExprLike` instance for has an impl here,
//! and the ones with an *empty* instance body (which upstream fills in from
//! `Traversable`) are written out explicitly.

use super::*;
use crate::scope::base::{con_kind_of_name, WithKind};
use std::convert::Infallible;

/* -------------------------------------------------------------------------- */
/* Application view                                                           */
/* -------------------------------------------------------------------------- */

/// An [`Expr`] viewed as an application: a head applied to a spine.
///
/// `AppView' arg` upstream.
///
/// Deviation: `args` is a `Vec`, not a `Box<[_]>`; the view is a transient
/// builder, not part of the stored tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AppView_<A> {
    pub head: Expr,
    pub args: Vec<NamedArg<A>>,
}

/// `type AppView = AppView' Expr`.
pub type AppView = AppView_<Expr>;

impl<A> AppView_<A> {
    /// `fmap`.
    pub fn map<B>(self, mut f: impl FnMut(A) -> B) -> AppView_<B> {
        AppView_ {
            head: self.head,
            args: self
                .args
                .into_iter()
                .map(|a| Arg {
                    info: a.info,
                    thing: Named {
                        name: a.thing.name,
                        thing: f(a.thing.thing),
                    },
                })
                .collect(),
        }
    }
}

/// `appView`: gather applications, exposing head and spine.
///
/// Notes, as upstream:
///
/// 1. Everything is an application, possibly of itself to zero arguments.
/// 2. If the returned head is a projection that came from a *postfix*
///    projection, the [`ArgInfo`] of the first argument may be wrong (Agda
///    issue #8300).  `x .f` is valid postfix syntax for `f {{x}}`, but this
///    view turns it into `f x`; the correct `f {{x}}` is produced by
///    `Agda.TypeChecking.Rules.Term.appViewM`.
pub fn app_view(e: Expr) -> AppView {
    app_view_(e).map(|(_, e)| e)
}

/// `appView'`: as [`app_view`], but keeping each argument's [`AppInfo`].
///
/// Deviation: iterative rather than recursive, so that a left-nested spine of
/// user-controlled depth cannot blow the stack.
pub fn app_view_(e: Expr) -> AppView_<(AppInfo, Expr)> {
    let mut args_rev: Vec<NamedArg<(AppInfo, Expr)>> = Vec::new();
    let mut cur = e;
    loop {
        match cur {
            Expr::ScopedExpr(s) => cur = s.expr,
            Expr::App(a) => {
                // A visible argument of the shape `.f`, with `f` a projection,
                // means the whole application was written postfix: the
                // projection becomes the head and the function becomes its
                // first argument.  Jesper, 2018-12-13: postfix projections are
                // never hidden.
                let postfix = if a.arg.get_hiding() == Hiding::NotHidden {
                    match strip_scope(&a.arg.thing.thing) {
                        Expr::Dot(d) => maybe_proj_turn_postfix_ref(&d.expr),
                        _ => None,
                    }
                } else {
                    None
                };
                let expr::App { info, fun, arg } = *a;
                if let Some(head) = postfix {
                    let mut args = vec![crate::common::default_named_arg((info, fun))];
                    args_rev.reverse();
                    args.append(&mut args_rev);
                    return AppView_ { head, args };
                }
                args_rev.push(Arg {
                    info: arg.info,
                    thing: Named {
                        name: arg.thing.name,
                        thing: (info, arg.thing.thing),
                    },
                });
                cur = fun;
            }
            head => {
                args_rev.reverse();
                return AppView_ {
                    head,
                    args: args_rev,
                };
            }
        }
    }
}

/// See through [`Expr::ScopedExpr`] wrappers without cloning.
fn strip_scope(e: &Expr) -> &Expr {
    let mut e = e;
    while let Expr::ScopedExpr(s) = e {
        e = &s.expr;
    }
    e
}

/// `maybeProjTurnPostfix`: is this a projection, and if so, what does it look
/// like written postfix?
pub fn maybe_proj_turn_postfix(e: &Expr) -> Option<(AmbiguousQName, Expr)> {
    match e {
        Expr::ScopedExpr(s) => maybe_proj_turn_postfix(&s.expr).map(|(x, inner)| {
            (
                x,
                Expr::ScopedExpr(Box::new(expr::ScopedExpr {
                    scope: s.scope.clone(),
                    expr: inner,
                })),
            )
        }),
        Expr::Proj(p) => Some((
            p.name.clone(),
            Expr::Proj(Box::new(expr::Proj {
                origin: ProjOrigin::ProjPostfix,
                name: p.name.clone(),
            })),
        )),
        _ => None,
    }
}

/// The second component of [`maybe_proj_turn_postfix`], which is all
/// [`app_view_`] needs.
fn maybe_proj_turn_postfix_ref(e: &Expr) -> Option<Expr> {
    maybe_proj_turn_postfix(e).map(|(_, e)| e)
}

/// `unAppView`.
pub fn un_app_view(v: AppView) -> Expr {
    v.args.into_iter().fold(v.head, |f, a| {
        Expr::App(Box::new(expr::App {
            info: default_app_info_(),
            fun: f,
            arg: a,
        }))
    })
}

/* -------------------------------------------------------------------------- */
/* Lambda and Pi views                                                        */
/* -------------------------------------------------------------------------- */

/// The collected plain lambdas of an expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LamView {
    pub bindings: Vec<LamBinding>,
    pub body: Expr,
}

/// `lamView`: collect plain lambdas, seeing through scope annotations.
pub fn lam_view(e: Expr) -> LamView {
    let mut bindings = Vec::new();
    let mut cur = e;
    loop {
        match cur {
            Expr::Lam(l) => {
                let expr::Lam {
                    info: _,
                    binding,
                    body,
                } = *l;
                bindings.push(binding);
                cur = body;
            }
            Expr::ScopedExpr(s) => cur = s.expr,
            body => return LamView { bindings, body },
        }
    }
}

/// The collected [`Expr::Pi`]s of an expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PiView {
    pub telescopes: Vec<(ExprInfo, Telescope1)>,
    pub body: Type,
}

/// `piView`: collect `Pi`s.  Unlike [`lam_view`] this does *not* see through
/// scope annotations, exactly as upstream.
pub fn pi_view(e: Expr) -> PiView {
    let mut telescopes = Vec::new();
    let mut cur = e;
    loop {
        match cur {
            Expr::Pi(p) => {
                let expr::Pi {
                    info,
                    telescope,
                    body,
                } = *p;
                telescopes.push((info, telescope));
                cur = body;
            }
            body => return PiView { telescopes, body },
        }
    }
}

/// `unPiView`.
pub fn un_pi_view(v: PiView) -> Expr {
    v.telescopes
        .into_iter()
        .rev()
        .fold(v.body, |body, (info, telescope)| {
            Expr::Pi(Box::new(expr::Pi {
                info,
                telescope,
                body,
            }))
        })
}

/// `asView`: gather the top-level as-patterns, exposing the pattern underneath.
pub fn as_view(p: Pattern) -> (Vec<Name>, Pattern) {
    let mut names = Vec::new();
    let mut cur = p;
    loop {
        match cur {
            Pattern::AsP(a) => {
                let pat::AsP { name, pattern, .. } = *a;
                names.push(name.into_un_bind());
                cur = pattern;
            }
            p => return (names, p),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Removing scope annotations                                                 */
/* -------------------------------------------------------------------------- */

/// `unScope`: remove the *top* [`Expr::ScopedExpr`] wrappers, and clear the
/// scope stored in a top-level meta.
pub fn un_scope(e: Expr) -> Expr {
    match e {
        Expr::ScopedExpr(s) => un_scope(s.expr),
        Expr::QuestionMark(mut q) => {
            q.info.scope = ScopeInfo::default();
            Expr::QuestionMark(q)
        }
        Expr::Underscore(mut i) => {
            i.scope = ScopeInfo::default();
            Expr::Underscore(i)
        }
        e => e,
    }
}

/// `deepUnscope`: remove [`Expr::ScopedExpr`] wrappers everywhere.
///
/// As upstream: this does not reach inside clauses, because the `ExprLike`
/// instance for clauses does not traverse their left-hand sides.
pub fn deep_unscope<A: ExprLike>(x: A) -> A {
    x.map_expr(&mut un_scope)
}

/// `deepUnscopeDecls` for a list.
pub fn deep_unscope_decls(ds: Vec<Declaration>) -> Vec<Declaration> {
    ds.into_iter()
        .flat_map(|d| deep_unscope_decl(d).into_vec())
        .collect()
}

/// `deepUnscopeDecls` for a non-empty list.
///
/// The result is non-empty: [`deep_unscope_decl`] never returns an empty list
/// and `ScopedDecl` wraps a non-empty list.
pub fn deep_unscope_decls1(ds: List1<Declaration>) -> List1<Declaration> {
    let v: Vec<Declaration> = ds
        .into_vec()
        .into_iter()
        .flat_map(|d| deep_unscope_decl(d).into_vec())
        .collect();
    List1::from_vec(v).expect("deepUnscopeDecls: non-empty in, non-empty out")
}

/// `deepUnscopeDecl`.
pub fn deep_unscope_decl(d: Declaration) -> List1<Declaration> {
    match d {
        Declaration::ScopedDecl(s) => deep_unscope_decls1(s.decls),
        Declaration::Mutual(m) => List1::singleton(Declaration::Mutual(Box::new(decl::Mutual {
            info: m.info,
            decls: deep_unscope_decls1(m.decls),
        }))),
        Declaration::Section(s) => {
            let decl::Section {
                range,
                erased,
                name,
                telescope,
                decls,
            } = *s;
            List1::singleton(Declaration::Section(Box::new(decl::Section {
                range,
                erased,
                name,
                telescope: deep_unscope(telescope),
                decls: deep_unscope_decls(decls.into_vec()).into_boxed_slice(),
            })))
        }
        Declaration::RecDef(r) => {
            let decl::RecDef {
                info,
                name,
                positivity_check,
                universe_check,
                eta,
                directives,
                params,
                ty,
                decls,
            } = *r;
            List1::singleton(Declaration::RecDef(Box::new(decl::RecDef {
                info,
                name,
                positivity_check,
                universe_check,
                eta,
                directives,
                params: deep_unscope(params),
                ty: deep_unscope(ty),
                decls: deep_unscope_decls(decls.into_vec()).into_boxed_slice(),
            })))
        }
        d => List1::singleton(deep_unscope(d)),
    }
}

/* -------------------------------------------------------------------------- */
/* The traversal                                                              */
/* -------------------------------------------------------------------------- */

/// `class ExprLike`: apply a rewriting to every subexpression, or visit every
/// subexpression.  See the module documentation for how this maps onto
/// upstream's `recurseExpr`.
pub trait ExprLike: Sized {
    /// `foldExpr`: visit every subexpression, a node before its children.
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr));

    /// `traverseExpr`: rewrite every subexpression, a node after its children.
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E>;

    /// `mapExpr`: [`ExprLike::traverse_expr`] in the identity monad.
    fn map_expr(self, f: &mut dyn FnMut(Expr) -> Expr) -> Self {
        match self.traverse_expr::<Infallible>(&mut |e| Ok(f(e))) {
            Ok(x) => x,
            Err(never) => match never {},
        }
    }
}

/// Collect every subexpression satisfying a predicate; the common shape of a
/// `foldExpr` use.
pub fn collect_exprs<A: ExprLike>(x: &A, mut p: impl FnMut(&Expr) -> bool) -> Vec<Expr> {
    let mut out = Vec::new();
    x.fold_expr(&mut |e| {
        if p(e) {
            out.push(e.clone())
        }
    });
    out
}

impl ExprLike for Expr {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        f(self);
        match self {
            Expr::Var(_)
            | Expr::Def_(_)
            | Expr::Proj(_)
            | Expr::Con(_)
            | Expr::PatternSyn(_)
            | Expr::Macro(_)
            | Expr::Lit(_)
            | Expr::QuestionMark(_)
            | Expr::Underscore(_)
            | Expr::AbsurdLam(_)
            | Expr::Quote(_)
            | Expr::QuoteTerm(_)
            | Expr::Unquote(_) => {}
            Expr::Dot(d) => d.expr.fold_expr(f),
            Expr::App(a) => {
                a.fun.fold_expr(f);
                a.arg.fold_expr(f);
            }
            Expr::WithApp(a) => {
                a.fun.fold_expr(f);
                a.args.fold_expr(f);
            }
            Expr::Lam(l) => {
                l.binding.fold_expr(f);
                l.body.fold_expr(f);
            }
            Expr::ExtendedLam(l) => l.clauses.fold_expr(f),
            Expr::Pi(p) => {
                p.telescope.fold_expr(f);
                p.body.fold_expr(f);
            }
            Expr::Generalized(g) => g.body.fold_expr(f),
            Expr::Fun(x) => {
                x.domain.fold_expr(f);
                x.codomain.fold_expr(f);
            }
            Expr::Let(l) => {
                l.bindings.fold_expr(f);
                l.body.fold_expr(f);
            }
            Expr::Rec(r) => r.assigns.fold_expr(f),
            Expr::RecUpdate(r) => {
                r.expr.fold_expr(f);
                r.assigns.fold_expr(f);
            }
            Expr::RecWhere(r) => {
                r.bindings.fold_expr(f);
                r.assigns.fold_expr(f);
            }
            Expr::RecUpdateWhere(r) => {
                r.expr.fold_expr(f);
                r.bindings.fold_expr(f);
                r.assigns.fold_expr(f);
            }
            Expr::ScopedExpr(s) => s.expr.fold_expr(f),
            Expr::Qualified(q) => q.expr.fold_expr(f),
            Expr::Highlighted(h) => h.expr.fold_expr(f),
            Expr::DontCare(e) => e.fold_expr(f),
        }
    }

    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Expr, E> {
        let rebuilt = match self {
            Expr::Var(_)
            | Expr::Def_(_)
            | Expr::Proj(_)
            | Expr::Con(_)
            | Expr::PatternSyn(_)
            | Expr::Macro(_)
            | Expr::Lit(_)
            | Expr::QuestionMark(_)
            | Expr::Underscore(_)
            | Expr::AbsurdLam(_)
            | Expr::Quote(_)
            | Expr::QuoteTerm(_)
            | Expr::Unquote(_) => self,
            Expr::Dot(d) => {
                let expr::Dot { info, expr } = *d;
                Expr::Dot(Box::new(expr::Dot {
                    info,
                    expr: expr.traverse_expr(f)?,
                }))
            }
            Expr::App(a) => {
                let expr::App { info, fun, arg } = *a;
                Expr::App(Box::new(expr::App {
                    info,
                    fun: fun.traverse_expr(f)?,
                    arg: arg.traverse_expr(f)?,
                }))
            }
            Expr::WithApp(a) => {
                let expr::WithApp { info, fun, args } = *a;
                Expr::WithApp(Box::new(expr::WithApp {
                    info,
                    fun: fun.traverse_expr(f)?,
                    args: args.traverse_expr(f)?,
                }))
            }
            Expr::Lam(l) => {
                let expr::Lam {
                    info,
                    binding,
                    body,
                } = *l;
                Expr::Lam(Box::new(expr::Lam {
                    info,
                    binding: binding.traverse_expr(f)?,
                    body: body.traverse_expr(f)?,
                }))
            }
            Expr::ExtendedLam(l) => {
                let expr::ExtendedLam {
                    info,
                    def_info,
                    erased,
                    name,
                    clauses,
                } = *l;
                Expr::ExtendedLam(Box::new(expr::ExtendedLam {
                    info,
                    def_info,
                    erased,
                    name,
                    clauses: clauses.traverse_expr(f)?,
                }))
            }
            Expr::Pi(p) => {
                let expr::Pi {
                    info,
                    telescope,
                    body,
                } = *p;
                Expr::Pi(Box::new(expr::Pi {
                    info,
                    telescope: telescope.traverse_expr(f)?,
                    body: body.traverse_expr(f)?,
                }))
            }
            Expr::Generalized(g) => {
                let expr::Generalized { names, body } = *g;
                Expr::Generalized(Box::new(expr::Generalized {
                    names,
                    body: body.traverse_expr(f)?,
                }))
            }
            Expr::Fun(x) => {
                let expr::Fun {
                    info,
                    domain,
                    codomain,
                } = *x;
                Expr::Fun(Box::new(expr::Fun {
                    info,
                    domain: domain.traverse_expr(f)?,
                    codomain: codomain.traverse_expr(f)?,
                }))
            }
            Expr::Let(l) => {
                let expr::Let {
                    info,
                    bindings,
                    body,
                } = *l;
                Expr::Let(Box::new(expr::Let {
                    info,
                    bindings: bindings.traverse_expr(f)?,
                    body: body.traverse_expr(f)?,
                }))
            }
            Expr::Rec(r) => {
                let expr::Rec { kw, info, assigns } = *r;
                Expr::Rec(Box::new(expr::Rec {
                    kw,
                    info,
                    assigns: assigns.traverse_expr(f)?,
                }))
            }
            Expr::RecUpdate(r) => {
                let expr::RecUpdate {
                    kw,
                    info,
                    expr,
                    assigns,
                } = *r;
                Expr::RecUpdate(Box::new(expr::RecUpdate {
                    kw,
                    info,
                    expr: expr.traverse_expr(f)?,
                    assigns: assigns.traverse_expr(f)?,
                }))
            }
            Expr::RecWhere(r) => {
                let expr::RecWhere {
                    kw,
                    info,
                    bindings,
                    assigns,
                } = *r;
                Expr::RecWhere(Box::new(expr::RecWhere {
                    kw,
                    info,
                    bindings: bindings.traverse_expr(f)?,
                    assigns: assigns.traverse_expr(f)?,
                }))
            }
            Expr::RecUpdateWhere(r) => {
                let expr::RecUpdateWhere {
                    kw,
                    info,
                    expr,
                    bindings,
                    assigns,
                } = *r;
                Expr::RecUpdateWhere(Box::new(expr::RecUpdateWhere {
                    kw,
                    info,
                    expr: expr.traverse_expr(f)?,
                    bindings: bindings.traverse_expr(f)?,
                    assigns: assigns.traverse_expr(f)?,
                }))
            }
            Expr::ScopedExpr(s) => {
                let expr::ScopedExpr { scope, expr } = *s;
                Expr::ScopedExpr(Box::new(expr::ScopedExpr {
                    scope,
                    expr: expr.traverse_expr(f)?,
                }))
            }
            Expr::Qualified(q) => {
                let expr::Qualified { module, expr } = *q;
                Expr::Qualified(Box::new(expr::Qualified {
                    module,
                    expr: expr.traverse_expr(f)?,
                }))
            }
            Expr::Highlighted(h) => {
                let expr::Highlighted { aspects, expr } = *h;
                Expr::Highlighted(Box::new(expr::Highlighted {
                    aspects,
                    expr: expr.traverse_expr(f)?,
                }))
            }
            Expr::DontCare(e) => Expr::DontCare(e.traverse_expr(f)?),
        };
        f(rebuilt)
    }
}

/* -- Containers ------------------------------------------------------------ */

impl<A: ExprLike> ExprLike for Box<A> {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        (**self).fold_expr(f)
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(Box::new((*self).traverse_expr(f)?))
    }
}

impl<A: ExprLike> ExprLike for Option<A> {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        if let Some(x) = self {
            x.fold_expr(f)
        }
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        match self {
            None => Ok(None),
            Some(x) => Ok(Some(x.traverse_expr(f)?)),
        }
    }
}

impl<A: ExprLike> ExprLike for Vec<A> {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        for x in self {
            x.fold_expr(f)
        }
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        self.into_iter().map(|x| x.traverse_expr(f)).collect()
    }
}

impl<A: ExprLike> ExprLike for Box<[A]> {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        for x in self.iter() {
            x.fold_expr(f)
        }
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        let v: Result<Vec<A>, E> = self.into_vec().into_iter().map(|x| x.traverse_expr(f)).collect();
        Ok(v?.into_boxed_slice())
    }
}

impl<A: ExprLike> ExprLike for List1<A> {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        for x in self.iter() {
            x.fold_expr(f)
        }
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        let v: Result<Vec<A>, E> = self.into_vec().into_iter().map(|x| x.traverse_expr(f)).collect();
        Ok(List1::from_vec(v?).expect("traverse preserves length"))
    }
}

impl<A: ExprLike, B: ExprLike> ExprLike for (A, B) {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        self.0.fold_expr(f);
        self.1.fold_expr(f);
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok((self.0.traverse_expr(f)?, self.1.traverse_expr(f)?))
    }
}

impl<A: ExprLike> ExprLike for Arg<A> {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        self.thing.fold_expr(f)
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(Arg {
            info: self.info,
            thing: self.thing.traverse_expr(f)?,
        })
    }
}

impl<N, A: ExprLike> ExprLike for Named<N, A> {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        self.thing.fold_expr(f)
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(Named {
            name: self.name,
            thing: self.thing.traverse_expr(f)?,
        })
    }
}

impl<A: ExprLike> ExprLike for Ranged<A> {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        self.thing.fold_expr(f)
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(Ranged {
            range: self.range,
            thing: self.thing.traverse_expr(f)?,
        })
    }
}

impl<A: ExprLike> ExprLike for WithHiding<A> {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        self.thing.fold_expr(f)
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(WithHiding {
            hiding: self.hiding,
            thing: self.thing.traverse_expr(f)?,
        })
    }
}

impl<A: ExprLike> ExprLike for CTacticAttribute<A> {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        if let Some(r) = self.the_tactic_attribute() {
            r.thing.fold_expr(f)
        }
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        match self.0 {
            None => Ok(CTacticAttribute(None)),
            Some(r) => Ok(CTacticAttribute(Some(Box::new((*r).traverse_expr(f)?)))),
        }
    }
}

impl<A: ExprLike> ExprLike for FieldAssignment<A> {
    /// Upstream: `recurseExpr = exprFieldA . recurseExpr` — only the
    /// expression half of the assignment is traversed.
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        self.expr.fold_expr(f)
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(FieldAssignment {
            name: self.name,
            expr: self.expr.traverse_expr(f)?,
        })
    }
}

/// Upstream's `instance (ExprLike a, ExprLike b) => ExprLike (Either a b)`,
/// specialised to the one instantiation that occurs: a record assignment.
impl ExprLike for RecordAssign {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        match self {
            RecordAssign::Field(a) => a.fold_expr(f),
            RecordAssign::Module(m, _) => m.fold_expr(f),
        }
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(match self {
            RecordAssign::Field(a) => RecordAssign::Field(a.traverse_expr(f)?),
            RecordAssign::Module(m, xs) => RecordAssign::Module(m.traverse_expr(f)?, xs),
        })
    }
}

/// `instance ExprLike Void where recurseExpr f = absurd`.
impl ExprLike for Infallible {
    fn fold_expr(&self, _f: &mut dyn FnMut(&Expr)) {
        match *self {}
    }
    fn traverse_expr<E>(self, _f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        match self {}
    }
}

/* -- Leaves ---------------------------------------------------------------- */

macro_rules! expr_like_leaf {
    ($($t:ty),* $(,)?) => {$(
        impl ExprLike for $t {
            fn fold_expr(&self, _f: &mut dyn FnMut(&Expr)) {}
            fn traverse_expr<E>(self, _f: &mut dyn FnMut(Expr) -> Result<Expr, E>)
                -> Result<Self, E> { Ok(self) }
        }
    )*};
}

expr_like_leaf!(BindName, ModuleName, QName);

/* -- Abstract syntax ------------------------------------------------------- */

impl ExprLike for LamBinding {
    /// Note, as upstream: the *binder* of a `DomainFree` is not traversed, so
    /// an expression inside a binder's pattern is not reached.
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        match self {
            LamBinding::DomainFree(b) => b.tactic.fold_expr(f),
            LamBinding::DomainFull(b) => b.fold_expr(f),
        }
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(match self {
            LamBinding::DomainFree(b) => {
                let binding::DomainFree { tactic, binder } = *b;
                LamBinding::DomainFree(Box::new(binding::DomainFree {
                    tactic: tactic.traverse_expr(f)?,
                    binder,
                }))
            }
            LamBinding::DomainFull(b) => LamBinding::DomainFull(b.traverse_expr(f)?),
        })
    }
}

impl ExprLike for GeneralizeTelescope {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        self.telescope.fold_expr(f)
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(GeneralizeTelescope {
            vars: self.vars,
            telescope: self.telescope.traverse_expr(f)?,
        })
    }
}

impl ExprLike for DataDefParams {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        self.params.fold_expr(f)
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(DataDefParams {
            generalized_params: self.generalized_params,
            params: self.params.traverse_expr(f)?,
        })
    }
}

impl ExprLike for TypedBindingInfo {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        self.tactic.fold_expr(f)
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(TypedBindingInfo {
            tactic: self.tactic.traverse_expr(f)?,
            finite: self.finite,
        })
    }
}

impl ExprLike for TypedBinding {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        match self {
            TypedBinding::TBind(b) => {
                b.info.fold_expr(f);
                b.ty.fold_expr(f);
            }
            TypedBinding::TLet(b) => b.bindings.fold_expr(f),
        }
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(match self {
            TypedBinding::TBind(b) => {
                let binding::TBind {
                    range,
                    info,
                    names,
                    ty,
                } = *b;
                TypedBinding::TBind(Box::new(binding::TBind {
                    range,
                    info: info.traverse_expr(f)?,
                    names,
                    ty: ty.traverse_expr(f)?,
                }))
            }
            TypedBinding::TLet(b) => {
                let binding::TLet { range, bindings } = *b;
                TypedBinding::TLet(Box::new(binding::TLet {
                    range,
                    bindings: bindings.traverse_expr(f)?,
                }))
            }
        })
    }
}

impl ExprLike for LetBinding {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        match self {
            LetBinding::LetBind(b) => {
                b.ty.fold_expr(f);
                b.body.fold_expr(f);
            }
            LetBinding::LetAxiom(b) => b.ty.fold_expr(f),
            LetBinding::LetPatBind(b) => {
                b.pattern.fold_expr(f);
                b.body.fold_expr(f);
            }
            LetBinding::LetApply(_) | LetBinding::LetOpen(_) => {}
        }
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(match self {
            LetBinding::LetBind(b) => {
                let binding::LetBind {
                    info,
                    arg_info,
                    name,
                    ty,
                    body,
                } = *b;
                LetBinding::LetBind(Box::new(binding::LetBind {
                    info,
                    arg_info,
                    name,
                    ty: ty.traverse_expr(f)?,
                    body: body.traverse_expr(f)?,
                }))
            }
            LetBinding::LetAxiom(b) => {
                let binding::LetAxiom {
                    info,
                    arg_info,
                    name,
                    ty,
                } = *b;
                LetBinding::LetAxiom(Box::new(binding::LetAxiom {
                    info,
                    arg_info,
                    name,
                    ty: ty.traverse_expr(f)?,
                }))
            }
            LetBinding::LetPatBind(b) => {
                let binding::LetPatBind {
                    info,
                    arg_info,
                    pattern,
                    body,
                } = *b;
                LetBinding::LetPatBind(Box::new(binding::LetPatBind {
                    info,
                    arg_info,
                    pattern: pattern.traverse_expr(f)?,
                    body: body.traverse_expr(f)?,
                }))
            }
            b @ (LetBinding::LetApply(_) | LetBinding::LetOpen(_)) => b,
        })
    }
}

/// `instance ExprLike a => ExprLike (Pattern' a)`, whose upstream body is
/// empty and therefore uses `Traversable (Pattern' _)`: the traversal reaches
/// exactly the embedded dot-pattern expressions.
impl<A: ExprLike> ExprLike for Pattern<A> {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        match self {
            Pattern::VarP(_)
            | Pattern::ProjP(_)
            | Pattern::WildP(_)
            | Pattern::AbsurdP(_)
            | Pattern::LitP(_) => {}
            Pattern::ConP(p) => p.args.fold_expr(f),
            Pattern::DefP(p) => p.args.fold_expr(f),
            Pattern::AsP(p) => p.pattern.fold_expr(f),
            Pattern::DotP(p) => p.expr.fold_expr(f),
            Pattern::PatternSynP(p) => p.args.fold_expr(f),
            Pattern::RecP(p) => p.fields.fold_expr(f),
            Pattern::EqualP(p) => p.equations.fold_expr(f),
            Pattern::WithP(p) => p.pattern.fold_expr(f),
        }
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(match self {
            p @ (Pattern::VarP(_)
            | Pattern::ProjP(_)
            | Pattern::WildP(_)
            | Pattern::AbsurdP(_)
            | Pattern::LitP(_)) => p,
            Pattern::ConP(p) => {
                let pat::ConP { info, name, args } = *p;
                Pattern::ConP(Box::new(pat::ConP {
                    info,
                    name,
                    args: args.traverse_expr(f)?,
                }))
            }
            Pattern::DefP(p) => {
                let pat::DefP { info, name, args } = *p;
                Pattern::DefP(Box::new(pat::DefP {
                    info,
                    name,
                    args: args.traverse_expr(f)?,
                }))
            }
            Pattern::AsP(p) => {
                let pat::AsP {
                    info,
                    name,
                    pattern,
                } = *p;
                Pattern::AsP(Box::new(pat::AsP {
                    info,
                    name,
                    pattern: pattern.traverse_expr(f)?,
                }))
            }
            Pattern::DotP(p) => {
                let pat::DotP { info, expr } = *p;
                Pattern::DotP(Box::new(pat::DotP {
                    info,
                    expr: expr.traverse_expr(f)?,
                }))
            }
            Pattern::PatternSynP(p) => {
                let pat::PatternSynP { info, name, args } = *p;
                Pattern::PatternSynP(Box::new(pat::PatternSynP {
                    info,
                    name,
                    args: args.traverse_expr(f)?,
                }))
            }
            Pattern::RecP(p) => {
                let pat::RecP { kw, info, fields } = *p;
                Pattern::RecP(Box::new(pat::RecP {
                    kw,
                    info,
                    fields: fields.traverse_expr(f)?,
                }))
            }
            Pattern::EqualP(p) => {
                let pat::EqualP { info, equations } = *p;
                Pattern::EqualP(Box::new(pat::EqualP {
                    info,
                    equations: equations.traverse_expr(f)?,
                }))
            }
            Pattern::WithP(p) => {
                let pat::WithP { info, pattern } = *p;
                Pattern::WithP(Box::new(pat::WithP {
                    info,
                    pattern: pattern.traverse_expr(f)?,
                }))
            }
        })
    }
}

impl<Lhs: ExprLike> ExprLike for Clause<Lhs> {
    /// Note, as upstream: `clauseStrippedPats` is *not* traversed.
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        self.lhs.fold_expr(f);
        self.rhs.fold_expr(f);
        self.where_decls.fold_expr(f);
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(Clause {
            lhs: self.lhs.traverse_expr(f)?,
            stripped_pats: self.stripped_pats,
            rhs: self.rhs.traverse_expr(f)?,
            where_decls: self.where_decls.traverse_expr(f)?,
            catchall: self.catchall,
        })
    }
}

impl ExprLike for RHS {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        match self {
            RHS::AbsurdRHS => {}
            RHS::RHS(r) => r.expr.fold_expr(f),
            RHS::WithRHS(r) => {
                r.exprs.fold_expr(f);
                r.clauses.fold_expr(f);
            }
            RHS::RewriteRHS(r) => {
                r.eqns.fold_expr(f);
                r.rhs.fold_expr(f);
                r.where_decls.fold_expr(f);
            }
        }
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(match self {
            RHS::AbsurdRHS => RHS::AbsurdRHS,
            RHS::RHS(r) => {
                let rhs::Rhs { expr, concrete } = *r;
                RHS::RHS(Box::new(rhs::Rhs {
                    expr: expr.traverse_expr(f)?,
                    concrete,
                }))
            }
            RHS::WithRHS(r) => {
                let rhs::WithRHS {
                    name,
                    exprs,
                    clauses,
                } = *r;
                RHS::WithRHS(Box::new(rhs::WithRHS {
                    name,
                    exprs: exprs.traverse_expr(f)?,
                    clauses: clauses.traverse_expr(f)?,
                }))
            }
            RHS::RewriteRHS(r) => {
                let rhs::RewriteRHS {
                    eqns,
                    stripped_pats,
                    rhs,
                    where_decls,
                } = *r;
                RHS::RewriteRHS(Box::new(rhs::RewriteRHS {
                    eqns: eqns.traverse_expr(f)?,
                    stripped_pats,
                    rhs: rhs.traverse_expr(f)?,
                    where_decls: where_decls.traverse_expr(f)?,
                }))
            }
        })
    }
}

impl<Qn: ExprLike, Nm, P: ExprLike, E2: ExprLike> ExprLike for CommonRewriteEqn<Qn, Nm, P, E2> {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        match self {
            CommonRewriteEqn::Rewrite(es) => es.fold_expr(f),
            CommonRewriteEqn::Invert(qn, pes) => {
                qn.fold_expr(f);
                pes.fold_expr(f);
            }
            CommonRewriteEqn::LeftLet(pes) => pes.fold_expr(f),
        }
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(match self {
            CommonRewriteEqn::Rewrite(es) => CommonRewriteEqn::Rewrite(es.traverse_expr(f)?),
            CommonRewriteEqn::Invert(qn, pes) => {
                CommonRewriteEqn::Invert(qn.traverse_expr(f)?, pes.traverse_expr(f)?)
            }
            CommonRewriteEqn::LeftLet(pes) => CommonRewriteEqn::LeftLet(pes.traverse_expr(f)?),
        })
    }
}

impl ExprLike for WhereDeclarations {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        self.decls.fold_expr(f)
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(WhereDeclarations {
            module: self.module,
            anywhere: self.anywhere,
            decls: self.decls.traverse_expr(f)?,
        })
    }
}

impl ExprLike for ModuleApplication {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        if let ModuleApplication::SectionApp(a) = self {
            a.telescope.fold_expr(f);
            a.args.fold_expr(f);
        }
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(match self {
            ModuleApplication::SectionApp(a) => {
                let SectionApp {
                    telescope,
                    module,
                    args,
                } = *a;
                ModuleApplication::SectionApp(Box::new(SectionApp {
                    telescope: telescope.traverse_expr(f)?,
                    module: module.traverse_expr(f)?,
                    args: args.traverse_expr(f)?,
                }))
            }
            m @ ModuleApplication::RecordModuleInstance(_) => m,
        })
    }
}

impl ExprLike for Pragma {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        if let Pragma::DisplayPragma(d) = self {
            d.pats.fold_expr(f);
            d.expr.fold_expr(f);
        }
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(match self {
            Pragma::DisplayPragma(d) => {
                let DisplayPragma { name, pats, expr } = *d;
                Pragma::DisplayPragma(Box::new(DisplayPragma {
                    name,
                    pats: pats.traverse_expr(f)?,
                    expr: expr.traverse_expr(f)?,
                }))
            }
            p => p,
        })
    }
}

impl ExprLike for LHS {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        self.core.fold_expr(f)
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(LHS {
            info: self.info,
            core: self.core.traverse_expr(f)?,
        })
    }
}

impl ExprLike for SpineLHS {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        self.pats.fold_expr(f)
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(SpineLHS {
            info: self.info,
            def_name: self.def_name,
            pats: self.pats.traverse_expr(f)?,
        })
    }
}

/// As for `Pattern'`, upstream's instance body is empty and the traversal is
/// the derived `Traversable (LHSCore' _)`.
impl<A: ExprLike> ExprLike for LHSCore<A> {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        match self {
            LHSCore::LHSHead { pats, .. } => pats.fold_expr(f),
            LHSCore::LHSProj { focus, pats, .. } => {
                focus.fold_expr(f);
                pats.fold_expr(f);
            }
            LHSCore::LHSWith {
                head,
                with_patterns,
                pats,
            } => {
                head.fold_expr(f);
                with_patterns.fold_expr(f);
                pats.fold_expr(f);
            }
        }
    }
    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(match self {
            LHSCore::LHSHead { def_name, pats } => LHSCore::LHSHead {
                def_name,
                pats: pats.traverse_expr(f)?,
            },
            LHSCore::LHSProj {
                destructor,
                focus,
                pats,
            } => LHSCore::LHSProj {
                destructor,
                focus: focus.traverse_expr(f)?,
                pats: pats.traverse_expr(f)?,
            },
            LHSCore::LHSWith {
                head,
                with_patterns,
                pats,
            } => LHSCore::LHSWith {
                head: head.traverse_expr(f)?,
                with_patterns: with_patterns.traverse_expr(f)?,
                pats: pats.traverse_expr(f)?,
            },
        })
    }
}

impl ExprLike for Declaration {
    fn fold_expr(&self, f: &mut dyn FnMut(&Expr)) {
        match self {
            Declaration::Axiom(d) => d.ty.fold_expr(f),
            Declaration::Generalize(d) => d.ty.fold_expr(f),
            Declaration::Field(d) => d.ty.fold_expr(f),
            Declaration::Primitive(d) => d.ty.fold_expr(f),
            Declaration::Mutual(d) => d.decls.fold_expr(f),
            Declaration::Section(d) => {
                d.telescope.fold_expr(f);
                d.decls.fold_expr(f);
            }
            Declaration::Apply(d) => d.application.fold_expr(f),
            Declaration::Import(_) | Declaration::Open(_) => {}
            Declaration::Pragma(d) => d.pragma.fold_expr(f),
            Declaration::FunDef(d) => d.clauses.fold_expr(f),
            Declaration::DataSig(d) => {
                d.telescope.fold_expr(f);
                d.ty.fold_expr(f);
            }
            Declaration::DataDef(d) => {
                d.params.fold_expr(f);
                d.constructors.fold_expr(f);
            }
            Declaration::RecSig(d) => {
                d.telescope.fold_expr(f);
                d.ty.fold_expr(f);
            }
            Declaration::RecDef(d) => {
                d.params.fold_expr(f);
                d.ty.fold_expr(f);
                d.decls.fold_expr(f);
            }
            Declaration::PatternSynDef(d) => d.pattern.fold_expr(f),
            Declaration::UnquoteDecl(d) => d.expr.fold_expr(f),
            Declaration::UnquoteDef(d) => d.expr.fold_expr(f),
            Declaration::UnquoteData(d) => d.expr.fold_expr(f),
            Declaration::ScopedDecl(d) => d.decls.fold_expr(f),
            Declaration::UnfoldingDecl(d) => d.names.fold_expr(f),
        }
    }

    fn traverse_expr<E>(self, f: &mut dyn FnMut(Expr) -> Result<Expr, E>) -> Result<Self, E> {
        Ok(match self {
            Declaration::Axiom(d) => {
                let decl::Axiom {
                    kind,
                    info,
                    arg_info,
                    polarities,
                    name,
                    ty,
                } = *d;
                Declaration::Axiom(Box::new(decl::Axiom {
                    kind,
                    info,
                    arg_info,
                    polarities,
                    name,
                    ty: ty.traverse_expr(f)?,
                }))
            }
            Declaration::Generalize(d) => {
                let decl::Generalize {
                    vars,
                    info,
                    arg_info,
                    name,
                    ty,
                } = *d;
                Declaration::Generalize(Box::new(decl::Generalize {
                    vars,
                    info,
                    arg_info,
                    name,
                    ty: ty.traverse_expr(f)?,
                }))
            }
            Declaration::Field(d) => {
                let decl::Field { info, name, ty } = *d;
                Declaration::Field(Box::new(decl::Field {
                    info,
                    name,
                    ty: ty.traverse_expr(f)?,
                }))
            }
            Declaration::Primitive(d) => {
                let decl::Primitive { info, name, ty } = *d;
                Declaration::Primitive(Box::new(decl::Primitive {
                    info,
                    name,
                    ty: ty.traverse_expr(f)?,
                }))
            }
            Declaration::Mutual(d) => {
                let decl::Mutual { info, decls } = *d;
                Declaration::Mutual(Box::new(decl::Mutual {
                    info,
                    decls: decls.traverse_expr(f)?,
                }))
            }
            Declaration::Section(d) => {
                let decl::Section {
                    range,
                    erased,
                    name,
                    telescope,
                    decls,
                } = *d;
                Declaration::Section(Box::new(decl::Section {
                    range,
                    erased,
                    name,
                    telescope: telescope.traverse_expr(f)?,
                    decls: decls.traverse_expr(f)?,
                }))
            }
            Declaration::Apply(d) => {
                let decl::Apply {
                    info,
                    erased,
                    name,
                    application,
                    copy_info,
                    directive,
                } = *d;
                Declaration::Apply(Box::new(decl::Apply {
                    info,
                    erased,
                    name,
                    application: application.traverse_expr(f)?,
                    copy_info,
                    directive,
                }))
            }
            d @ (Declaration::Import(_) | Declaration::Open(_)) => d,
            Declaration::Pragma(d) => {
                let decl::Pragma { range, pragma } = *d;
                Declaration::Pragma(Box::new(decl::Pragma {
                    range,
                    pragma: pragma.traverse_expr(f)?,
                }))
            }
            Declaration::FunDef(d) => {
                let decl::FunDef { info, name, clauses } = *d;
                Declaration::FunDef(Box::new(decl::FunDef {
                    info,
                    name,
                    clauses: clauses.traverse_expr(f)?,
                }))
            }
            Declaration::DataSig(d) => {
                let decl::DataSig {
                    info,
                    erased,
                    name,
                    telescope,
                    ty,
                } = *d;
                Declaration::DataSig(Box::new(decl::DataSig {
                    info,
                    erased,
                    name,
                    telescope: telescope.traverse_expr(f)?,
                    ty: ty.traverse_expr(f)?,
                }))
            }
            Declaration::DataDef(d) => {
                let decl::DataDef {
                    info,
                    name,
                    positivity_check,
                    universe_check,
                    params,
                    constructors,
                } = *d;
                Declaration::DataDef(Box::new(decl::DataDef {
                    info,
                    name,
                    positivity_check,
                    universe_check,
                    params: params.traverse_expr(f)?,
                    constructors: constructors.traverse_expr(f)?,
                }))
            }
            Declaration::RecSig(d) => {
                let decl::RecSig {
                    info,
                    erased,
                    name,
                    telescope,
                    ty,
                } = *d;
                Declaration::RecSig(Box::new(decl::RecSig {
                    info,
                    erased,
                    name,
                    telescope: telescope.traverse_expr(f)?,
                    ty: ty.traverse_expr(f)?,
                }))
            }
            Declaration::RecDef(d) => {
                let decl::RecDef {
                    info,
                    name,
                    positivity_check,
                    universe_check,
                    eta,
                    directives,
                    params,
                    ty,
                    decls,
                } = *d;
                Declaration::RecDef(Box::new(decl::RecDef {
                    info,
                    name,
                    positivity_check,
                    universe_check,
                    eta,
                    directives,
                    params: params.traverse_expr(f)?,
                    ty: ty.traverse_expr(f)?,
                    decls: decls.traverse_expr(f)?,
                }))
            }
            Declaration::PatternSynDef(d) => {
                let decl::PatternSynDef {
                    name,
                    params,
                    pattern,
                } = *d;
                Declaration::PatternSynDef(Box::new(decl::PatternSynDef {
                    name,
                    params,
                    pattern: pattern.traverse_expr(f)?,
                }))
            }
            Declaration::UnquoteDecl(d) => {
                let decl::UnquoteDecl {
                    mutual_info,
                    infos,
                    names,
                    expr,
                } = *d;
                Declaration::UnquoteDecl(Box::new(decl::UnquoteDecl {
                    mutual_info,
                    infos,
                    names,
                    expr: expr.traverse_expr(f)?,
                }))
            }
            Declaration::UnquoteDef(d) => {
                let decl::UnquoteDef { infos, names, expr } = *d;
                Declaration::UnquoteDef(Box::new(decl::UnquoteDef {
                    infos,
                    names,
                    expr: expr.traverse_expr(f)?,
                }))
            }
            Declaration::UnquoteData(d) => {
                let decl::UnquoteData {
                    infos,
                    name,
                    universe_check,
                    con_infos,
                    con_names,
                    expr,
                } = *d;
                Declaration::UnquoteData(Box::new(decl::UnquoteData {
                    infos,
                    name,
                    universe_check,
                    con_infos,
                    con_names,
                    expr: expr.traverse_expr(f)?,
                }))
            }
            Declaration::ScopedDecl(d) => {
                let decl::ScopedDecl { scope, decls } = *d;
                Declaration::ScopedDecl(Box::new(decl::ScopedDecl {
                    scope,
                    decls: decls.traverse_expr(f)?,
                }))
            }
            Declaration::UnfoldingDecl(d) => {
                let decl::UnfoldingDecl { range, names, id, parent, decls } = *d;
                Declaration::UnfoldingDecl(Box::new(decl::UnfoldingDecl {
                    range,
                    names: names.traverse_expr(f)?,
                    id,
                    parent,
                    decls,
                }))
            }
        })
    }
}

/* -------------------------------------------------------------------------- */
/* Getting all declared names                                                 */
/* -------------------------------------------------------------------------- */

/// `type KName = WithKind QName`.
pub type KName = WithKind<QName>;

/// `class DeclaredNames`: extract "all" the names declared in a
/// [`Declaration`].
///
/// Includes local modules and `where` clauses.  Excludes `open public`, `let`,
/// with-function names and extended lambdas.
///
/// # Deviation from the Haskell original
///
/// Upstream is polymorphic in the target `Collection KName m` (a `Set`, a
/// list, ...).  Here the collection becomes a `&mut dyn FnMut(KName)` sink, so
/// the caller picks the container; [`declared_names_set`] and
/// [`declared_names_vec`] are the two shapes actually used.
pub trait DeclaredNames {
    fn declared_names(&self, out: &mut dyn FnMut(KName));
}

/// [`DeclaredNames`] collected into a set.
pub fn declared_names_set<A: DeclaredNames>(x: &A) -> std::collections::BTreeSet<KName> {
    let mut s = std::collections::BTreeSet::new();
    x.declared_names(&mut |k| {
        s.insert(k);
    });
    s
}

/// [`DeclaredNames`] collected into a list, in traversal order.
pub fn declared_names_vec<A: DeclaredNames>(x: &A) -> Vec<KName> {
    let mut v = Vec::new();
    x.declared_names(&mut |k| v.push(k));
    v
}

fn kname(kind: KindOfName, name: &QName) -> KName {
    WithKind {
        kind,
        thing: name.clone(),
    }
}

impl<A: DeclaredNames> DeclaredNames for [A] {
    fn declared_names(&self, out: &mut dyn FnMut(KName)) {
        for x in self {
            x.declared_names(out)
        }
    }
}

impl<A: DeclaredNames> DeclaredNames for Box<[A]> {
    fn declared_names(&self, out: &mut dyn FnMut(KName)) {
        self[..].declared_names(out)
    }
}

impl<A: DeclaredNames> DeclaredNames for Vec<A> {
    fn declared_names(&self, out: &mut dyn FnMut(KName)) {
        self[..].declared_names(out)
    }
}

impl<A: DeclaredNames> DeclaredNames for List1<A> {
    fn declared_names(&self, out: &mut dyn FnMut(KName)) {
        self.as_slice().declared_names(out)
    }
}

impl<A: DeclaredNames> DeclaredNames for Option<A> {
    fn declared_names(&self, out: &mut dyn FnMut(KName)) {
        if let Some(x) = self {
            x.declared_names(out)
        }
    }
}

impl<A: DeclaredNames> DeclaredNames for Box<A> {
    fn declared_names(&self, out: &mut dyn FnMut(KName)) {
        (**self).declared_names(out)
    }
}

impl<A: DeclaredNames> DeclaredNames for Arg<A> {
    fn declared_names(&self, out: &mut dyn FnMut(KName)) {
        self.thing.declared_names(out)
    }
}

impl<N, A: DeclaredNames> DeclaredNames for Named<N, A> {
    fn declared_names(&self, out: &mut dyn FnMut(KName)) {
        self.thing.declared_names(out)
    }
}

impl<A: DeclaredNames> DeclaredNames for FieldAssignment<A> {
    fn declared_names(&self, out: &mut dyn FnMut(KName)) {
        self.expr.declared_names(out)
    }
}

impl<A: DeclaredNames, B: DeclaredNames> DeclaredNames for (A, B) {
    fn declared_names(&self, out: &mut dyn FnMut(KName)) {
        self.0.declared_names(out);
        self.1.declared_names(out);
    }
}

impl DeclaredNames for KName {
    fn declared_names(&self, out: &mut dyn FnMut(KName)) {
        out(self.clone())
    }
}

impl DeclaredNames for RecordDirectives {
    fn declared_names(&self, out: &mut dyn FnMut(KName)) {
        if let RecordConName::NamedRecCon(c) = &self.constructor {
            let k = match &self.inductive {
                None => KindOfName::ConName,
                Some(i) => con_kind_of_name(i.thing),
            };
            out(kname(k, c));
        }
    }
}

impl DeclaredNames for Declaration {
    fn declared_names(&self, out: &mut dyn FnMut(KName)) {
        use crate::common::IsMacro;
        match self {
            Declaration::Axiom(d) => {
                let k = match d.info.is_macro {
                    IsMacro::MacroDef => KindOfName::MacroName,
                    IsMacro::NotMacroDef => KindOfName::AxiomName,
                };
                out(kname(k, &d.name));
            }
            Declaration::Generalize(d) => out(kname(KindOfName::GeneralizeName, &d.name)),
            Declaration::Field(d) => out(kname(KindOfName::FldName, &d.name)),
            Declaration::Primitive(d) => out(kname(KindOfName::PrimName, &d.name)),
            Declaration::Mutual(d) => d.decls.declared_names(out),
            Declaration::DataSig(d) => out(kname(KindOfName::DataName, &d.name)),
            Declaration::DataDef(d) => {
                out(kname(KindOfName::DataName, &d.name));
                // Upstream: `foldMap con decls`, where `con` is
                // `__IMPOSSIBLE__` on anything but an `Axiom`.
                for c in d.constructors.iter() {
                    if let Declaration::Axiom(a) = c {
                        out(kname(KindOfName::ConName, &a.name));
                    }
                }
            }
            Declaration::RecSig(d) => out(kname(KindOfName::RecName, &d.name)),
            Declaration::RecDef(d) => {
                out(kname(KindOfName::RecName, &d.name));
                d.directives.declared_names(out);
                d.decls.declared_names(out);
            }
            Declaration::PatternSynDef(d) => out(kname(KindOfName::PatternSynName, &d.name)),
            // Could be a function or an axiom.
            Declaration::UnquoteDecl(d) => {
                for q in d.names.iter() {
                    out(kname(KindOfName::OtherDefName, q))
                }
            }
            // Cannot be an axiom.
            Declaration::UnquoteDef(d) => {
                for q in d.names.iter() {
                    out(kname(KindOfName::FunName, q))
                }
            }
            Declaration::UnquoteData(d) => {
                out(kname(KindOfName::DataName, &d.name));
                for q in d.con_names.iter() {
                    out(kname(KindOfName::ConName, q))
                }
            }
            Declaration::FunDef(d) => {
                out(kname(KindOfName::FunName, &d.name));
                d.clauses.declared_names(out);
            }
            Declaration::ScopedDecl(d) => d.decls.declared_names(out),
            Declaration::Section(d) => d.decls.declared_names(out),
            Declaration::Pragma(d) => d.pragma.declared_names(out),
            Declaration::Apply(_)
            | Declaration::Import(_)
            | Declaration::Open(_)
            | Declaration::UnfoldingDecl(_) => {}
        }
    }
}

impl DeclaredNames for Pragma {
    fn declared_names(&self, out: &mut dyn FnMut(KName)) {
        if let Pragma::BuiltinNoDefPragma(p) = self {
            out(kname(p.1, &p.2))
        }
    }
}

impl<Lhs> DeclaredNames for Clause<Lhs> {
    fn declared_names(&self, out: &mut dyn FnMut(KName)) {
        self.rhs.declared_names(out);
        self.where_decls.declared_names(out);
    }
}

impl DeclaredNames for WhereDeclarations {
    fn declared_names(&self, out: &mut dyn FnMut(KName)) {
        self.decls.declared_names(out)
    }
}

/// Note, as upstream: with-function names and extended-lambda names are *not*
/// collected, so right-hand sides contribute only through their sub-clauses.
impl DeclaredNames for RHS {
    fn declared_names(&self, out: &mut dyn FnMut(KName)) {
        match self {
            RHS::RHS(_) | RHS::AbsurdRHS => {}
            RHS::WithRHS(w) => w.clauses.declared_names(out),
            RHS::RewriteRHS(w) => {
                w.rhs.declared_names(out);
                w.where_decls.declared_names(out);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::test_support::*;
    use super::*;

    fn proj(s: &mut name::NameIdSupply, x: &str, o: ProjOrigin) -> Expr {
        Expr::Proj(Box::new(expr::Proj {
            origin: o,
            name: AmbiguousQName::unambiguous(qname(s, x)),
        }))
    }

    fn dot(e: Expr) -> Expr {
        Expr::Dot(Box::new(expr::Dot {
            info: crate::info::expr_no_range(),
            expr: e,
        }))
    }

    #[test]
    fn app_view_flattens_a_left_nested_spine() {
        let mut s = supply();
        let f = var(&mut s, "f");
        let a = var(&mut s, "a");
        let b = var(&mut s, "b");
        let e = app(app(f.clone(), a.clone()), b.clone());
        let v = app_view(e);
        assert_eq!(v.head, f);
        assert_eq!(v.args.len(), 2);
        assert_eq!(v.args[0].thing.thing, a);
        assert_eq!(v.args[1].thing.thing, b);
    }

    #[test]
    fn app_view_sees_through_scope_annotations() {
        let mut s = supply();
        let f = var(&mut s, "f");
        let a = var(&mut s, "a");
        let e = scoped(app(scoped(f.clone()), a.clone()));
        let v = app_view(e);
        assert_eq!(v.head, f);
        assert_eq!(v.args.len(), 1);
    }

    #[test]
    fn app_view_of_a_non_application_is_the_expression_itself() {
        let mut s = supply();
        let x = var(&mut s, "x");
        let v = app_view(x.clone());
        assert_eq!(v.head, x);
        assert!(v.args.is_empty());
    }

    #[test]
    fn app_view_turns_a_postfix_projection_into_the_head() {
        let mut s = supply();
        let x = var(&mut s, "x");
        let p = proj(&mut s, "fst", ProjOrigin::ProjPostfix);
        // `x .fst` parses as `App x (Dot (Proj fst))`.
        let e = app(x.clone(), dot(p.clone()));
        let v = app_view(e);
        match &v.head {
            Expr::Proj(q) => assert_eq!(q.origin, ProjOrigin::ProjPostfix),
            other => panic!("expected the projection as head, got {other:?}"),
        }
        assert_eq!(v.args.len(), 1);
        assert_eq!(v.args[0].thing.thing, x);

        // ... and the further arguments of `x .fst y` land after it.
        let y = var(&mut s, "y");
        let e = app(app(x.clone(), dot(p)), y.clone());
        let v = app_view(e);
        assert_eq!(v.args.len(), 2);
        assert_eq!(v.args[0].thing.thing, x);
        assert_eq!(v.args[1].thing.thing, y);
    }

    #[test]
    fn a_hidden_dotted_projection_is_not_turned_postfix() {
        let mut s = supply();
        let x = var(&mut s, "x");
        let p = dot(proj(&mut s, "fst", ProjOrigin::ProjPostfix));
        let mut arg = crate::common::default_named_arg(p);
        arg.set_hiding(Hiding::Hidden);
        let e = Expr::App(Box::new(expr::App {
            info: default_app_info_(),
            fun: x.clone(),
            arg,
        }));
        let v = app_view(e);
        assert_eq!(v.head, x);
        assert_eq!(v.args.len(), 1);
    }

    #[test]
    fn un_app_view_inverts_app_view_up_to_app_info() {
        let mut s = supply();
        let e = app(app(var(&mut s, "f"), var(&mut s, "a")), var(&mut s, "b"));
        let round = un_app_view(app_view(e.clone()));
        assert_eq!(round, e);
    }

    #[test]
    fn lam_view_collects_binders_through_scope_annotations() {
        let mut s = supply();
        let body = var(&mut s, "b");
        let inner = lam(&mut s, "y", body.clone());
        let e = lam(&mut s, "x", scoped(inner));
        let v = lam_view(e);
        assert_eq!(v.bindings.len(), 2);
        assert_eq!(v.body, body);
    }

    #[test]
    fn lam_view_of_a_non_lambda_binds_nothing() {
        let mut s = supply();
        let x = var(&mut s, "x");
        let v = lam_view(x.clone());
        assert!(v.bindings.is_empty());
        assert_eq!(v.body, x);
    }

    #[test]
    fn pi_view_round_trips() {
        let mut s = supply();
        let tel = List1::singleton(mk_t_bind(
            Range::None,
            List1::singleton(crate::common::default_named_arg(mk_binder_(name(
                &mut s, "x",
            )))),
            Expr::underscore(),
        ));
        let body = var(&mut s, "B");
        let e = Expr::Pi(Box::new(expr::Pi {
            info: crate::info::expr_no_range(),
            telescope: tel,
            body: body.clone(),
        }));
        let v = pi_view(e.clone());
        assert_eq!(v.telescopes.len(), 1);
        assert_eq!(v.body, body);
        assert_eq!(un_pi_view(pi_view(e.clone())), e);
    }

    #[test]
    fn as_view_peels_the_as_patterns() {
        let mut s = supply();
        let inner = var_p(&mut s, "p");
        let x = mk_bind_name(name(&mut s, "x"));
        let y = mk_bind_name(name(&mut s, "y"));
        let p = Pattern::AsP(Box::new(pat::AsP {
            info: crate::info::pat_no_range(),
            name: x.clone(),
            pattern: Pattern::AsP(Box::new(pat::AsP {
                info: crate::info::pat_no_range(),
                name: y.clone(),
                pattern: inner.clone(),
            })),
        }));
        let (ns, rest) = as_view(p);
        assert_eq!(ns.len(), 2);
        assert_eq!(&ns[0], x.un_bind());
        assert_eq!(&ns[1], y.un_bind());
        assert_eq!(rest, inner);
    }

    #[test]
    fn un_scope_clears_the_scope_of_a_top_level_meta() {
        let mut s = supply();
        let _ = &mut s;
        let e = scoped(scoped(Expr::underscore()));
        assert!(matches!(un_scope(e), Expr::Underscore(_)));
    }

    #[test]
    fn deep_unscope_removes_every_wrapper() {
        let mut s = supply();
        let e = scoped(app(scoped(var(&mut s, "f")), scoped(var(&mut s, "a"))));
        let e = deep_unscope(e);
        let mut scoped_nodes = 0;
        e.fold_expr(&mut |x| {
            if matches!(x, Expr::ScopedExpr(_)) {
                scoped_nodes += 1
            }
        });
        assert_eq!(scoped_nodes, 0);
    }

    #[test]
    fn fold_expr_visits_the_node_before_its_children() {
        let mut s = supply();
        let f = var(&mut s, "f");
        let a = var(&mut s, "a");
        let e = app(f.clone(), a.clone());
        let mut seen = Vec::new();
        e.fold_expr(&mut |x| seen.push(x.clone()));
        assert_eq!(seen.len(), 3);
        assert_eq!(seen[0], e);
        assert_eq!(seen[1], f);
        assert_eq!(seen[2], a);
    }

    #[test]
    fn fold_expr_reaches_into_every_child_position() {
        let mut s = supply();
        let marker = var(&mut s, "needle");
        // The marker is buried under a telescope, a let binding, a clause and
        // a record assignment in turn; the traversal has to find all four.
        let in_pi = Expr::Pi(Box::new(expr::Pi {
            info: crate::info::expr_no_range(),
            telescope: List1::singleton(mk_t_bind(
                Range::None,
                List1::singleton(crate::common::default_named_arg(mk_binder_(name(
                    &mut s, "x",
                )))),
                marker.clone(),
            )),
            body: Expr::underscore(),
        }));
        let in_let = Expr::Let(Box::new(expr::Let {
            info: crate::info::expr_no_range(),
            bindings: List1::singleton(LetBinding::LetBind(Box::new(binding::LetBind {
                info: crate::info::LetInfo::default(),
                arg_info: crate::common::default_arg_info(),
                name: mk_bind_name(name(&mut s, "y")),
                ty: Expr::underscore(),
                body: marker.clone(),
            }))),
            body: Expr::underscore(),
        }));
        let in_rec = Expr::Rec(Box::new(expr::Rec {
            kw: Default::default(),
            info: crate::info::expr_no_range(),
            assigns: Box::new([RecordAssign::Field(FieldAssignment {
                name: crate::concrete::name::simple_name("f"),
                expr: marker.clone(),
            })]),
        }));
        let in_with = Expr::WithApp(Box::new(expr::WithApp {
            info: crate::info::expr_no_range(),
            fun: Expr::underscore(),
            args: List1::singleton(marker.clone()),
        }));
        let all = Expr::WithApp(Box::new(expr::WithApp {
            info: crate::info::expr_no_range(),
            fun: in_pi,
            args: List1::cons(in_let, vec![in_rec, in_with]),
        }));
        let mut n = 0;
        all.fold_expr(&mut |x| {
            if *x == marker {
                n += 1
            }
        });
        assert_eq!(n, 4);
    }

    #[test]
    fn map_expr_rewrites_bottom_up() {
        let mut s = supply();
        let a = var(&mut s, "a");
        let b = var(&mut s, "b");
        let e = app(var(&mut s, "f"), a.clone());
        // Replace every `a` by `b`, then check nothing else moved.
        let e2 = e.clone().map_expr(&mut |x| if x == a { b.clone() } else { x });
        let mut count = 0;
        e2.fold_expr(&mut |x| {
            if *x == b {
                count += 1
            }
        });
        assert_eq!(count, 1);
        assert_eq!(app_view(e2).args.len(), 1);
    }

    #[test]
    fn traverse_expr_propagates_failure() {
        let mut s = supply();
        let e = app(var(&mut s, "f"), var(&mut s, "a"));
        let r: Result<Expr, &'static str> = e.traverse_expr(&mut |_| Err("no"));
        assert_eq!(r, Err("no"));
    }

    #[test]
    fn declared_names_of_a_function_definition() {
        let mut s = supply();
        let q = qname(&mut s, "f");
        let d = Declaration::FunDef(Box::new(decl::FunDef {
            info: DefInfo::new(
                name(&mut s, "f"),
                crate::fixity::Fixity_::NONE,
                crate::common::Access::PublicAccess,
                crate::common::IsAbstract::ConcreteDef,
                Range::None,
            ),
            name: q.clone(),
            clauses: List1::singleton(Clause {
                lhs: LHS {
                    info: crate::info::LHSInfo::default(),
                    core: LHSCore::LHSHead {
                        def_name: q.clone(),
                        pats: Vec::new(),
                    },
                },
                stripped_pats: Box::new([]),
                rhs: RHS::AbsurdRHS,
                where_decls: no_where_decls(),
                catchall: Default::default(),
            }),
        }));
        let ns = declared_names_vec(&d);
        assert_eq!(ns.len(), 1);
        assert_eq!(ns[0].kind, KindOfName::FunName);
        assert_eq!(ns[0].thing, q);
    }

    #[test]
    fn declared_names_of_a_data_definition_includes_its_constructors() {
        let mut s = supply();
        let d_name = qname(&mut s, "D");
        let c_name = qname(&mut s, "c");
        let info = |s: &mut name::NameIdSupply, x: &str| {
            DefInfo::new(
                name(s, x),
                crate::fixity::Fixity_::NONE,
                crate::common::Access::PublicAccess,
                crate::common::IsAbstract::ConcreteDef,
                Range::None,
            )
        };
        let con = Declaration::Axiom(Box::new(decl::Axiom {
            kind: KindOfName::ConName,
            info: info(&mut s, "c"),
            arg_info: crate::common::default_arg_info(),
            polarities: None,
            name: c_name.clone(),
            ty: Expr::underscore(),
        }));
        let d = Declaration::DataDef(Box::new(decl::DataDef {
            info: info(&mut s, "D"),
            name: d_name.clone(),
            positivity_check: crate::common::PositivityCheck::YesPositivityCheck,
            universe_check: crate::common::UniverseCheck::YesUniverseCheck,
            params: no_data_def_params(),
            constructors: Box::new([con]),
        }));
        let ns = declared_names_vec(&d);
        assert_eq!(ns.len(), 2);
        assert_eq!((ns[0].kind, &ns[0].thing), (KindOfName::DataName, &d_name));
        assert_eq!((ns[1].kind, &ns[1].thing), (KindOfName::ConName, &c_name));
    }

    #[test]
    fn deep_unscope_decl_flattens_scope_wrappers() {
        let mut s = supply();
        let _ = &mut s;
        let inner = Declaration::UnfoldingDecl(Box::new(decl::UnfoldingDecl {
            range: Range::None,
            names: Box::new([]),
            ..Default::default()
        }));
        let d = Declaration::ScopedDecl(Box::new(decl::ScopedDecl {
            scope: ScopeInfo::default(),
            decls: List1::cons(inner.clone(), vec![inner.clone()]),
        }));
        let out = deep_unscope_decl(d);
        assert_eq!(out.len(), 2);
        assert!(out
            .iter()
            .all(|d| matches!(d, Declaration::UnfoldingDecl(_))));
    }
}
