//! Mirrors `Agda.Syntax.Abstract.UsedNames`.
//!
//! Which names an abstract expression *uses*, and which it *binds*.  Used when
//! rendering clauses, to decide which implicit pattern variables have to be
//! preserved: for `f : Nat → Nat`, the clause `f {n} = 0` may be printed as
//! `f = 0`, dropping the `n`, but `f {n} = n` may not.
//!
//! # Deviation from the Haskell original
//!
//! `Set Name` becomes `BTreeSet<Name>`; the `Semigroup`/`Monoid` instance of
//! [`BoundAndUsedNames`] becomes the inherent [`BoundAndUsedNames::append`],
//! which — note — is *not* commutative: the names bound on the left scope over
//! the right.  [`BoundAndUsedNames::par`] is the variant where they do not.

use super::*;
use std::collections::BTreeSet;

/// `allUsedNames`: all the names used in an abstract expression.
pub fn all_used_names(e: &Expr) -> BTreeSet<Name> {
    bound_and_used_of(e).used
}

/// `allBoundNames`.
pub fn all_bound_names<A: BoundAndUsed>(x: &A) -> BTreeSet<Name> {
    bound_and_used_of(x).bound
}

/// `boundAndUsed`, as a free function.
pub fn bound_and_used_of<A: BoundAndUsed>(x: &A) -> BoundAndUsedNames {
    let mut acc = BoundAndUsedNames::default();
    x.bound_and_used(&mut acc);
    acc
}

/// The names bound, and the names used but not bound, by a piece of syntax.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BoundAndUsedNames {
    /// `boundNames`.
    pub bound: BTreeSet<Name>,
    /// `usedNames`.
    pub used: BTreeSet<Name>,
}

impl BoundAndUsedNames {
    /// `<>`: the names bound on the left scope over the right.
    pub fn append(self, other: BoundAndUsedNames) -> BoundAndUsedNames {
        let BoundAndUsedNames {
            bound: b1,
            used: u1,
        } = self;
        let BoundAndUsedNames {
            bound: b2,
            used: u2,
        } = other;
        let mut used = u1;
        used.extend(u2.into_iter().filter(|x| !b1.contains(x)));
        let mut bound = b1;
        bound.extend(b2);
        BoundAndUsedNames { bound, used }
    }

    /// `parB`: the names bound on the left do *not* scope over the right.
    pub fn par(self, other: BoundAndUsedNames) -> BoundAndUsedNames {
        let mut bound = self.bound;
        bound.extend(other.bound);
        let mut used = self.used;
        used.extend(other.used);
        BoundAndUsedNames { bound, used }
    }

    /// `singleUse`.
    pub fn single_use(x: Name) -> BoundAndUsedNames {
        BoundAndUsedNames {
            bound: BTreeSet::new(),
            used: BTreeSet::from([x]),
        }
    }

    /// `singleBind`.
    pub fn single_bind(x: Name) -> BoundAndUsedNames {
        BoundAndUsedNames {
            bound: BTreeSet::from([x]),
            used: BTreeSet::new(),
        }
    }

    /// `noBindings`.
    pub fn no_bindings(self) -> BoundAndUsedNames {
        BoundAndUsedNames {
            bound: BTreeSet::new(),
            used: self.used,
        }
    }
}

/// `class BoundAndUsed`.
///
/// Deviation: the method appends into an accumulator rather than returning a
/// fresh [`BoundAndUsedNames`], because the monoid is not commutative and the
/// left-to-right order in which upstream's `foldMap` combines is exactly the
/// order the accumulator sees.
pub trait BoundAndUsed {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames);
}

/// Append `x`'s names to `acc`, with `acc`'s bindings scoping over them.
fn seq<A: BoundAndUsed>(acc: &mut BoundAndUsedNames, x: &A) {
    let r = bound_and_used_of(x);
    *acc = std::mem::take(acc).append(r);
}

/// `parBindings`: append `x`'s names to `acc` without `acc`'s bindings scoping
/// over them.
fn par<A: BoundAndUsed>(acc: &mut BoundAndUsedNames, x: &A) {
    let r = bound_and_used_of(x);
    *acc = std::mem::take(acc).par(r);
}

/// `parBoundAndUsed`.
fn par_all<'a, A: BoundAndUsed + 'a>(
    acc: &mut BoundAndUsedNames,
    xs: impl IntoIterator<Item = &'a A>,
) {
    for x in xs {
        par(acc, x)
    }
}

impl BoundAndUsed for BoundAndUsedNames {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        *acc = std::mem::take(acc).append(self.clone())
    }
}

impl<A: BoundAndUsed> BoundAndUsed for Box<A> {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        (**self).bound_and_used(acc)
    }
}

impl<A: BoundAndUsed> BoundAndUsed for Arg<A> {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        self.thing.bound_and_used(acc)
    }
}

impl<N, A: BoundAndUsed> BoundAndUsed for Named<N, A> {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        self.thing.bound_and_used(acc)
    }
}

impl<A: BoundAndUsed> BoundAndUsed for [A] {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        for x in self {
            seq(acc, x)
        }
    }
}

impl<A: BoundAndUsed> BoundAndUsed for Box<[A]> {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        self[..].bound_and_used(acc)
    }
}

impl<A: BoundAndUsed> BoundAndUsed for Vec<A> {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        self[..].bound_and_used(acc)
    }
}

impl<A: BoundAndUsed> BoundAndUsed for List1<A> {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        self.as_slice().bound_and_used(acc)
    }
}

impl<A: BoundAndUsed> BoundAndUsed for Option<A> {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        if let Some(x) = self {
            seq(acc, x)
        }
    }
}

impl<A: BoundAndUsed, B: BoundAndUsed> BoundAndUsed for (A, B) {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        seq(acc, &self.0);
        seq(acc, &self.1);
    }
}

impl BoundAndUsed for ModuleName {
    fn bound_and_used(&self, _acc: &mut BoundAndUsedNames) {}
}

impl BoundAndUsed for RecordAssign {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        match self {
            RecordAssign::Field(a) => seq(acc, a),
            RecordAssign::Module(m, _) => seq(acc, m),
        }
    }
}

impl<A: BoundAndUsed> BoundAndUsed for FieldAssignment<A> {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        seq(acc, &self.expr)
    }
}

impl BoundAndUsed for BindName {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        *acc = std::mem::take(acc).append(BoundAndUsedNames::single_bind(self.un_bind().clone()))
    }
}

impl BoundAndUsed for Expr {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        let mut inner = BoundAndUsedNames::default();
        match self {
            Expr::Var(x) => inner = BoundAndUsedNames::single_use((**x).clone()),
            Expr::Def_(_)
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
            Expr::Dot(d) => seq(&mut inner, &d.expr),
            Expr::App(a) => {
                seq(&mut inner, &a.fun);
                seq(&mut inner, &a.arg);
            }
            Expr::WithApp(a) => {
                seq(&mut inner, &a.fun);
                seq(&mut inner, &a.args);
            }
            Expr::Lam(l) => {
                seq(&mut inner, &l.binding);
                seq(&mut inner, &l.body);
            }
            Expr::ExtendedLam(l) => seq(&mut inner, &l.clauses),
            Expr::Pi(p) => {
                seq(&mut inner, &p.telescope);
                seq(&mut inner, &p.body);
            }
            Expr::Generalized(g) => seq(&mut inner, &g.body),
            Expr::Fun(f) => {
                seq(&mut inner, &f.domain);
                seq(&mut inner, &f.codomain);
            }
            Expr::Let(l) => {
                seq(&mut inner, &l.bindings);
                seq(&mut inner, &l.body);
            }
            Expr::Rec(r) => seq(&mut inner, &r.assigns),
            Expr::RecUpdate(r) => {
                seq(&mut inner, &r.expr);
                seq(&mut inner, &r.assigns);
            }
            Expr::RecWhere(r) => {
                seq(&mut inner, &r.bindings);
                seq(&mut inner, &r.assigns);
            }
            // Note, as upstream: the assignments are *not* visited here.
            Expr::RecUpdateWhere(r) => {
                seq(&mut inner, &r.expr);
                seq(&mut inner, &r.bindings);
            }
            Expr::ScopedExpr(s) => seq(&mut inner, &s.expr),
            Expr::DontCare(e) => seq(&mut inner, &**e),
            Expr::Qualified(q) => seq(&mut inner, &q.expr),
            Expr::Highlighted(h) => seq(&mut inner, &h.expr),
        }
        *acc = std::mem::take(acc).append(inner.no_bindings())
    }
}

impl<Lhs: BoundAndUsed> BoundAndUsed for Clause<Lhs> {
    /// Note, as upstream: `where` declarations are ignored.  This is only used
    /// on expressions coming from `InternalToAbstract`, where there are none.
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        seq(acc, &self.lhs);
        seq(acc, &self.rhs);
    }
}

impl BoundAndUsed for RHS {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        match self {
            RHS::RHS(r) => seq(acc, &r.expr),
            RHS::AbsurdRHS => {}
            RHS::WithRHS(w) => {
                seq(acc, &w.exprs);
                seq(acc, &w.clauses);
            }
            RHS::RewriteRHS(w) => {
                seq(acc, &w.eqns);
                seq(acc, &w.rhs);
            }
        }
    }
}

impl BoundAndUsed for LHS {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        seq(acc, &self.core)
    }
}

impl<E: BoundAndUsed> BoundAndUsed for LHSCore<E> {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        match self {
            LHSCore::LHSHead { pats, .. } => par_all(acc, pats.iter()),
            LHSCore::LHSProj { focus, pats, .. } => {
                seq(acc, &**focus);
                par_all(acc, pats.iter());
            }
            LHSCore::LHSWith {
                head,
                with_patterns,
                pats,
            } => {
                seq(acc, &**head);
                par_all(acc, with_patterns.iter());
                par_all(acc, pats.iter());
            }
        }
    }
}

impl<Q, X: BoundAndUsed, P: BoundAndUsed, E: BoundAndUsed> BoundAndUsed
    for CommonRewriteEqn<Q, X, P, E>
{
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        match self {
            CommonRewriteEqn::Rewrite(es) => {
                for (_, e) in es.iter() {
                    seq(acc, e)
                }
            }
            CommonRewriteEqn::Invert(_, bs) => {
                for b in bs.iter() {
                    par(acc, &b.thing)
                }
                for b in bs.iter() {
                    if let Some(n) = &b.name {
                        seq(acc, n)
                    }
                }
            }
            CommonRewriteEqn::LeftLet(bs) => {
                for pe in bs.iter() {
                    seq(acc, pe)
                }
            }
        }
    }
}

impl BoundAndUsed for LetBinding {
    /// Note: the binder comes last, since a `let` binding is not recursive.
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        match self {
            LetBinding::LetBind(b) => {
                seq(acc, &b.ty);
                seq(acc, &b.body);
                seq(acc, &b.name);
            }
            LetBinding::LetAxiom(b) => {
                seq(acc, &b.ty);
                seq(acc, &b.name);
            }
            LetBinding::LetPatBind(b) => {
                seq(acc, &b.body);
                seq(acc, &b.pattern);
            }
            LetBinding::LetApply(b) => seq(acc, &b.application),
            LetBinding::LetOpen(_) => {}
        }
    }
}

impl BoundAndUsed for LamBinding {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        match self {
            LamBinding::DomainFree(b) => seq(acc, &b.binder),
            LamBinding::DomainFull(b) => seq(acc, &**b),
        }
    }
}

impl BoundAndUsed for TypedBinding {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        match self {
            TypedBinding::TBind(b) => {
                seq(acc, &b.ty);
                seq(acc, &b.names);
            }
            TypedBinding::TLet(b) => seq(acc, &b.bindings),
        }
    }
}

impl<A: BoundAndUsed> BoundAndUsed for Binder<A> {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        par(acc, &self.pattern);
        par(acc, &self.name);
    }
}

impl<E: BoundAndUsed> BoundAndUsed for Pattern<E> {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        match self {
            Pattern::VarP(x) => seq(acc, &**x),
            Pattern::ConP(p) => par_all(acc, p.args.iter()),
            Pattern::ProjP(_) | Pattern::WildP(_) | Pattern::AbsurdP(_) | Pattern::LitP(_) => {}
            Pattern::DefP(p) => par_all(acc, p.args.iter()),
            Pattern::AsP(p) => {
                par(acc, &p.name);
                par(acc, &p.pattern);
            }
            Pattern::DotP(p) => seq(acc, &p.expr),
            Pattern::PatternSynP(p) => par_all(acc, p.args.iter()),
            Pattern::RecP(p) => par_all(acc, p.fields.iter()),
            Pattern::EqualP(p) => par_all(acc, p.equations.iter()),
            Pattern::WithP(p) => seq(acc, &p.pattern),
        }
    }
}

impl BoundAndUsed for ModuleApplication {
    fn bound_and_used(&self, acc: &mut BoundAndUsedNames) {
        match self {
            ModuleApplication::SectionApp(a) => {
                let mut inner = BoundAndUsedNames::default();
                seq(&mut inner, &a.telescope);
                seq(&mut inner, &a.args);
                *acc = std::mem::take(acc).append(inner.no_bindings());
            }
            ModuleApplication::RecordModuleInstance(_) => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::test_support::*;
    use super::*;

    fn raw(xs: &BTreeSet<Name>) -> Vec<String> {
        let mut v: Vec<String> = xs.iter().map(|n| n.concrete.to_raw_name()).collect();
        v.sort();
        v
    }

    #[test]
    fn a_lambda_binds_its_variable() {
        let mut s = supply();
        let x = name(&mut s, "x");
        let body = Expr::Var(Box::new(x.clone()));
        let e = Expr::Lam(Box::new(expr::Lam {
            info: crate::info::expr_no_range(),
            binding: mk_domain_free(crate::common::default_named_arg(mk_binder_(x))),
            body,
        }));
        assert!(all_used_names(&e).is_empty());
    }

    #[test]
    fn a_free_variable_is_used() {
        let mut s = supply();
        let x = name(&mut s, "x");
        let y = name(&mut s, "y");
        let e = Expr::Lam(Box::new(expr::Lam {
            info: crate::info::expr_no_range(),
            binding: mk_domain_free(crate::common::default_named_arg(mk_binder_(x))),
            body: Expr::Var(Box::new(y)),
        }));
        assert_eq!(raw(&all_used_names(&e)), vec!["y"]);
    }

    #[test]
    fn an_application_uses_both_sides() {
        let mut s = supply();
        let f = var(&mut s, "f");
        let a = var(&mut s, "a");
        assert_eq!(raw(&all_used_names(&app(f, a))), vec!["a", "f"]);
    }

    #[test]
    fn a_let_binding_scopes_over_its_body_but_not_its_type() {
        let mut s = supply();
        let x = name(&mut s, "x");
        let e = Expr::Let(Box::new(expr::Let {
            info: crate::info::expr_no_range(),
            bindings: List1::singleton(LetBinding::LetBind(Box::new(binding::LetBind {
                info: crate::info::LetInfo::default(),
                arg_info: crate::common::default_arg_info(),
                name: mk_bind_name(x.clone()),
                ty: var(&mut s, "A"),
                body: var(&mut s, "e"),
            }))),
            body: Expr::Var(Box::new(x)),
        }));
        // `x` is bound by the `let`; `A` and `e` remain free.
        assert_eq!(raw(&all_used_names(&e)), vec!["A", "e"]);
    }

    #[test]
    fn all_bound_names_of_a_pattern() {
        let mut s = supply();
        let p = con_p(
            qname(&mut s, "c"),
            vec![var_p(&mut s, "x"), var_p(&mut s, "y")],
        );
        assert_eq!(raw(&all_bound_names(&p)), vec!["x", "y"]);
    }

    #[test]
    fn sibling_patterns_do_not_shadow_each_other() {
        // `parBoundAndUsed`: the names bound by one argument pattern do not
        // scope over its siblings, so a variable used in the second is still
        // reported as used even if the first binds the same name.
        let mut s = supply();
        let x = name(&mut s, "x");
        let core: LHSCore = LHSCore::LHSHead {
            def_name: qname(&mut s, "f"),
            pats: vec![
                crate::common::default_named_arg(Pattern::VarP(Box::new(mk_bind_name(
                    x.clone(),
                )))),
                crate::common::default_named_arg(Pattern::DotP(Box::new(pat::DotP {
                    info: crate::info::pat_no_range(),
                    expr: Expr::Var(Box::new(x.clone())),
                }))),
            ],
        };
        let r = bound_and_used_of(&core);
        assert_eq!(raw(&r.bound), vec!["x"]);
        assert_eq!(raw(&r.used), vec!["x"]);
    }

    #[test]
    fn append_is_not_commutative() {
        let mut s = supply();
        let x = name(&mut s, "x");
        let bind = BoundAndUsedNames::single_bind(x.clone());
        let used = BoundAndUsedNames::single_use(x);
        // Bind then use: the use is captured.
        assert!(bind.clone().append(used.clone()).used.is_empty());
        // Use then bind: the use is free.
        assert_eq!(used.clone().append(bind.clone()).used.len(), 1);
        // `par` never captures.
        assert_eq!(bind.par(used).used.len(), 1);
    }
}
