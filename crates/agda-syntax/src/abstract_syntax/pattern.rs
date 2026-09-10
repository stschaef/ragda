//! Mirrors `Agda.Syntax.Abstract.Pattern`: generic and specific traversals of
//! abstract patterns, and the conversion between the focused and the spine
//! view of a left-hand side.
//!
//! # Deviation from the Haskell original
//!
//! * `APatternLike`'s associated type family `ADotT p` becomes the associated
//!   type [`APatternLike::Dot`].
//! * `foldrAPattern :: Monoid m => (Pattern' (ADotT p) -> m -> m) -> p -> m`
//!   becomes [`APatternLike::fold_a_pattern`], a pre-order visit with a
//!   `&mut dyn FnMut(&Pattern<_>)` sink.  Every use of `foldrAPattern` in the
//!   Agda tree goes through `foldAPattern f = foldrAPattern (\p m -> f p <> m)`,
//!   i.e. exactly a pre-order visit into a monoid, so nothing is lost and the
//!   caller keeps its accumulator on the stack.
//! * `traverseAPatternM` is specialised to the failure monad `Result<_, E>`,
//!   for the same reason [`super::views::ExprLike`] is; `Infallible` recovers
//!   `mapAPattern`.
//! * `PatternToExpr`'s `Reader Hiding` becomes an explicit [`Hiding`]
//!   parameter.

use super::views::ExprLike;
use super::*;
use crate::concrete::pattern::IsWithP;
use crate::info::{expr_no_range, pat_no_range, MetaInfo, PatInfo};
use std::convert::Infallible;

/// `type NAP = NamedArg Pattern`.
pub type NAP = NamedArg<Pattern>;

/// `fmap` over a [`NamedArg`], preserving the argument info and the name.
fn map_named_arg<A, B>(p: NamedArg<A>, f: impl FnOnce(A) -> B) -> NamedArg<B> {
    let Arg {
        info: arg_info,
        thing: Named { name, thing: named_thing },
    } = p;
    Arg {
        info: arg_info,
        thing: Named {
            name,
            thing: f(named_thing),
        },
    }
}

/// `setNamedArg`: replace the thing, keeping the argument info and the name.
fn set_named_arg<A, B>(p: NamedArg<A>, x: B) -> NamedArg<B> {
    crate::common::set_named_arg(p, x)
}

/* -------------------------------------------------------------------------- */
/* Generic traversals                                                         */
/* -------------------------------------------------------------------------- */

/// `class MapNamedArgPattern`: rewrite every [`NAP`] of a structure, bottom-up.
pub trait MapNamedArgPattern: Sized {
    fn map_named_arg_pattern(self, f: &mut dyn FnMut(NAP) -> NAP) -> Self;
}

impl MapNamedArgPattern for NAP {
    fn map_named_arg_pattern(self, f: &mut dyn FnMut(NAP) -> NAP) -> NAP {
        // The argument info and the name are peeled off first, so that the
        // pattern underneath can be taken apart without leaving `self` half
        // moved; `outer` is upstream's `p` with its payload erased.
        let Arg {
            info: ai,
            thing: Named { name: nm, thing: p0 },
        } = self;
        let outer: NamedArg<()> = Arg {
            info: ai,
            thing: Named {
                name: nm,
                thing: (),
            },
        };
        let rebuild = |q: Pattern| set_named_arg(outer.clone(), q);
        match p0 {
            // No subpatterns.
            p @ (Pattern::VarP(_)
            | Pattern::WildP(_)
            | Pattern::DotP(_)
            | Pattern::EqualP(_)
            | Pattern::LitP(_)
            | Pattern::AbsurdP(_)
            | Pattern::ProjP(_)) => f(rebuild(p)),
            // A list of NamedArg subpatterns.
            Pattern::ConP(p) => {
                let pat::ConP { info, name, args } = *p;
                let args = args.map_named_arg_pattern(f);
                f(rebuild(Pattern::ConP(Box::new(pat::ConP {
                    info,
                    name,
                    args,
                }))))
            }
            Pattern::DefP(p) => {
                let pat::DefP { info, name, args } = *p;
                let args = args.map_named_arg_pattern(f);
                f(rebuild(Pattern::DefP(Box::new(pat::DefP {
                    info,
                    name,
                    args,
                }))))
            }
            Pattern::PatternSynP(p) => {
                let pat::PatternSynP { info, name, args } = *p;
                let args = args.map_named_arg_pattern(f);
                f(rebuild(Pattern::PatternSynP(Box::new(pat::PatternSynP {
                    info,
                    name,
                    args,
                }))))
            }
            // `RecP`: the NamedArg info is copied onto the subpatterns for the
            // recursion and discarded again afterwards.
            Pattern::RecP(p) => {
                let pat::RecP { kw, info, fields } = *p;
                let fields: Box<[FieldAssignment<Pattern>]> = fields
                    .into_vec()
                    .into_iter()
                    .map(|a| {
                        let done = set_named_arg(outer.clone(), a.expr)
                            .map_named_arg_pattern(f);
                        FieldAssignment {
                            name: a.name,
                            expr: done.thing.thing,
                        }
                    })
                    .collect();
                f(rebuild(Pattern::RecP(Box::new(pat::RecP {
                    kw,
                    info,
                    fields,
                }))))
            }
            // `AsP`: the NamedArg info is handed to the subpattern.
            Pattern::AsP(p) => {
                let pat::AsP {
                    info,
                    name,
                    pattern,
                } = *p;
                let inner =
                    set_named_arg(outer.clone(), pattern).map_named_arg_pattern(f);
                f(map_named_arg(inner, |q| {
                    Pattern::AsP(Box::new(pat::AsP {
                        info,
                        name,
                        pattern: q,
                    }))
                }))
            }
            // `WithP`: like `AsP`.
            Pattern::WithP(p) => {
                let pat::WithP { info, pattern } = *p;
                let inner =
                    set_named_arg(outer.clone(), pattern).map_named_arg_pattern(f);
                f(map_named_arg(inner, |q| {
                    Pattern::WithP(Box::new(pat::WithP { info, pattern: q }))
                }))
            }
        }
    }
}

impl<A: MapNamedArgPattern> MapNamedArgPattern for Vec<A> {
    fn map_named_arg_pattern(self, f: &mut dyn FnMut(NAP) -> NAP) -> Self {
        self.into_iter()
            .map(|x| x.map_named_arg_pattern(f))
            .collect()
    }
}

impl<A: MapNamedArgPattern> MapNamedArgPattern for Box<[A]> {
    fn map_named_arg_pattern(self, f: &mut dyn FnMut(NAP) -> NAP) -> Self {
        self.into_vec()
            .into_iter()
            .map(|x| x.map_named_arg_pattern(f))
            .collect()
    }
}

impl<A: MapNamedArgPattern> MapNamedArgPattern for Option<A> {
    fn map_named_arg_pattern(self, f: &mut dyn FnMut(NAP) -> NAP) -> Self {
        self.map(|x| x.map_named_arg_pattern(f))
    }
}

impl<A: MapNamedArgPattern> MapNamedArgPattern for FieldAssignment<A> {
    fn map_named_arg_pattern(self, f: &mut dyn FnMut(NAP) -> NAP) -> Self {
        FieldAssignment {
            name: self.name,
            expr: self.expr.map_named_arg_pattern(f),
        }
    }
}

impl<A: MapNamedArgPattern, B: MapNamedArgPattern> MapNamedArgPattern for (A, B) {
    fn map_named_arg_pattern(self, f: &mut dyn FnMut(NAP) -> NAP) -> Self {
        (
            self.0.map_named_arg_pattern(f),
            self.1.map_named_arg_pattern(f),
        )
    }
}

/// `class APatternLike`: the generic pattern traversal.
pub trait APatternLike: Sized {
    /// `ADotT p`: the type of the embedded dot-pattern expressions.
    type Dot;

    /// `foldAPattern`: visit every subpattern, a node before its children.
    fn fold_a_pattern(&self, f: &mut dyn FnMut(&Pattern<Self::Dot>));

    /// `traverseAPatternM`: rewrite every subpattern, applying `pre` before the
    /// recursive descent and `post` after it.
    fn traverse_a_pattern<E>(
        self,
        pre: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
        post: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
    ) -> Result<Self, E>;

    /// `preTraverseAPatternM`.
    fn pre_traverse_a_pattern<E>(
        self,
        pre: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
    ) -> Result<Self, E> {
        self.traverse_a_pattern(pre, &mut Ok)
    }

    /// `postTraverseAPatternM`.
    fn post_traverse_a_pattern<E>(
        self,
        post: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
    ) -> Result<Self, E> {
        self.traverse_a_pattern(&mut Ok, post)
    }

    /// `mapAPattern`: rewrite every subpattern after the recursive descent.
    fn map_a_pattern(self, f: &mut dyn FnMut(Pattern<Self::Dot>) -> Pattern<Self::Dot>) -> Self {
        match self.post_traverse_a_pattern::<Infallible>(&mut |p| Ok(f(p))) {
            Ok(x) => x,
            Err(never) => match never {},
        }
    }
}

impl<A> APatternLike for Pattern<A> {
    type Dot = A;

    fn fold_a_pattern(&self, f: &mut dyn FnMut(&Pattern<A>)) {
        f(self);
        match self {
            Pattern::AsP(p) => p.pattern.fold_a_pattern(f),
            Pattern::ConP(p) => p.args.fold_a_pattern(f),
            Pattern::DefP(p) => p.args.fold_a_pattern(f),
            Pattern::RecP(p) => p.fields.fold_a_pattern(f),
            Pattern::PatternSynP(p) => p.args.fold_a_pattern(f),
            Pattern::WithP(p) => p.pattern.fold_a_pattern(f),
            Pattern::VarP(_)
            | Pattern::ProjP(_)
            | Pattern::WildP(_)
            | Pattern::DotP(_)
            | Pattern::AbsurdP(_)
            | Pattern::LitP(_)
            | Pattern::EqualP(_) => {}
        }
    }

    fn traverse_a_pattern<E>(
        self,
        pre: &mut dyn FnMut(Pattern<A>) -> Result<Pattern<A>, E>,
        post: &mut dyn FnMut(Pattern<A>) -> Result<Pattern<A>, E>,
    ) -> Result<Pattern<A>, E> {
        let p = pre(self)?;
        let p = match p {
            // Non-recursive cases.
            p @ (Pattern::VarP(_)
            | Pattern::WildP(_)
            | Pattern::DotP(_)
            | Pattern::LitP(_)
            | Pattern::AbsurdP(_)
            | Pattern::ProjP(_)
            | Pattern::EqualP(_)) => p,
            // Recursive cases.
            Pattern::ConP(b) => {
                let pat::ConP { info, name, args } = *b;
                Pattern::ConP(Box::new(pat::ConP {
                    info,
                    name,
                    args: args.traverse_a_pattern(pre, post)?,
                }))
            }
            Pattern::DefP(b) => {
                let pat::DefP { info, name, args } = *b;
                Pattern::DefP(Box::new(pat::DefP {
                    info,
                    name,
                    args: args.traverse_a_pattern(pre, post)?,
                }))
            }
            Pattern::AsP(b) => {
                let pat::AsP {
                    info,
                    name,
                    pattern,
                } = *b;
                Pattern::AsP(Box::new(pat::AsP {
                    info,
                    name,
                    pattern: pattern.traverse_a_pattern(pre, post)?,
                }))
            }
            Pattern::RecP(b) => {
                let pat::RecP { kw, info, fields } = *b;
                Pattern::RecP(Box::new(pat::RecP {
                    kw,
                    info,
                    fields: fields.traverse_a_pattern(pre, post)?,
                }))
            }
            Pattern::PatternSynP(b) => {
                let pat::PatternSynP { info, name, args } = *b;
                Pattern::PatternSynP(Box::new(pat::PatternSynP {
                    info,
                    name,
                    args: args.traverse_a_pattern(pre, post)?,
                }))
            }
            Pattern::WithP(b) => {
                let pat::WithP { info, pattern } = *b;
                Pattern::WithP(Box::new(pat::WithP {
                    info,
                    pattern: pattern.traverse_a_pattern(pre, post)?,
                }))
            }
        };
        post(p)
    }
}

impl<A: APatternLike> APatternLike for Box<A> {
    type Dot = A::Dot;
    fn fold_a_pattern(&self, f: &mut dyn FnMut(&Pattern<Self::Dot>)) {
        (**self).fold_a_pattern(f)
    }
    fn traverse_a_pattern<E>(
        self,
        pre: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
        post: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
    ) -> Result<Self, E> {
        Ok(Box::new((*self).traverse_a_pattern(pre, post)?))
    }
}

impl<A: APatternLike> APatternLike for Arg<A> {
    type Dot = A::Dot;
    fn fold_a_pattern(&self, f: &mut dyn FnMut(&Pattern<Self::Dot>)) {
        self.thing.fold_a_pattern(f)
    }
    fn traverse_a_pattern<E>(
        self,
        pre: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
        post: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
    ) -> Result<Self, E> {
        Ok(Arg {
            info: self.info,
            thing: self.thing.traverse_a_pattern(pre, post)?,
        })
    }
}

impl<N, A: APatternLike> APatternLike for Named<N, A> {
    type Dot = A::Dot;
    fn fold_a_pattern(&self, f: &mut dyn FnMut(&Pattern<Self::Dot>)) {
        self.thing.fold_a_pattern(f)
    }
    fn traverse_a_pattern<E>(
        self,
        pre: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
        post: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
    ) -> Result<Self, E> {
        Ok(Named {
            name: self.name,
            thing: self.thing.traverse_a_pattern(pre, post)?,
        })
    }
}

impl<A: APatternLike> APatternLike for Vec<A> {
    type Dot = A::Dot;
    fn fold_a_pattern(&self, f: &mut dyn FnMut(&Pattern<Self::Dot>)) {
        for x in self {
            x.fold_a_pattern(f)
        }
    }
    fn traverse_a_pattern<E>(
        self,
        pre: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
        post: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
    ) -> Result<Self, E> {
        self.into_iter()
            .map(|x| x.traverse_a_pattern(pre, post))
            .collect()
    }
}

impl<A: APatternLike> APatternLike for Box<[A]> {
    type Dot = A::Dot;
    fn fold_a_pattern(&self, f: &mut dyn FnMut(&Pattern<Self::Dot>)) {
        for x in self.iter() {
            x.fold_a_pattern(f)
        }
    }
    fn traverse_a_pattern<E>(
        self,
        pre: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
        post: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
    ) -> Result<Self, E> {
        let v: Result<Vec<A>, E> = self
            .into_vec()
            .into_iter()
            .map(|x| x.traverse_a_pattern(pre, post))
            .collect();
        Ok(v?.into_boxed_slice())
    }
}

impl<A: APatternLike> APatternLike for List1<A> {
    type Dot = A::Dot;
    fn fold_a_pattern(&self, f: &mut dyn FnMut(&Pattern<Self::Dot>)) {
        for x in self.iter() {
            x.fold_a_pattern(f)
        }
    }
    fn traverse_a_pattern<E>(
        self,
        pre: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
        post: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
    ) -> Result<Self, E> {
        let v: Result<Vec<A>, E> = self
            .into_vec()
            .into_iter()
            .map(|x| x.traverse_a_pattern(pre, post))
            .collect();
        Ok(List1::from_vec(v?).expect("traverse preserves length"))
    }
}

impl<A: APatternLike> APatternLike for Option<A> {
    type Dot = A::Dot;
    fn fold_a_pattern(&self, f: &mut dyn FnMut(&Pattern<Self::Dot>)) {
        if let Some(x) = self {
            x.fold_a_pattern(f)
        }
    }
    fn traverse_a_pattern<E>(
        self,
        pre: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
        post: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
    ) -> Result<Self, E> {
        match self {
            None => Ok(None),
            Some(x) => Ok(Some(x.traverse_a_pattern(pre, post)?)),
        }
    }
}

impl<A: APatternLike> APatternLike for FieldAssignment<A> {
    type Dot = A::Dot;
    fn fold_a_pattern(&self, f: &mut dyn FnMut(&Pattern<Self::Dot>)) {
        self.expr.fold_a_pattern(f)
    }
    fn traverse_a_pattern<E>(
        self,
        pre: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
        post: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
    ) -> Result<Self, E> {
        Ok(FieldAssignment {
            name: self.name,
            expr: self.expr.traverse_a_pattern(pre, post)?,
        })
    }
}

impl<A: APatternLike, B: APatternLike<Dot = A::Dot>> APatternLike for (A, B) {
    type Dot = A::Dot;
    fn fold_a_pattern(&self, f: &mut dyn FnMut(&Pattern<Self::Dot>)) {
        self.0.fold_a_pattern(f);
        self.1.fold_a_pattern(f);
    }
    fn traverse_a_pattern<E>(
        self,
        pre: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
        post: &mut dyn FnMut(Pattern<Self::Dot>) -> Result<Pattern<Self::Dot>, E>,
    ) -> Result<Self, E> {
        Ok((
            self.0.traverse_a_pattern(pre, post)?,
            self.1.traverse_a_pattern(pre, post)?,
        ))
    }
}

/* -------------------------------------------------------------------------- */
/* Specific folds                                                             */
/* -------------------------------------------------------------------------- */

/// `patternVars`: the pattern variables, in left-to-right textual order.
pub fn pattern_vars<P: APatternLike>(p: &P) -> Vec<Name> {
    let mut out = Vec::new();
    p.fold_a_pattern(&mut |q| match q {
        Pattern::VarP(x) => out.push(x.un_bind().clone()),
        Pattern::AsP(a) => out.push(a.name.un_bind().clone()),
        _ => {}
    });
    out
}

/// `containsAPattern`: does the pattern contain a subpattern satisfying `f`?
pub fn contains_a_pattern<P: APatternLike>(
    p: &P,
    mut f: impl FnMut(&Pattern<P::Dot>) -> bool,
) -> bool {
    let mut found = false;
    p.fold_a_pattern(&mut |q| {
        if !found && f(q) {
            found = true
        }
    });
    found
}

/// `containsAbsurdPattern`: does the pattern contain an absurd pattern, as
/// `suc ()` does?
///
/// Precondition, as upstream: the pattern contains no pattern synonyms.
pub fn contains_absurd_pattern<P: APatternLike>(p: &P) -> bool {
    contains_a_pattern(p, |q| matches!(q, Pattern::AbsurdP(_)))
}

/// `containsAsPattern`.
pub fn contains_as_pattern<P: APatternLike>(p: &P) -> bool {
    contains_a_pattern(p, |q| matches!(q, Pattern::AsP(_)))
}

/// `checkPatternLinearity`: the concrete names of the user-written pattern
/// variables that occur more than once, in order of first duplicate
/// occurrence.  Upstream throws when this is non-empty.
pub fn check_pattern_linearity<P: APatternLike>(p: &P) -> Vec<crate::concrete::name::Name> {
    let mut seen: Vec<crate::concrete::name::Name> = Vec::new();
    let mut dups: Vec<crate::concrete::name::Name> = Vec::new();
    for x in pattern_vars(p) {
        let c = x.concrete.clone();
        if seen.contains(&c) {
            if !dups.contains(&c) {
                dups.push(c);
            }
        } else {
            seen.push(c);
        }
    }
    dups
}

/* -------------------------------------------------------------------------- */
/* Specific traversals                                                        */
/* -------------------------------------------------------------------------- */

/// `substPattern'`: pattern substitution, parameterised by the substitution
/// function for the embedded expressions.
pub fn subst_pattern_<E: Clone>(
    sub_e: &mut dyn FnMut(E) -> E,
    s: &[(Name, Pattern<E>)],
    p: Pattern<E>,
) -> Pattern<E> {
    p.map_a_pattern(&mut |q| match q {
        Pattern::VarP(ref x) => match s.iter().find(|(n, _)| n == x.un_bind()) {
            Some((_, r)) => r.clone(),
            None => q,
        },
        Pattern::DotP(d) => {
            let pat::DotP { info, expr } = *d;
            Pattern::DotP(Box::new(pat::DotP {
                info,
                expr: sub_e(expr),
            }))
        }
        Pattern::EqualP(e) => {
            let pat::EqualP { info, equations } = *e;
            Pattern::EqualP(Box::new(pat::EqualP {
                info,
                equations: equations.map(|(a, b)| (sub_e(a), sub_e(b))),
            }))
        }
        // No action on the other patterns, besides the recursion.  Note in
        // particular that an as-variable is never substituted.
        q => q,
    })
}

/// `substPattern`: pattern substitution.
///
/// The embedded expressions are substituted with the expression substitution
/// induced by turning each replacement pattern into an expression.
pub fn subst_pattern(s: &[(Name, Pattern)], p: Pattern) -> Pattern {
    let se: Vec<(Name, Expr)> = s
        .iter()
        .map(|(n, q)| (n.clone(), pattern_to_expr(q.clone())))
        .collect();
    subst_pattern_(&mut |e: Expr| e.subst_expr(&se), s, p)
}

/// `patternToExpr`: convert a pattern to an expression.
///
/// Does not support all patterns.  The result has no range information except
/// inside identifiers.  It is only used when expanding pattern synonyms and in
/// `Agda.Syntax.Translation.InternalToAbstract`, so corners are cut.
///
/// Upstream's `WithP` and `EqualP` cases are `__IMPOSSIBLE__`; here the
/// with-pattern is unwrapped and an equality pattern becomes an underscore,
/// which are the only total choices and are unreachable given the precondition.
pub fn pattern_to_expr(p: Pattern) -> Expr {
    pat_to_expr(p, Hiding::NotHidden)
}

/// The `Reader Hiding` of upstream's `patToExpr`, made explicit: the hiding of
/// the enclosing argument decides the kind of meta an absurd pattern becomes.
fn pat_to_expr(p: Pattern, h: Hiding) -> Expr {
    // `instance PatternToExpr (Arg p) (Arg e)` rebinds the ambient hiding to
    // the argument's own, which is what makes an absurd pattern in instance
    // position become an instance meta.
    fn args(ps: Box<[NamedArg<Pattern>]>) -> Vec<NamedArg<Expr>> {
        ps.into_vec()
            .into_iter()
            .map(|a| {
                let hi = a.get_hiding();
                map_named_arg(a, |q| pat_to_expr(q, hi))
            })
            .collect()
    }
    match p {
        Pattern::VarP(x) => Expr::Var(Box::new(x.into_un_bind())),
        Pattern::ConP(c) => {
            let pat::ConP { name, args: ps, .. } = *c;
            Expr::Con(Box::new(name)).app(args(ps))
        }
        Pattern::ProjP(d) => Expr::Proj(Box::new(expr::Proj {
            origin: d.origin,
            name: d.name,
        })),
        Pattern::DefP(d) => {
            let pat::DefP { name, args: ps, .. } = *d;
            Expr::def(name.head_amb_q().clone()).app(args(ps))
        }
        Pattern::WildP(_) => Expr::Underscore(Box::new(MetaInfo::empty())),
        Pattern::AsP(a) => pat_to_expr(a.pattern, h),
        Pattern::DotP(d) => d.expr,
        // Agda issue #7176: an absurd pattern in instance position becomes an
        // instance meta.
        Pattern::AbsurdP(_) => Expr::Underscore(Box::new(MetaInfo::of_kind(
            crate::info::hiding_to_meta_kind(h),
        ))),
        Pattern::LitP(l) => Expr::Lit(Box::new(expr::Lit {
            info: expr_no_range(),
            literal: l.literal,
        })),
        Pattern::PatternSynP(c) => {
            let pat::PatternSynP { name, args: ps, .. } = *c;
            Expr::PatternSyn(Box::new(name)).app(args(ps))
        }
        Pattern::RecP(r) => {
            let pat::RecP { kw, fields, .. } = *r;
            Expr::Rec(Box::new(expr::Rec {
                kw,
                info: expr_no_range(),
                assigns: fields
                    .into_vec()
                    .into_iter()
                    .map(|a| {
                        RecordAssign::Field(FieldAssignment {
                            name: a.name,
                            expr: pat_to_expr(a.expr, h),
                        })
                    })
                    .collect(),
            }))
        }
        Pattern::EqualP(_) => Expr::Underscore(Box::new(MetaInfo::empty())),
        Pattern::WithP(w) => pat_to_expr(w.pattern, h),
    }
}

/// `noDotOrEqPattern`: make sure there are no dot or equality patterns.  Called
/// on pattern synonyms; annotated patterns are disallowed too.
///
/// `err` produces the exception or the replacement for a dot (or equality)
/// pattern.
pub fn no_dot_or_eq_pattern<A, E>(
    err: &mut dyn FnMut() -> Result<Pattern<Void>, E>,
    p: Pattern<A>,
) -> Result<Pattern<Void>, E> {
    fn args<A, E>(
        err: &mut dyn FnMut() -> Result<Pattern<Void>, E>,
        ps: NAPs<A>,
    ) -> Result<NAPs<Void>, E> {
        let mut out = Vec::with_capacity(ps.len());
        for a in ps.into_vec() {
            let Arg {
                info: arg_info,
                thing: Named { name, thing: named_thing },
            } = a;
            out.push(Arg {
                info: arg_info,
                thing: Named {
                    name,
                    thing: no_dot_or_eq_pattern(err, named_thing)?,
                },
            });
        }
        Ok(out.into_boxed_slice())
    }
    Ok(match p {
        Pattern::VarP(x) => Pattern::VarP(x),
        Pattern::ConP(c) => {
            let pat::ConP {
                info,
                name,
                args: ps,
            } = *c;
            Pattern::ConP(Box::new(pat::ConP {
                info,
                name,
                args: args(err, ps)?,
            }))
        }
        Pattern::ProjP(d) => Pattern::ProjP(d),
        Pattern::WildP(i) => Pattern::WildP(i),
        Pattern::AsP(a) => {
            let pat::AsP {
                info,
                name,
                pattern,
            } = *a;
            Pattern::AsP(Box::new(pat::AsP {
                info,
                name,
                pattern: no_dot_or_eq_pattern(err, pattern)?,
            }))
        }
        Pattern::DotP(_) | Pattern::EqualP(_) => err()?,
        Pattern::AbsurdP(i) => Pattern::AbsurdP(i),
        Pattern::LitP(l) => Pattern::LitP(l),
        Pattern::DefP(d) => {
            let pat::DefP {
                info,
                name,
                args: ps,
            } = *d;
            Pattern::DefP(Box::new(pat::DefP {
                info,
                name,
                args: args(err, ps)?,
            }))
        }
        Pattern::PatternSynP(c) => {
            let pat::PatternSynP {
                info,
                name,
                args: ps,
            } = *c;
            Pattern::PatternSynP(Box::new(pat::PatternSynP {
                info,
                name,
                args: args(err, ps)?,
            }))
        }
        Pattern::RecP(r) => {
            let pat::RecP { kw, info, fields } = *r;
            let mut out = Vec::with_capacity(fields.len());
            for a in fields.into_vec() {
                out.push(FieldAssignment {
                    name: a.name,
                    expr: no_dot_or_eq_pattern(err, a.expr)?,
                });
            }
            Pattern::RecP(Box::new(pat::RecP {
                kw,
                info,
                fields: out.into_boxed_slice(),
            }))
        }
        Pattern::WithP(w) => {
            let pat::WithP { info, pattern } = *w;
            Pattern::WithP(Box::new(pat::WithP {
                info,
                pattern: no_dot_or_eq_pattern(err, pattern)?,
            }))
        }
    })
}

/* -------------------------------------------------------------------------- */
/* Other pattern utilities                                                    */
/* -------------------------------------------------------------------------- */

impl<E> IsWithP for Pattern<E> {
    fn is_with_p(self) -> Option<Pattern<E>> {
        match self {
            Pattern::WithP(p) => Some(p.pattern),
            _ => None,
        }
    }

    fn has_with_p(&self) -> bool {
        matches!(self, Pattern::WithP(_))
    }
}

/// `splitOffTrailingWithPatterns`: split a pattern list into the patterns
/// proper and the trailing with-patterns.
pub fn split_off_trailing_with_patterns(ps: Vec<NAP>) -> (Vec<NAP>, Vec<NAP>) {
    let n = ps.len();
    let mut i = n;
    while i > 0 && ps[i - 1].thing.thing.has_with_p() {
        i -= 1;
    }
    let mut ps = ps;
    let tail = ps.split_off(i);
    (ps, tail)
}

/// `trailingWithPatterns`.
pub fn trailing_with_patterns(ps: Vec<NAP>) -> Vec<NAP> {
    split_off_trailing_with_patterns(ps).1
}

/// What the next patterns of a spine are.  This view discards the [`PatInfo`].
#[derive(Clone, Debug)]
pub enum LHSPatternView<E = Expr> {
    /// Application patterns (non-empty).
    LHSAppP(NAPs1<E>),
    /// A projection pattern; the pattern itself is also stored unmodified.
    LHSProjP(ProjOrigin, AmbiguousQName, NamedArg<Pattern<E>>),
    /// With patterns (non-empty).  These are *not* wrapped in
    /// [`Pattern::WithP`].
    LHSWithP(List1<Pattern<E>>),
}

/// `lhsPatternView`: the view of the given list, if it is not empty, together
/// with the remaining patterns.
pub fn lhs_pattern_view<E>(
    ps: Vec<NamedArg<Pattern<E>>>,
) -> Option<(LHSPatternView<E>, Vec<NamedArg<Pattern<E>>>)> {
    let mut ps = ps.into_iter();
    let p0 = ps.next()?;
    let rest: Vec<NamedArg<Pattern<E>>> = ps.collect();
    match &p0.thing.thing {
        Pattern::ProjP(d) => {
            let (o, x) = (d.origin, d.name.clone());
            Some((LHSPatternView::LHSProjP(o, x, p0), rest))
        }
        // If the next pattern is a with-pattern, collect the following ones.
        Pattern::WithP(_) => {
            let p = match p0.thing.thing {
                Pattern::WithP(w) => w.pattern,
                _ => unreachable!(),
            };
            let mut ws = List1::singleton(p);
            let mut rest = rest.into_iter().peekable();
            while rest
                .peek()
                .is_some_and(|q| q.thing.thing.has_with_p())
            {
                let q = rest.next().expect("peeked");
                ws.push(
                    q.thing
                        .thing
                        .is_with_p()
                        .expect("checked by has_with_p"),
                );
            }
            Some((LHSPatternView::LHSWithP(ws), rest.collect()))
        }
        // Otherwise collect the following application patterns.
        _ => {
            let mut app = List1::singleton(p0);
            let mut rest = rest.into_iter().peekable();
            while rest.peek().is_some_and(|q| {
                let p = &q.thing.thing;
                !matches!(p, Pattern::ProjP(_)) && !p.has_with_p()
            }) {
                app.push(rest.next().expect("peeked"));
            }
            Some((LHSPatternView::LHSAppP(app), rest.collect()))
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Left-hand-side manipulation                                                */
/* -------------------------------------------------------------------------- */

/// `lhsToSpine` for a left-hand side.
pub fn lhs_to_spine(l: LHS) -> SpineLHS {
    let QNamed { qname, qnamed } = lhs_core_to_spine(l.core);
    SpineLHS {
        info: l.info,
        def_name: qname,
        pats: qnamed.into_boxed_slice(),
    }
}

/// `spineToLhs` for a left-hand side.
pub fn spine_to_lhs(s: SpineLHS) -> LHS {
    LHS {
        info: s.info,
        core: spine_to_lhs_core(QNamed {
            qname: s.def_name,
            qnamed: s.pats.into_vec(),
        }),
    }
}

/// `lhsToSpine` for a clause.
pub fn clause_to_spine(c: Clause) -> SpineClause {
    c.map_lhs(lhs_to_spine)
}

/// `spineToLhs` for a clause.
pub fn spine_to_clause(c: SpineClause) -> Clause {
    c.map_lhs(spine_to_lhs)
}

/// `lhsCoreToSpine`.
pub fn lhs_core_to_spine<E>(core: LHSCore<E>) -> QNamed<Vec<NamedArg<Pattern<E>>>> {
    match core {
        LHSCore::LHSHead { def_name, pats } => QNamed {
            qname: def_name,
            qnamed: pats,
        },
        LHSCore::LHSProj {
            destructor,
            focus,
            pats,
        } => {
            let Arg {
                info: arg_info,
                thing: Named { name, thing: named_thing },
            } = *focus;
            let mut inner = lhs_core_to_spine(named_thing);
            inner.qnamed.push(Arg {
                info: arg_info,
                thing: Named {
                    name,
                    thing: Pattern::ProjP(Box::new(pat::ProjP {
                        info: pat_no_range(),
                        origin: ProjOrigin::ProjPrefix,
                        name: destructor,
                    })),
                },
            });
            inner.qnamed.extend(pats);
            inner
        }
        LHSCore::LHSWith {
            head,
            with_patterns,
            pats,
        } => {
            let mut inner = lhs_core_to_spine(*head);
            for w in with_patterns.into_vec() {
                inner.qnamed.push(from_with_pat(w));
            }
            inner.qnamed.extend(pats);
            inner
        }
    }
}

/// The `fromWithPat` local of `lhsCoreToSpine`: wrap an `Arg` with-pattern back
/// up as an unnamed [`Pattern::WithP`].
fn from_with_pat<E>(w: Arg<Pattern<E>>) -> NamedArg<Pattern<E>> {
    let r = w.thing.range();
    Arg {
        info: w.info,
        thing: Named {
            name: None,
            thing: Pattern::WithP(Box::new(pat::WithP {
                info: PatInfo::new(r),
                pattern: w.thing,
            })),
        },
    }
}

/// `spineToLhsCore`.
pub fn spine_to_lhs_core<E: crate::abstract_syntax::name::IsProjP>(
    q: QNamed<Vec<NamedArg<Pattern<E>>>>,
) -> LHSCore<E> {
    lhs_core_add_spine(
        LHSCore::LHSHead {
            def_name: q.qname,
            pats: Vec::new(),
        },
        q.qnamed,
    )
}

/// `lhsCoreApp`: add applicative (non-projection, non-with) patterns on the
/// right.
pub fn lhs_core_app<E>(
    mut core: LHSCore<E>,
    ps: impl IntoIterator<Item = NamedArg<Pattern<E>>>,
) -> LHSCore<E> {
    core.pats_mut().extend(ps);
    core
}

/// `lhsCoreWith`: add with-patterns on the right.
pub fn lhs_core_with<E>(core: LHSCore<E>, wps: List1<Arg<Pattern<E>>>) -> LHSCore<E> {
    match core {
        LHSCore::LHSWith {
            head,
            mut with_patterns,
            pats,
        } if pats.is_empty() => {
            for w in wps.into_vec() {
                with_patterns.push(w);
            }
            LHSCore::LHSWith {
                head,
                with_patterns,
                pats,
            }
        }
        core => LHSCore::LHSWith {
            head: Box::new(core),
            with_patterns: wps,
            pats: Vec::new(),
        },
    }
}

/// `lhsCoreAddChunk`.
pub fn lhs_core_add_chunk<E>(core: LHSCore<E>, chunk: LHSPatternView<E>) -> LHSCore<E> {
    match chunk {
        LHSPatternView::LHSAppP(ps) => lhs_core_app(core, ps.into_vec()),
        LHSPatternView::LHSWithP(wps) => {
            lhs_core_with(core, wps.map(crate::common::default_arg))
        }
        // Prefix projection pattern.
        LHSPatternView::LHSProjP(ProjOrigin::ProjPrefix, d, np) => LHSCore::LHSProj {
            destructor: d,
            focus: Box::new(Arg {
                info: np.info,
                thing: Named {
                    name: np.thing.name,
                    thing: core,
                },
            }),
            pats: Vec::new(),
        },
        // Postfix projection pattern.
        LHSPatternView::LHSProjP(_, _, np) => lhs_core_app(core, [np]),
    }
}

/// `lhsCoreAddSpine`: add projection, with and applicative patterns on the
/// right.
pub fn lhs_core_add_spine<E: crate::abstract_syntax::name::IsProjP>(
    mut core: LHSCore<E>,
    ps: Vec<NamedArg<Pattern<E>>>,
) -> LHSCore<E> {
    let mut ps = ps;
    // Recurse on `lhs_pattern_view` until no patterns are left.
    while let Some((v, rest)) = lhs_pattern_view(ps) {
        // Andreas, 2016-06-13: if the projection was written prefix by the
        // user, or it is a fully applied operator, turn it into prefix form.
        let chunk = match v {
            LHSPatternView::LHSProjP(ProjOrigin::ProjPrefix, d, np) => {
                LHSPatternView::LHSProjP(ProjOrigin::ProjPrefix, d, np)
            }
            LHSPatternView::LHSProjP(o, d, np) => {
                let nh = d.num_holes();
                if nh > 0 && nh <= 1 + rest.len() {
                    LHSPatternView::LHSProjP(ProjOrigin::ProjPrefix, d, np)
                } else {
                    LHSPatternView::LHSProjP(o, d, np)
                }
            }
            v => v,
        };
        core = lhs_core_add_chunk(core, chunk);
        ps = rest;
    }
    core
}

/// `lhsCoreAllPatterns`: used for checking pattern linearity.
pub fn lhs_core_all_patterns<E>(core: LHSCore<E>) -> Vec<Pattern<E>> {
    lhs_core_to_spine(core)
        .qnamed
        .into_iter()
        .map(|a| a.thing.thing)
        .collect()
}

/// `lhsCoreToPattern`: used in `Agda.Syntax.Translation.AbstractToConcrete`.
/// Returns a [`Pattern::DefP`].
///
/// Upstream's `LHSWith` case is `__IMPOSSIBLE__` unless the head turns into a
/// `DefP`, which it always does; the recursion here makes that structural.
pub fn lhs_core_to_pattern(core: LHSCore) -> Pattern {
    // TODO (upstream too): preserve the range.
    fn def_p(name: AmbiguousQName, args: Vec<NamedArg<Pattern>>) -> Pattern {
        Pattern::DefP(Box::new(pat::DefP {
            info: pat_no_range(),
            name,
            args: args.into_boxed_slice(),
        }))
    }
    match core {
        LHSCore::LHSHead { def_name, pats } => def_p(AmbiguousQName::unambiguous(def_name), pats),
        LHSCore::LHSProj {
            destructor,
            focus,
            pats,
        } => {
            let Arg {
                info: arg_info,
                thing: Named { name, thing: named_thing },
            } = *focus;
            let mut args = vec![Arg {
                info: arg_info,
                thing: Named {
                    name,
                    thing: lhs_core_to_pattern(named_thing),
                },
            }];
            args.extend(pats);
            def_p(destructor, args)
        }
        LHSCore::LHSWith {
            head,
            with_patterns,
            pats,
        } => match lhs_core_to_pattern(*head) {
            Pattern::DefP(d) => {
                let pat::DefP { info, name, args } = *d;
                let mut args = args.into_vec();
                for w in with_patterns.into_vec() {
                    args.push(from_with_pat(w));
                }
                args.extend(pats);
                Pattern::DefP(Box::new(pat::DefP {
                    info,
                    name,
                    args: args.into_boxed_slice(),
                }))
            }
            // `lhsCoreToPattern` always returns a `DefP`, so this is dead.
            p => p,
        },
    }
}

/// `mapLHSHead`.
pub fn map_lhs_head(
    f: &dyn Fn(QName, Vec<NamedArg<Pattern>>) -> LHSCore,
    core: LHSCore,
) -> LHSCore {
    match core {
        LHSCore::LHSHead { def_name, pats } => f(def_name, pats),
        LHSCore::LHSProj {
            destructor,
            focus,
            pats,
        } => {
            let Arg {
                info: arg_info,
                thing: Named { name, thing: named_thing },
            } = *focus;
            LHSCore::LHSProj {
                destructor,
                focus: Box::new(Arg {
                    info: arg_info,
                    thing: Named {
                        name,
                        thing: map_lhs_head(f, named_thing),
                    },
                }),
                pats,
            }
        }
        LHSCore::LHSWith {
            head,
            with_patterns,
            pats,
        } => LHSCore::LHSWith {
            head: Box::new(map_lhs_head(f, *head)),
            with_patterns,
            pats,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::super::test_support::*;
    use super::*;

    fn as_p(x: BindName, p: Pattern) -> Pattern {
        Pattern::AsP(Box::new(pat::AsP {
            info: pat_no_range(),
            name: x,
            pattern: p,
        }))
    }

    fn with_p(p: Pattern) -> Pattern {
        Pattern::WithP(Box::new(pat::WithP {
            info: pat_no_range(),
            pattern: p,
        }))
    }

    fn proj_p(s: &mut name::NameIdSupply, x: &str, o: ProjOrigin) -> Pattern {
        Pattern::ProjP(Box::new(pat::ProjP {
            info: pat_no_range(),
            origin: o,
            name: AmbiguousQName::unambiguous(qname(s, x)),
        }))
    }

    #[test]
    fn pattern_vars_are_collected_left_to_right() {
        let mut s = supply();
        // `c x (d y z)`
        let x = var_p(&mut s, "x");
        let y = var_p(&mut s, "y");
        let z = var_p(&mut s, "z");
        let d = qname(&mut s, "d");
        let c = qname(&mut s, "c");
        let p = con_p(c, vec![x, con_p(d, vec![y, z])]);
        let names: Vec<String> = pattern_vars(&p)
            .iter()
            .map(|n| n.concrete.to_raw_name())
            .collect();
        assert_eq!(names, vec!["x", "y", "z"]);
    }

    #[test]
    fn pattern_vars_includes_as_variables_and_skips_the_rest() {
        let mut s = supply();
        let a = mk_bind_name(name(&mut s, "a"));
        let inner = var_p(&mut s, "b");
        let p = as_p(a, inner);
        let names: Vec<String> = pattern_vars(&p)
            .iter()
            .map(|n| n.concrete.to_raw_name())
            .collect();
        // The as-variable comes first, as it is textually leftmost.
        assert_eq!(names, vec!["a", "b"]);

        // Wildcards, literals, dots and projections bind nothing.
        let wild: Pattern = Pattern::WildP(Box::new(pat_no_range()));
        assert!(pattern_vars(&wild).is_empty());
        assert!(pattern_vars(&proj_p(&mut s, "fst", ProjOrigin::ProjPrefix)).is_empty());
        let dotp: Pattern = Pattern::DotP(Box::new(pat::DotP {
            info: pat_no_range(),
            expr: var(&mut s, "e"),
        }));
        assert!(pattern_vars(&dotp).is_empty());
    }

    #[test]
    fn pattern_vars_works_through_the_container_instances() {
        let mut s = supply();
        let ps: Vec<NAP> = vec![
            crate::common::default_named_arg(var_p(&mut s, "x")),
            crate::common::default_named_arg(var_p(&mut s, "y")),
        ];
        let names: Vec<String> = pattern_vars(&ps)
            .iter()
            .map(|n| n.concrete.to_raw_name())
            .collect();
        assert_eq!(names, vec!["x", "y"]);
    }

    #[test]
    fn contains_as_and_absurd_patterns() {
        let mut s = supply();
        let a = mk_bind_name(name(&mut s, "a"));
        let plain = con_p(qname(&mut s, "c"), vec![var_p(&mut s, "x")]);
        assert!(!contains_as_pattern(&plain));
        assert!(!contains_absurd_pattern(&plain));

        let with_as = con_p(qname(&mut s, "c"), vec![as_p(a, var_p(&mut s, "x"))]);
        assert!(contains_as_pattern(&with_as));

        // `suc ()`
        let absurd: Pattern = Pattern::AbsurdP(Box::new(pat_no_range()));
        let suc_absurd = con_p(qname(&mut s, "suc"), vec![absurd]);
        assert!(contains_absurd_pattern(&suc_absurd));
    }

    #[test]
    fn check_pattern_linearity_finds_repeats() {
        let mut s = supply();
        let x = name(&mut s, "x");
        let p = con_p(
            qname(&mut s, "c"),
            vec![
                Pattern::VarP(Box::new(mk_bind_name(x.clone()))),
                Pattern::VarP(Box::new(mk_bind_name(x.clone()))),
            ],
        );
        let dups: Vec<String> = check_pattern_linearity(&p)
            .iter()
            .map(|n| n.to_raw_name())
            .collect();
        assert_eq!(dups, vec!["x"]);

        let ok = con_p(
            qname(&mut s, "c"),
            vec![var_p(&mut s, "a"), var_p(&mut s, "b")],
        );
        assert!(check_pattern_linearity(&ok).is_empty());
    }

    #[test]
    fn map_named_arg_pattern_visits_every_named_arg() {
        let mut s = supply();
        let p = crate::common::default_named_arg(con_p(
            qname(&mut s, "c"),
            vec![var_p(&mut s, "x"), var_p(&mut s, "y")],
        ));
        let mut n = 0;
        let _ = p.map_named_arg_pattern(&mut |q| {
            n += 1;
            q
        });
        // The two arguments plus the constructor pattern itself.
        assert_eq!(n, 3);
    }

    #[test]
    fn subst_pattern_replaces_variables_but_not_as_variables() {
        let mut s = supply();
        let x = name(&mut s, "x");
        let repl = var_p(&mut s, "r");
        let sub = [(x.clone(), repl.clone())];

        let p = con_p(
            qname(&mut s, "c"),
            vec![Pattern::VarP(Box::new(mk_bind_name(x.clone())))],
        );
        let q = subst_pattern(&sub, p);
        match &q {
            Pattern::ConP(c) => assert_eq!(c.args[0].thing.thing, repl),
            _ => panic!("expected a ConP"),
        }

        // An as-variable is *not* substituted.
        let p = as_p(mk_bind_name(x.clone()), Pattern::WildP(Box::new(pat_no_range())));
        let q = subst_pattern(&sub, p);
        match &q {
            Pattern::AsP(a) => assert_eq!(a.name.un_bind(), &x),
            _ => panic!("expected an AsP"),
        }
    }

    #[test]
    fn pattern_to_expr_on_a_constructor_pattern() {
        let mut s = supply();
        let c = qname(&mut s, "c");
        let x = name(&mut s, "x");
        let p = con_p(
            c.clone(),
            vec![
                Pattern::VarP(Box::new(mk_bind_name(x.clone()))),
                Pattern::WildP(Box::new(pat_no_range())),
            ],
        );
        let e = pattern_to_expr(p);
        let v = super::super::views::app_view(e);
        match &v.head {
            Expr::Con(a) => assert_eq!(a.get_unambiguous(), Some(&c)),
            other => panic!("expected a Con, got {other:?}"),
        }
        assert_eq!(v.args.len(), 2);
        assert_eq!(v.args[0].thing.thing, Expr::Var(Box::new(x)));
        assert!(v.args[1].thing.thing.is_underscore());
    }

    #[test]
    fn pattern_to_expr_turns_an_absurd_instance_pattern_into_an_instance_meta() {
        // Agda issue #7176.
        let mut s = supply();
        let c = qname(&mut s, "c");
        let mut arg = crate::common::default_named_arg(Pattern::AbsurdP(Box::new(pat_no_range())));
        arg.set_hiding(Hiding::Instance(Default::default()));
        let p = Pattern::ConP(Box::new(pat::ConP {
            info: crate::info::ConPatInfo::default(),
            name: AmbiguousQName::unambiguous(c),
            args: Box::new([arg]),
        }));
        let e = pattern_to_expr(p);
        let v = super::super::views::app_view(e);
        match &v.args[0].thing.thing {
            Expr::Underscore(i) => {
                assert_eq!(i.kind, crate::info::MetaKind::InstanceMeta)
            }
            other => panic!("expected an underscore, got {other:?}"),
        }
    }

    #[test]
    fn no_dot_or_eq_pattern_rejects_dot_patterns() {
        let mut s = supply();
        let ok = con_p(qname(&mut s, "c"), vec![var_p(&mut s, "x")]);
        let r: Result<Pattern<Void>, ()> = no_dot_or_eq_pattern(&mut || Err(()), ok);
        assert!(r.is_ok());

        let bad = con_p(
            qname(&mut s, "c"),
            vec![Pattern::DotP(Box::new(pat::DotP {
                info: pat_no_range(),
                expr: var(&mut s, "e"),
            }))],
        );
        let r: Result<Pattern<Void>, ()> = no_dot_or_eq_pattern(&mut || Err(()), bad);
        assert!(r.is_err());
    }

    #[test]
    fn split_off_trailing_with_patterns() {
        let mut s = supply();
        let a = crate::common::default_named_arg(var_p(&mut s, "a"));
        let w1 = crate::common::default_named_arg(with_p(var_p(&mut s, "p")));
        let w2 = crate::common::default_named_arg(with_p(var_p(&mut s, "q")));
        let (ps, ws) = super::split_off_trailing_with_patterns(vec![a, w1, w2]);
        assert_eq!(ps.len(), 1);
        assert_eq!(ws.len(), 2);
    }

    #[test]
    fn lhs_pattern_view_groups_the_spine() {
        let mut s = supply();
        let a = crate::common::default_named_arg(var_p(&mut s, "a"));
        let b = crate::common::default_named_arg(var_p(&mut s, "b"));
        let d = crate::common::default_named_arg(proj_p(&mut s, "fst", ProjOrigin::ProjPrefix));
        let w = crate::common::default_named_arg(with_p(var_p(&mut s, "p")));

        let (v, rest) = lhs_pattern_view(vec![a, b, d, w]).expect("non-empty");
        match v {
            LHSPatternView::LHSAppP(ps) => assert_eq!(ps.len(), 2),
            _ => panic!("expected application patterns first"),
        }
        let (v, rest) = lhs_pattern_view(rest).expect("non-empty");
        assert!(matches!(v, LHSPatternView::LHSProjP(..)));
        let (v, rest) = lhs_pattern_view(rest).expect("non-empty");
        match v {
            LHSPatternView::LHSWithP(ws) => assert_eq!(ws.len(), 1),
            _ => panic!("expected with-patterns last"),
        }
        assert!(lhs_pattern_view(rest).is_none());
    }

    #[test]
    fn lhs_to_spine_and_back_is_the_identity_on_a_plain_head() {
        let mut s = supply();
        let f = qname(&mut s, "f");
        let core = LHSCore::LHSHead {
            def_name: f.clone(),
            pats: vec![
                crate::common::default_named_arg(var_p(&mut s, "x")),
                crate::common::default_named_arg(var_p(&mut s, "y")),
            ],
        };
        let l = LHS {
            info: crate::info::LHSInfo::default(),
            core,
        };
        let spine = lhs_to_spine(l.clone());
        assert_eq!(spine.def_name, f);
        assert_eq!(spine.pats.len(), 2);
        assert_eq!(spine_to_lhs(spine), l);
    }

    #[test]
    fn lhs_to_spine_and_back_through_a_projection() {
        let mut s = supply();
        let f = qname(&mut s, "f");
        let d = qname(&mut s, "fst");
        let core: LHSCore = LHSCore::LHSProj {
            destructor: AmbiguousQName::unambiguous(d),
            focus: Box::new(crate::common::default_named_arg(LHSCore::LHSHead {
                def_name: f.clone(),
                pats: vec![crate::common::default_named_arg(var_p(&mut s, "x"))],
            })),
            pats: vec![crate::common::default_named_arg(var_p(&mut s, "y"))],
        };
        let l = LHS {
            info: crate::info::LHSInfo::default(),
            core,
        };
        let spine = lhs_to_spine(l.clone());
        assert_eq!(spine.def_name, f);
        // `x`, then the projection, then `y`.
        assert_eq!(spine.pats.len(), 3);
        assert!(matches!(spine.pats[1].thing.thing, Pattern::ProjP(_)));
        assert_eq!(spine_to_lhs(spine), l);
    }

    #[test]
    fn lhs_core_to_pattern_returns_a_def_pattern() {
        let mut s = supply();
        let f = qname(&mut s, "f");
        let core = LHSCore::LHSHead {
            def_name: f.clone(),
            pats: vec![crate::common::default_named_arg(var_p(&mut s, "x"))],
        };
        match lhs_core_to_pattern(core) {
            Pattern::DefP(d) => {
                assert_eq!(d.name.get_unambiguous(), Some(&f));
                assert_eq!(d.args.len(), 1);
            }
            other => panic!("expected a DefP, got {other:?}"),
        }
    }

    #[test]
    fn map_lhs_head_rewrites_only_the_head() {
        let mut s = supply();
        let f = qname(&mut s, "f");
        let g = qname(&mut s, "g");
        let core: LHSCore = LHSCore::LHSProj {
            destructor: AmbiguousQName::unambiguous(qname(&mut s, "fst")),
            focus: Box::new(crate::common::default_named_arg(LHSCore::LHSHead {
                def_name: f,
                pats: Vec::new(),
            })),
            pats: Vec::new(),
        };
        let g2 = g.clone();
        let out = map_lhs_head(
            &move |_, pats| LHSCore::LHSHead {
                def_name: g2.clone(),
                pats,
            },
            core,
        );
        match out {
            LHSCore::LHSProj { focus, .. } => match focus.thing.thing {
                LHSCore::LHSHead { def_name, .. } => assert_eq!(def_name, g),
                _ => panic!("expected a head"),
            },
            _ => panic!("expected a projection"),
        }
    }

    #[test]
    fn is_with_p_strips_the_wrapper() {
        let mut s = supply();
        let p = var_p(&mut s, "x");
        let w = with_p(p.clone());
        assert!(w.has_with_p());
        assert_eq!(w.is_with_p(), Some(p.clone()));
        assert!(!p.has_with_p());
        assert_eq!(p.is_with_p(), None);
    }

    #[test]
    fn traverse_a_pattern_runs_pre_and_post() {
        let mut s = supply();
        let p = con_p(qname(&mut s, "c"), vec![var_p(&mut s, "x")]);
        let mut pre = 0;
        let mut post = 0;
        let out: Result<Pattern, ()> = p.clone().traverse_a_pattern(
            &mut |q| {
                pre += 1;
                Ok(q)
            },
            &mut |q| {
                post += 1;
                Ok(q)
            },
        );
        assert!(out.is_ok());
        assert_eq!((pre, post), (2, 2));
    }
}
