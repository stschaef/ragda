//! Mirrors `Agda.Syntax.Concrete.Pattern`: tools for patterns in concrete
//! syntax.
//!
//! # Deviation from the Haskell original
//!
//! * The `CPatternLike` class is a `Monoid`-generic fold plus two traversals
//!   (`Applicative`, `Monad`).  Rust has no `Monoid` to be generic over and
//!   every use site in Agda is one of three shapes, so the trait here offers
//!   the three shapes directly: a read-only pre-order visitor
//!   ([`CPatternLike::visit_c_patterns`], upstream `foldrCPattern` /
//!   `foldCPattern`), and an owning rewrite with a pre- and a post-hook
//!   ([`CPatternLike::map_c_patterns`], upstream `traverseCPatternM`).
//! * `Agda.Utils.AffineHole` is not ported.  Its only purpose here is
//!   `hasEllipsis'`, whose two consumers ask "how many unexpanded ellipses are
//!   there?" and "replace the unique one".  Those are
//!   [`count_unexpanded_ellipses`] and [`fill_ellipsis`]; realising the hole as
//!   an in-place substitution rather than a `Pattern -> Pattern` context also
//!   avoids retaining the surrounding pattern in a closure.
//! * `isWithP :: p -> Maybe p` is split into [`IsWithP::has_with_p`] (the
//!   predicate, borrowing) and [`IsWithP::is_with_p`] (the projection,
//!   consuming), so that neither use site has to clone.

use super::{
    AppP, FieldAssignment, LHSCore, LHSHead, LHSProj, LHSWith, List2, Name, Pattern, QName, LHS,
};
use crate::common::{default_named_arg, Arg, ExpandedEllipsis, Named, NamedArg};
use crate::position::{Range, SetRange};
use agda_utils::List1;

/* -------------------------------------------------------------------------- */
/* Ellipsis and with-patterns                                                 */
/* -------------------------------------------------------------------------- */

/// `IsEllipsis`: check for the ellipsis `...`.
pub trait IsEllipsis {
    fn is_ellipsis(&self) -> bool;
}

impl IsEllipsis for Pattern {
    /// Is the pattern just `...`?
    fn is_ellipsis(&self) -> bool {
        match self {
            Pattern::EllipsisP(..) => true,
            Pattern::ParenP(_, p) => p.is_ellipsis(),
            _ => false,
        }
    }
}

/// `IsWithP`: check for a with-pattern `| p`.
#[allow(clippy::wrong_self_convention)] // `isWithP` upstream; consuming here.
pub trait IsWithP: Sized {
    /// Strip the `| _` wrapper, seeing through parentheses.
    fn is_with_p(self) -> Option<Self>;
    /// Whether [`IsWithP::is_with_p`] would succeed, without consuming.
    fn has_with_p(&self) -> bool;
}

impl IsWithP for Pattern {
    fn is_with_p(self) -> Option<Pattern> {
        match self {
            Pattern::WithP(_, p) => Some(*p),
            Pattern::ParenP(_, p) => p.is_with_p(),
            _ => None,
        }
    }

    fn has_with_p(&self) -> bool {
        match self {
            Pattern::WithP(..) => true,
            Pattern::ParenP(_, p) => p.has_with_p(),
            _ => false,
        }
    }
}

impl<P: IsWithP> IsWithP for Arg<P> {
    fn is_with_p(self) -> Option<Self> {
        let Arg { info, thing } = self;
        Some(Arg {
            info,
            thing: thing.is_with_p()?,
        })
    }

    fn has_with_p(&self) -> bool {
        self.thing.has_with_p()
    }
}

impl<N, P: IsWithP> IsWithP for Named<N, P> {
    fn is_with_p(self) -> Option<Self> {
        let Named { name, thing } = self;
        Some(Named {
            name,
            thing: thing.is_with_p()?,
        })
    }

    fn has_with_p(&self) -> bool {
        self.thing.has_with_p()
    }
}

/// `isWithPattern`: is this a [`Pattern::WithP`]?
pub fn is_with_pattern(p: &Pattern) -> bool {
    matches!(p, Pattern::WithP(..))
}

/// `hasEllipsis`: does the pattern contain an unexpanded ellipsis?
pub fn has_ellipsis<P: CPatternLike>(p: &P) -> bool {
    count_unexpanded_ellipses(p) > 0
}

/// `hasEllipsis` for a left-hand side.
///
/// Clauses that have already been expanded do not have an ellipsis.
pub fn lhs_has_ellipsis(lhs: &LHS) -> bool {
    has_ellipsis(&lhs.original_pattern)
}

/// How many *unexpanded* ellipses (`EllipsisP _ None`) the pattern contains.
///
/// This is the information `hasEllipsis'` carries: zero holes, one hole, or
/// many (which the nicifier reports as `MultipleEllipses`).
pub fn count_unexpanded_ellipses<P: CPatternLike>(p: &P) -> usize {
    let mut n = 0;
    p.visit_c_patterns(&mut |p| {
        if matches!(p, Pattern::EllipsisP(_, None)) {
            n += 1;
        }
    });
    n
}

/// Fill in every unexpanded ellipsis, given its range.
///
/// Together with [`count_unexpanded_ellipses`] this replaces the `OneHole`
/// branch of `hasEllipsis'`: the caller checks there is exactly one hole and
/// then supplies its contents.
pub fn fill_ellipsis<P: CPatternLike>(p: P, f: &mut dyn FnMut(Range) -> Pattern) -> P {
    p.map_c_patterns(&mut |p| p, &mut |p| match p {
        Pattern::EllipsisP(r, None) => {
            let inner = f(r.clone());
            Pattern::EllipsisP(r, Some(Box::new(inner)))
        }
        p => p,
    })
}

/// `expandPuns` (`Syntax/Translation/ConcreteToAbstract.hs:3693-3714`):
/// rewrite every hidden or instance argument pun `{x}` / `⦃ x ⦄` to
/// `{x = x}` / `⦃ x = x ⦄`, with the inner identifier marked as one that must
/// not resolve to a constructor or pattern synonym (`IdentP False`) and the
/// argument name marked [`Origin::ExpandedPun`].
///
/// ```haskell
/// expandPuns = mapCPattern \case
///   C.HiddenP   r p -> C.HiddenP   r $ expand p
///   C.InstanceP r p -> C.InstanceP r $ expand p
///   p -> p
///   where
///   expand (Named { namedThing = C.IdentP _ q@(C.QName x@C.Name{})
///                 , nameOf     = Nothing }) =
///     Named { namedThing = C.IdentP False q
///           , nameOf     = Just $ WithOrigin { woOrigin = ExpandedPun
///                                            , woThing  = unranged (prettyShow x) } }
///   expand p = p
/// ```
///
/// `mapCPattern` is `postTraverseCPatternM`, i.e. the rewrite runs on the
/// way up; only patterns *directly* of the form `{x}` are puns, so
/// `{(x)}` is not (the comment at `ConcreteToAbstract.hs:3651`).
pub fn expand_puns<P: CPatternLike>(p: P) -> P {
    use crate::common::{string_to_arg_name, unranged, Origin, WithOrigin};
    fn expand(np: Box<crate::common::Named_<Pattern>>) -> Box<crate::common::Named_<Pattern>> {
        let is_pun = np.name.is_none()
            && matches!(&np.thing, Pattern::IdentP(_, q)
                if matches!(&**q, QName::QName(Name::Name { .. })));
        if !is_pun {
            return np;
        }
        let Pattern::IdentP(_, q) = np.thing else { unreachable!() };
        let QName::QName(x) = &*q else { unreachable!() };
        let label = string_to_arg_name(&x.to_string());
        Box::new(Named {
            name: Some(WithOrigin::new(Origin::ExpandedPun, unranged(label))),
            thing: Pattern::IdentP(false, q),
        })
    }
    p.map_c_patterns(&mut |p| p, &mut |p| match p {
        Pattern::HiddenP(r, np) => Pattern::HiddenP(r, expand(np)),
        Pattern::InstanceP(r, np) => Pattern::InstanceP(r, expand(np)),
        p => p,
    })
}

/* -------------------------------------------------------------------------- */
/* LHS manipulation                                                           */
/* -------------------------------------------------------------------------- */

/// The next patterns of a left-hand side spine.
///
/// This view discards pattern info.
pub enum LHSPatternView {
    /// Application patterns (non-empty).
    LHSAppP(List1<NamedArg<Pattern>>),
    /// With-patterns (non-empty).  These are *not* prefixed by
    /// [`Pattern::WithP`] any more.
    LHSWithP(List1<Pattern>),
}

/// `lhsPatternView`: the view of the given list, if it is not empty, together
/// with the remaining patterns.
pub fn lhs_pattern_view(
    ps: Vec<NamedArg<Pattern>>,
) -> Option<(LHSPatternView, Vec<NamedArg<Pattern>>)> {
    let mut it = ps.into_iter();
    let p0 = it.next()?;
    let rest: Vec<NamedArg<Pattern>> = it.collect();
    if p0.has_with_p() {
        // Collect the maximal run of further with-patterns.
        let n = rest.iter().take_while(|p| p.has_with_p()).count();
        let mut rest = rest;
        let tail = rest.split_off(n);
        let head = p0.is_with_p().expect("checked above").thing.thing;
        let more = rest
            .into_iter()
            .map(|p| p.is_with_p().expect("checked above").thing.thing);
        Some((
            LHSPatternView::LHSWithP(List1::cons(head, more.collect())),
            tail,
        ))
    } else {
        // Otherwise collect the maximal run of application patterns.
        let n = rest.iter().take_while(|p| !p.has_with_p()).count();
        let mut rest = rest;
        let tail = rest.split_off(n);
        Some((LHSPatternView::LHSAppP(List1::cons(p0, rest)), tail))
    }
}

/// `lhsCoreApp`: add applicative (non-projection, non-with) patterns on the
/// right.
pub fn lhs_core_app(core: LHSCore, ps: List1<NamedArg<Pattern>>) -> LHSCore {
    match core {
        LHSCore::LHSEllipsis(r, inner) => {
            LHSCore::LHSEllipsis(r, Box::new(lhs_core_app(*inner, ps)))
        }
        mut core => {
            core.pats_mut()
                .expect("only LHSEllipsis has no pats, handled above")
                .extend(ps);
            core
        }
    }
}

/// `lhsCoreWith`: add with-patterns on the right.
pub fn lhs_core_with(core: LHSCore, wps: List1<Pattern>) -> LHSCore {
    match core {
        LHSCore::LHSWith(b) if b.pats.is_empty() => {
            let LHSWith {
                head,
                with_patterns,
                pats,
            } = *b;
            let mut ps = with_patterns.into_vec();
            ps.extend(wps);
            LHSCore::LHSWith(Box::new(LHSWith {
                head,
                with_patterns: List1::from_vec(ps).expect("non-empty"),
                pats,
            }))
        }
        core => LHSCore::LHSWith(Box::new(LHSWith {
            head: core,
            with_patterns: wps,
            pats: Vec::new(),
        })),
    }
}

/// `lhsCoreAddSpine`: append patterns, separating with-patterns from the rest.
pub fn lhs_core_add_spine(mut core: LHSCore, mut ps: Vec<NamedArg<Pattern>>) -> LHSCore {
    // Recurse on `lhs_pattern_view` until no patterns are left.  Written as a
    // loop rather than the upstream recursion: the spine is user-controlled.
    while let Some((view, rest)) = lhs_pattern_view(ps) {
        core = match view {
            LHSPatternView::LHSAppP(ps) => lhs_core_app(core, ps),
            LHSPatternView::LHSWithP(wps) => lhs_core_with(core, wps),
        };
        ps = rest;
    }
    core
}

impl LHS {
    /// `mapLhsOriginalPattern`.
    pub fn map_original_pattern(mut self, f: impl FnOnce(Pattern) -> Pattern) -> LHS {
        // Take the pattern out through a cheap placeholder rather than cloning.
        let p = std::mem::replace(&mut self.original_pattern, Pattern::WildP(Range::None));
        self.original_pattern = f(p);
        self
    }
}

impl LHSCore {
    /// `hasCopatterns`: does the left-hand side contain projection patterns?
    pub fn has_copatterns(&self) -> bool {
        match self {
            LHSCore::LHSHead(_) | LHSCore::LHSEllipsis(..) => false,
            LHSCore::LHSProj(_) => true,
            LHSCore::LHSWith(b) => b.head.has_copatterns(),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Generic pattern traversal                                                  */
/* -------------------------------------------------------------------------- */

/// Things that contain concrete patterns.
///
/// See `Agda.Syntax.Abstract.Pattern.APatternLike` for the abstract analogue.
pub trait CPatternLike {
    /// `foldrCPattern` / `foldCPattern`: visit every subpattern, a node before
    /// its children.
    fn visit_c_patterns(&self, f: &mut dyn FnMut(&Pattern));

    /// `traverseCPatternM`: rewrite every subpattern, applying `pre` on the way
    /// down and `post` on the way up.
    fn map_c_patterns(
        self,
        pre: &mut dyn FnMut(Pattern) -> Pattern,
        post: &mut dyn FnMut(Pattern) -> Pattern,
    ) -> Self
    where
        Self: Sized;
}

impl CPatternLike for Pattern {
    fn visit_c_patterns(&self, f: &mut dyn FnMut(&Pattern)) {
        f(self);
        match self {
            // Recursive cases:
            Pattern::AppP(b) => {
                b.fun.visit_c_patterns(f);
                b.arg.visit_c_patterns(f);
            }
            Pattern::RawAppP(_, ps) => ps.visit_c_patterns(f),
            Pattern::OpAppP(_, b) => b.args.visit_c_patterns(f),
            Pattern::HiddenP(_, p) => p.visit_c_patterns(f),
            Pattern::InstanceP(_, p) => p.visit_c_patterns(f),
            Pattern::ParenP(_, p) => p.visit_c_patterns(f),
            Pattern::AsP(_, b) => b.pattern.visit_c_patterns(f),
            Pattern::WithP(_, p) => p.visit_c_patterns(f),
            Pattern::RecP(_, b) => b.fields.visit_c_patterns(f),
            Pattern::EllipsisP(_, mp) => mp.visit_c_patterns(f),
            // Non-recursive cases:
            Pattern::IdentP(..)
            | Pattern::WildP(_)
            | Pattern::DotP(..)
            | Pattern::AbsurdP(_)
            | Pattern::LitP(..)
            | Pattern::QuoteP(_)
            | Pattern::EqualP(..) => {}
        }
    }

    fn map_c_patterns(
        self,
        pre: &mut dyn FnMut(Pattern) -> Pattern,
        post: &mut dyn FnMut(Pattern) -> Pattern,
    ) -> Self {
        let p0 = pre(self);
        let recursed = match p0 {
            // Recursive cases:
            Pattern::AppP(b) => {
                let AppP { fun, arg } = *b;
                Pattern::AppP(Box::new(AppP {
                    fun: fun.map_c_patterns(&mut *pre, &mut *post),
                    arg: arg.map_c_patterns(&mut *pre, &mut *post),
                }))
            }
            Pattern::RawAppP(r, ps) => Pattern::RawAppP(r, ps.map_c_patterns(pre, post)),
            Pattern::OpAppP(r, mut b) => {
                let args = std::mem::replace(&mut b.args, List1::singleton(default_named_arg(
                    Pattern::WildP(Range::None),
                )));
                b.args = args.map_c_patterns(pre, post);
                Pattern::OpAppP(r, b)
            }
            Pattern::HiddenP(r, p) => Pattern::HiddenP(r, p.map_c_patterns(pre, post)),
            Pattern::InstanceP(r, p) => Pattern::InstanceP(r, p.map_c_patterns(pre, post)),
            Pattern::ParenP(r, p) => Pattern::ParenP(r, p.map_c_patterns(pre, post)),
            Pattern::AsP(r, mut b) => {
                let inner = std::mem::replace(&mut b.pattern, Pattern::WildP(Range::None));
                b.pattern = inner.map_c_patterns(pre, post);
                Pattern::AsP(r, b)
            }
            Pattern::WithP(r, p) => Pattern::WithP(r, p.map_c_patterns(pre, post)),
            Pattern::RecP(kwr, mut b) => {
                let fs = std::mem::take(&mut b.fields);
                b.fields = fs.map_c_patterns(pre, post);
                Pattern::RecP(kwr, b)
            }
            Pattern::EllipsisP(r, mp) => Pattern::EllipsisP(r, mp.map_c_patterns(pre, post)),
            // Non-recursive cases:
            p => p,
        };
        post(recursed)
    }
}

impl<T: CPatternLike> CPatternLike for Box<T> {
    fn visit_c_patterns(&self, f: &mut dyn FnMut(&Pattern)) {
        (**self).visit_c_patterns(f)
    }

    fn map_c_patterns(
        self,
        pre: &mut dyn FnMut(Pattern) -> Pattern,
        post: &mut dyn FnMut(Pattern) -> Pattern,
    ) -> Self {
        Box::new((*self).map_c_patterns(pre, post))
    }
}

impl<T: CPatternLike> CPatternLike for Option<T> {
    fn visit_c_patterns(&self, f: &mut dyn FnMut(&Pattern)) {
        if let Some(x) = self {
            x.visit_c_patterns(f)
        }
    }

    fn map_c_patterns(
        self,
        pre: &mut dyn FnMut(Pattern) -> Pattern,
        post: &mut dyn FnMut(Pattern) -> Pattern,
    ) -> Self {
        self.map(|x| x.map_c_patterns(pre, post))
    }
}

impl<T: CPatternLike> CPatternLike for Vec<T> {
    fn visit_c_patterns(&self, f: &mut dyn FnMut(&Pattern)) {
        for x in self {
            x.visit_c_patterns(&mut *f)
        }
    }

    fn map_c_patterns(
        self,
        pre: &mut dyn FnMut(Pattern) -> Pattern,
        post: &mut dyn FnMut(Pattern) -> Pattern,
    ) -> Self {
        self.into_iter()
            .map(|x| x.map_c_patterns(&mut *pre, &mut *post))
            .collect()
    }
}

impl<T: CPatternLike> CPatternLike for Box<[T]> {
    fn visit_c_patterns(&self, f: &mut dyn FnMut(&Pattern)) {
        for x in self.iter() {
            x.visit_c_patterns(&mut *f)
        }
    }

    fn map_c_patterns(
        self,
        pre: &mut dyn FnMut(Pattern) -> Pattern,
        post: &mut dyn FnMut(Pattern) -> Pattern,
    ) -> Self {
        self.into_vec()
            .into_iter()
            .map(|x| x.map_c_patterns(&mut *pre, &mut *post))
            .collect()
    }
}

impl<T: CPatternLike> CPatternLike for List1<T> {
    fn visit_c_patterns(&self, f: &mut dyn FnMut(&Pattern)) {
        for x in self.iter() {
            x.visit_c_patterns(&mut *f)
        }
    }

    fn map_c_patterns(
        self,
        pre: &mut dyn FnMut(Pattern) -> Pattern,
        post: &mut dyn FnMut(Pattern) -> Pattern,
    ) -> Self {
        self.map(|x| x.map_c_patterns(&mut *pre, &mut *post))
    }
}

impl<T: CPatternLike> CPatternLike for List2<T> {
    fn visit_c_patterns(&self, f: &mut dyn FnMut(&Pattern)) {
        for x in self.iter() {
            x.visit_c_patterns(&mut *f)
        }
    }

    fn map_c_patterns(
        self,
        pre: &mut dyn FnMut(Pattern) -> Pattern,
        post: &mut dyn FnMut(Pattern) -> Pattern,
    ) -> Self {
        self.map(|x| x.map_c_patterns(&mut *pre, &mut *post))
    }
}

impl<T: CPatternLike> CPatternLike for Arg<T> {
    fn visit_c_patterns(&self, f: &mut dyn FnMut(&Pattern)) {
        self.thing.visit_c_patterns(f)
    }

    fn map_c_patterns(
        self,
        pre: &mut dyn FnMut(Pattern) -> Pattern,
        post: &mut dyn FnMut(Pattern) -> Pattern,
    ) -> Self {
        self.map(|x| x.map_c_patterns(pre, post))
    }
}

impl<N, T: CPatternLike> CPatternLike for Named<N, T> {
    fn visit_c_patterns(&self, f: &mut dyn FnMut(&Pattern)) {
        self.thing.visit_c_patterns(f)
    }

    fn map_c_patterns(
        self,
        pre: &mut dyn FnMut(Pattern) -> Pattern,
        post: &mut dyn FnMut(Pattern) -> Pattern,
    ) -> Self {
        self.map(|x| x.map_c_patterns(pre, post))
    }
}

impl<T: CPatternLike> CPatternLike for FieldAssignment<T> {
    fn visit_c_patterns(&self, f: &mut dyn FnMut(&Pattern)) {
        self.expr.visit_c_patterns(f)
    }

    fn map_c_patterns(
        self,
        pre: &mut dyn FnMut(Pattern) -> Pattern,
        post: &mut dyn FnMut(Pattern) -> Pattern,
    ) -> Self {
        FieldAssignment {
            name: self.name,
            expr: self.expr.map_c_patterns(pre, post),
        }
    }
}

impl<A: CPatternLike, B: CPatternLike> CPatternLike for (A, B) {
    fn visit_c_patterns(&self, f: &mut dyn FnMut(&Pattern)) {
        self.0.visit_c_patterns(&mut *f);
        self.1.visit_c_patterns(f);
    }

    fn map_c_patterns(
        self,
        pre: &mut dyn FnMut(Pattern) -> Pattern,
        post: &mut dyn FnMut(Pattern) -> Pattern,
    ) -> Self {
        let a = self.0.map_c_patterns(&mut *pre, &mut *post);
        let b = self.1.map_c_patterns(pre, post);
        (a, b)
    }
}

/// `preTraverseCPatternM`: rewrite with a modification before the descent.
pub fn pre_map_c_pattern<P: CPatternLike>(p: P, pre: &mut dyn FnMut(Pattern) -> Pattern) -> P {
    p.map_c_patterns(pre, &mut |p| p)
}

/// `postTraverseCPatternM` / `mapCPattern`: rewrite with a modification after
/// the descent.
pub fn map_c_pattern<P: CPatternLike>(p: P, post: &mut dyn FnMut(Pattern) -> Pattern) -> P {
    p.map_c_patterns(&mut |p| p, post)
}

/* -------------------------------------------------------------------------- */
/* Specific folds                                                             */
/* -------------------------------------------------------------------------- */

/// `patternQNames`: all identifiers in a pattern, in left-to-right order.
pub fn pattern_qnames<P: CPatternLike>(p: &P) -> Vec<QName> {
    let mut out = Vec::new();
    p.visit_c_patterns(&mut |p| match p {
        Pattern::IdentP(_, x) => out.push((**x).clone()),
        Pattern::OpAppP(_, b) => out.push(b.name.clone()),
        // An `AsP` name must be a bound name, so it can't be a constructor.
        _ => {}
    });
    out
}

/// `patternNames`: all identifiers in a pattern, unqualified.
pub fn pattern_names(p: &Pattern) -> Vec<Name> {
    pattern_qnames(p).iter().map(QName::unqualify).collect()
}

/// `hasWithPatterns`: does the pattern contain a with-pattern?
pub fn has_with_patterns<P: CPatternLike>(p: &P) -> bool {
    let mut found = false;
    p.visit_c_patterns(&mut |p| found |= is_with_pattern(p));
    found
}

/// `numberOfWithPatterns`: how many with-subpatterns the pattern has.
pub fn number_of_with_patterns<P: CPatternLike>(p: &P) -> usize {
    let mut n = 0;
    p.visit_c_patterns(&mut |p| {
        if is_with_pattern(p) {
            n += 1
        }
    });
    n
}

/* -------------------------------------------------------------------------- */
/* Helpers for pattern and lhs parsing                                        */
/* -------------------------------------------------------------------------- */

/// `patternAppView`: view a pattern `p` as a list `p0 .. pn`, where `p0` is
/// the identifier (in most cases a constructor).
///
/// The pattern must already have been operator-parsed.
///
/// # Panics
///
/// On a [`Pattern::RawAppP`], which means the operator parser has not run
/// (upstream this is `__IMPOSSIBLE__`).
pub fn pattern_app_view(p: Pattern) -> List1<NamedArg<Pattern>> {
    // Collect the `AppP` spine iteratively; it is user-controlled in depth.
    let mut spine: Vec<NamedArg<Pattern>> = Vec::new();
    let mut cur = p;
    loop {
        match cur {
            Pattern::AppP(b) => {
                let AppP { fun, arg } = *b;
                spine.push(arg);
                cur = fun;
            }
            Pattern::ParenP(_, p) => cur = *p,
            other => {
                cur = other;
                break;
            }
        }
    }
    spine.reverse();
    let mut out: Vec<NamedArg<Pattern>> = match cur {
        Pattern::OpAppP(r, b) => {
            let super::OpAppP { name, names, args } = *b;
            let _ = (r, names);
            let mut v = vec![default_named_arg(Pattern::IdentP(true, Box::new(name)))];
            v.extend(args);
            v
        }
        Pattern::RawAppP(..) => unreachable!("patternAppView on an unparsed RawAppP"),
        p => vec![default_named_arg(p)],
    };
    out.extend(spine);
    List1::from_vec(out).expect("non-empty")
}

/// `splitEllipsis`: split off the first `k` with-patterns.
pub fn split_ellipsis<P: IsWithP>(mut k: usize, ps: Vec<P>) -> (Vec<P>, Vec<P>) {
    let mut left = Vec::new();
    let mut it = ps.into_iter();
    for p in it.by_ref() {
        if p.has_with_p() {
            if k == 0 {
                let mut right = vec![p];
                right.extend(it);
                return (left, right);
            }
            k -= 1;
        }
        left.push(p);
    }
    (left, Vec::new())
}

/// `reintroduceEllipsis`: put the ellipsis back, used when printing.
pub fn reintroduce_ellipsis(e: ExpandedEllipsis, p: Pattern) -> Pattern {
    let ExpandedEllipsis::ExpandedEllipsis { range, with_args } = e else {
        return p;
    };
    if !has_with_patterns(&p) {
        return p;
    }
    let (args, wargs) = split_ellipsis(with_args as usize, pattern_app_view(p).into_vec());
    let mut args = args.into_iter();
    let hd = args.next().expect("patternAppView is non-empty");
    // Rebuild the head application, then wrap it in the ellipsis and re-apply
    // the with-arguments.
    let mut core = hd.thing.thing;
    for a in args {
        core = Pattern::AppP(Box::new(AppP { fun: core, arg: a }));
    }
    let mut out = Pattern::EllipsisP(range, Some(Box::new(core)));
    for a in wargs {
        out = Pattern::AppP(Box::new(AppP { fun: out, arg: a }));
    }
    out
}

/* -------------------------------------------------------------------------- */
/* Constructors for LHSCore, used by the operator parser                      */
/* -------------------------------------------------------------------------- */

impl LHSCore {
    /// `LHSHead f ps`.
    pub fn head(def_name: QName, pats: Vec<NamedArg<Pattern>>) -> LHSCore {
        LHSCore::LHSHead(Box::new(LHSHead { def_name, pats }))
    }

    /// `LHSProj d ps1 focus ps2`.
    pub fn proj(
        destructor: QName,
        pats_left: Vec<NamedArg<Pattern>>,
        focus: NamedArg<LHSCore>,
        pats: Vec<NamedArg<Pattern>>,
    ) -> LHSCore {
        LHSCore::LHSProj(Box::new(LHSProj {
            destructor,
            pats_left,
            focus,
            pats,
        }))
    }
}

/// Set the range of a pattern that was expanded from an ellipsis, as the
/// nicifier does when it fills a hole.
pub fn set_ellipsis_range(r: Range, p: Pattern) -> Pattern {
    p.set_range(r)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::position::{HasRange, Interval, Position, SrcFile};

    fn r(a: u32, b: u32) -> Range {
        Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(a, 1, a), Position::new(b, 1, b)),
        )
    }

    fn wild(a: u32, b: u32) -> Pattern {
        Pattern::WildP(r(a, b))
    }

    #[test]
    fn is_ellipsis_sees_through_parens() {
        let p = Pattern::ParenP(r(1, 6), Box::new(Pattern::EllipsisP(r(2, 5), None)));
        assert!(p.is_ellipsis());
        assert!(!wild(1, 2).is_ellipsis());
    }

    #[test]
    fn with_patterns_are_counted_and_stripped() {
        let p = Pattern::WithP(r(1, 4), Box::new(wild(2, 3)));
        assert!(p.has_with_p());
        assert!(has_with_patterns(&p));
        assert_eq!(number_of_with_patterns(&p), 1);
        assert!(matches!(p.is_with_p(), Some(Pattern::WildP(_))));
    }

    #[test]
    fn ellipsis_is_counted_only_while_unexpanded() {
        let p = Pattern::EllipsisP(r(1, 4), None);
        assert_eq!(count_unexpanded_ellipses(&p), 1);
        assert!(has_ellipsis(&p));
        let filled = fill_ellipsis(p, &mut |r| Pattern::WildP(r));
        assert_eq!(count_unexpanded_ellipses(&filled), 0);
        assert!(!has_ellipsis(&filled));
    }

    #[test]
    fn visit_is_pre_order() {
        let p = Pattern::ParenP(
            r(1, 9),
            Box::new(Pattern::WithP(r(2, 8), Box::new(wild(3, 4)))),
        );
        let mut seen = Vec::new();
        p.visit_c_patterns(&mut |p| {
            seen.push(match p {
                Pattern::ParenP(..) => "paren",
                Pattern::WithP(..) => "with",
                Pattern::WildP(..) => "wild",
                _ => "other",
            })
        });
        assert_eq!(seen, vec!["paren", "with", "wild"]);
    }

    #[test]
    fn map_c_pattern_rewrites_bottom_up() {
        let p = Pattern::ParenP(r(1, 9), Box::new(wild(3, 4)));
        let q = map_c_pattern(p, &mut |p| match p {
            Pattern::WildP(_) => Pattern::AbsurdP(r(3, 4)),
            p => p,
        });
        match q {
            Pattern::ParenP(_, inner) => assert!(matches!(*inner, Pattern::AbsurdP(_))),
            _ => panic!("expected ParenP"),
        }
    }

    #[test]
    fn pattern_app_view_sees_through_parens() {
        let p = Pattern::ParenP(r(1, 9), Box::new(wild(3, 4)));
        let v = pattern_app_view(p);
        assert_eq!(v.len(), 1);
        assert!(matches!(v.head().thing.thing, Pattern::WildP(_)));
    }

    #[test]
    fn lhs_pattern_view_splits_app_and_with_runs() {
        let app = default_named_arg(wild(1, 2));
        let wth = default_named_arg(Pattern::WithP(r(3, 6), Box::new(wild(4, 5))));
        let (view, rest) = lhs_pattern_view(vec![app.clone(), app.clone(), wth.clone()])
            .expect("non-empty");
        match view {
            LHSPatternView::LHSAppP(ps) => assert_eq!(ps.len(), 2),
            _ => panic!("expected LHSAppP"),
        }
        assert_eq!(rest.len(), 1);
        let (view, rest) = lhs_pattern_view(vec![wth.clone(), wth, app]).expect("non-empty");
        match view {
            LHSPatternView::LHSWithP(ps) => assert_eq!(ps.len(), 2),
            _ => panic!("expected LHSWithP"),
        }
        assert_eq!(rest.len(), 1);
    }

    #[test]
    fn lhs_core_add_spine_separates_with_patterns() {
        let core = LHSCore::head(QName::underscore(), Vec::new());
        let app = default_named_arg(wild(1, 2));
        let wth = default_named_arg(Pattern::WithP(r(3, 6), Box::new(wild(4, 5))));
        let core = lhs_core_add_spine(core, vec![app.clone(), wth, app]);
        match &core {
            LHSCore::LHSWith(b) => {
                assert_eq!(b.with_patterns.len(), 1);
                assert_eq!(b.pats.len(), 1);
                assert!(matches!(b.head, LHSCore::LHSHead(_)));
            }
            _ => panic!("expected LHSWith"),
        }
        assert!(!core.has_copatterns());
        // The range of the whole thing is still well-formed.
        let _ = core.range();
    }
}
