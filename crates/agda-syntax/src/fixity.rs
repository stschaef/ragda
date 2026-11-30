//! Mirrors `Agda.Syntax.Fixity`: fixity, precedence levels, and the
//! "do I need parentheses here?" predicates the pretty-printer runs on.
//!
//! # Deviation from the Haskell original
//!
//! Upstream, the *types* [`Fixity`], [`Fixity_`], [`Associativity`],
//! [`FixityLevel`] and [`PrecedenceLevel`] live in `Agda.Syntax.Common`, not in
//! `Agda.Syntax.Fixity` (issue #1346, 2019-08-16), and this port mirrors the
//! module tree: they are defined in [`crate::common::fixity`] and re-exported
//! here, so that code reading as though it imported `Agda.Syntax.Fixity` still
//! finds them.  Nothing about their behaviour changes.
//!
//! The prime of `Fixity'` cannot be spelled in Rust, so it becomes a trailing
//! underscore: [`Fixity_`], and likewise the class `LensFixity'` becomes
//! [`LensFixity_`].  (`Fixity'` is not the range-polymorphic `Foo'` of the
//! porting conventions — it is a *different* type, a fixity paired with the
//! notation declared for the same name — so it keeps a name of its own rather
//! than merging into [`Fixity`].)
//!
//! The `Lens'` values `_fixityLevel` and `_fixityAssoc` are plain public fields
//! here; the `LensFixity`/`LensFixity'` *classes*, which are genuinely
//! polymorphic, survive as the traits [`LensFixity`] and
//! [`LensFixity_`].
//!
//! # Invariants
//!
//! * [`PrecedenceStack`]: never contains [`Precedence::TopCtx`] — pushing it
//!   empties the stack, as `pushPrecedence` does.  An empty stack *is* the top
//!   context.

use crate::position::KillRange;

/* -------------------------------------------------------------------------- */
/* Fixity                                                                     */
/* -------------------------------------------------------------------------- */

/// `Fixity`, `Fixity'`, `FixityLevel`, `Associativity`, `PrecedenceLevel` and
/// the `LensFixity`/`LensFixity'` classes are declared in `Agda.Syntax.Common`
/// upstream, and so they are declared in [`crate::common`] here.  They are
/// re-exported so that this module's public API reads as
/// `Agda.Syntax.Fixity`'s does.
pub use crate::common::{
    default_fixity, no_fixity, no_fixity_, Associativity, Fixity, FixityLevel, Fixity_,
    LensFixity, LensFixity_, PrecedenceLevel,
};

/// Decorating something with a [`Fixity_`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThingWithFixity<X> {
    pub thing: X,
    pub fixity: Fixity_,
}

impl<X> ThingWithFixity<X> {
    pub fn new(thing: X, fixity: Fixity_) -> ThingWithFixity<X> {
        ThingWithFixity { thing, fixity }
    }

    /// The `Functor` instance.
    pub fn map<Y>(self, f: impl FnOnce(X) -> Y) -> ThingWithFixity<Y> {
        ThingWithFixity {
            thing: f(self.thing),
            fixity: self.fixity,
        }
    }
}

impl<X> LensFixity_ for ThingWithFixity<X> {
    fn fixity_with_notation(&self) -> &Fixity_ {
        &self.fixity
    }
    fn fixity_with_notation_mut(&mut self) -> &mut Fixity_ {
        &mut self.fixity
    }
}

impl<X> LensFixity for ThingWithFixity<X> {
    fn fixity(&self) -> &Fixity {
        &self.fixity.fixity
    }
    fn fixity_mut(&mut self) -> &mut Fixity {
        &mut self.fixity.fixity
    }
}

/// Only the decorated thing's ranges are killed, exactly as upstream: the
/// fixity is left alone.
impl<X: KillRange> KillRange for ThingWithFixity<X> {
    fn kill_range(self) -> Self {
        ThingWithFixity {
            thing: self.thing.kill_range(),
            fixity: self.fixity,
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Precedence                                                                 */
/* -------------------------------------------------------------------------- */

/// Do we prefer parens around arguments like `λ x → x` or not?
///
/// See [`lam_brackets`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ParenPreference {
    PreferParen,
    PreferParenless,
}

/// `preferParen`.
pub fn prefer_paren(p: ParenPreference) -> bool {
    p == ParenPreference::PreferParen
}

/// `preferParenless`.
pub fn prefer_parenless(p: ParenPreference) -> bool {
    p == ParenPreference::PreferParenless
}

/// Precedence is associated with a context: the syntactic position a term is
/// being printed in.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Precedence {
    TopCtx,
    FunctionSpaceDomainCtx,
    LeftOperandCtx(Fixity),
    RightOperandCtx(Fixity, ParenPreference),
    FunctionCtx,
    ArgumentCtx(ParenPreference),
    InsideOperandCtx,
    WithFunCtx,
    WithArgCtx,
    DotPatternCtx,
}

impl Precedence {
    /// `argumentCtx_`: argument context preferring parens.
    pub const ARGUMENT_CTX: Precedence = Precedence::ArgumentCtx(ParenPreference::PreferParen);
}

/// `instance Pretty Precedence` is `text . show`.
impl std::fmt::Display for Precedence {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

/// A stack of precedences, innermost last.
///
/// When printing we keep track of a stack of precedences in order to be able to
/// decide whether it is safe to leave out parens around lambdas.
///
/// # Deviation from the Haskell original
///
/// `type PrecedenceStack = [Precedence]`, with the innermost context at the
/// *head*.  This is the same shape — a singly linked list, innermost first —
/// behind an [`Arc`](std::sync::Arc), so that a push shares the whole tail
/// rather than copying it.
///
/// That sharing is load bearing, and a `Vec` here was a genuine quadratic.
/// `annotateExpr` stores the current `ScopeInfo`, precedence stack and all, in
/// *every* node of the abstract syntax, and `toAbstractCtx` pushes one context
/// per level of nesting.  With a `Vec` the node at depth `d` kept its own copy
/// of a `d`-deep stack, so scope checking `t ++ t ++ … ++ t` retained
/// `Θ(n²)` `Precedence`s: 228 MB of the 513 MB peak on a 2000-element chain.
/// Haskell's list shares the tail between the pushed stack and the saved one
/// and pays one cons cell; so does this.
///
/// The invariant (`notElem TopCtx`) and every answer computed are unchanged.
#[derive(Clone, Default)]
pub struct PrecedenceStack(Option<std::sync::Arc<PrecNode>>);

struct PrecNode {
    /// The innermost context.
    p: Precedence,
    /// The number of contexts from here outwards, so that
    /// [`PrecedenceStack::len`] stays `O(1)`.
    len: u32,
    /// The contexts outside this one, shared with whoever else holds them.
    rest: Option<std::sync::Arc<PrecNode>>,
}

impl PrecedenceStack {
    /// The empty stack, equivalent to `TopCtx`.
    pub const fn new() -> PrecedenceStack {
        PrecedenceStack(None)
    }

    /// `pushPrecedence`: pushing `TopCtx` empties the stack, which is what
    /// maintains the invariant that `TopCtx` never occurs in one.
    pub fn push(&mut self, p: Precedence) {
        if p == Precedence::TopCtx {
            self.0 = None;
        } else {
            let len = self.len() as u32 + 1;
            self.0 = Some(std::sync::Arc::new(PrecNode {
                p,
                len,
                rest: self.0.take(),
            }));
        }
    }

    /// [`PrecedenceStack::push`] on a copy, for the printer's reader-monad
    /// style of use.
    pub fn pushed(&self, p: Precedence) -> PrecedenceStack {
        let mut s = self.clone();
        s.push(p);
        s
    }

    /// The innermost context, if the stack is non-empty.
    pub fn top(&self) -> Option<&Precedence> {
        self.0.as_ref().map(|n| &n.p)
    }

    /// `headPrecedence`: the innermost context, `TopCtx` for the empty stack.
    pub fn head_precedence(&self) -> Precedence {
        self.top().cloned().unwrap_or(Precedence::TopCtx)
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    pub fn len(&self) -> usize {
        self.0.as_ref().map_or(0, |n| n.len as usize)
    }

    /// The contexts from innermost to outermost.
    pub fn iter_inside_out(&self) -> impl Iterator<Item = &Precedence> {
        let mut cur = self.0.as_deref();
        std::iter::from_fn(move || {
            let n = cur?;
            cur = n.rest.as_deref();
            Some(&n.p)
        })
    }

    /// The contexts from outermost to innermost, as the old `Vec` stored them.
    /// Only for `Debug` and equality, both of which are cold.
    fn outside_in(&self) -> Vec<&Precedence> {
        let mut v: Vec<&Precedence> = self.iter_inside_out().collect();
        v.reverse();
        v
    }

    /// `invariant`: `TopCtx` never occurs in a stack.
    pub fn invariant(&self) -> bool {
        !self.iter_inside_out().any(|p| *p == Precedence::TopCtx)
    }
}

impl Drop for PrecedenceStack {
    /// Unlink the shared tail iteratively.
    ///
    /// The derived drop recurses once per context, and the stack is as deep as
    /// the user's expression is nested — 200k on generated code.
    fn drop(&mut self) {
        let mut cur = self.0.take();
        while let Some(a) = cur {
            match std::sync::Arc::try_unwrap(a) {
                // Sole owner: keep unlinking.
                Ok(mut n) => cur = n.rest.take(),
                // Shared: the other holders keep the tail alive.
                Err(_) => break,
            }
        }
    }
}

impl PartialEq for PrecedenceStack {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter_inside_out().eq(other.iter_inside_out())
    }
}

impl Eq for PrecedenceStack {}

impl std::fmt::Debug for PrecedenceStack {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("PrecedenceStack")
            .field(&self.outside_in())
            .finish()
    }
}

impl FromIterator<Precedence> for PrecedenceStack {
    /// Builds outermost-first, dropping everything up to and including a
    /// `TopCtx`, as repeated [`PrecedenceStack::push`] would.
    fn from_iter<I: IntoIterator<Item = Precedence>>(iter: I) -> PrecedenceStack {
        let mut s = PrecedenceStack::new();
        for p in iter {
            s.push(p);
        }
        s
    }
}

/* -------------------------------------------------------------------------- */
/* Bracketing                                                                 */
/* -------------------------------------------------------------------------- */

/// Do we need to bracket an operator application of the given fixity in a
/// context with the given precedence?
pub fn op_brackets(f: &Fixity, ps: &PrecedenceStack) -> bool {
    op_brackets_lam(false, f, ps)
}

/// `opBrackets'`: [`op_brackets`], but told whether the last argument is a
/// parenless lambda — `e >>= λ x → e₁` needs more parens than `e >>= e₁`.
pub fn op_brackets_lam(is_lam: bool, f: &Fixity, ps: &PrecedenceStack) -> bool {
    // The Haskell calls this `false`: the answer in all the cases that do not
    // outright require brackets.
    let no = is_lam && lam_brackets(ps);
    match ps.top() {
        // Note the fall-through structure of the Haskell guards: when a clause
        // matches but its guard fails, the *next* clause is tried, and the
        // catch-all is `True`.
        Some(Precedence::LeftOperandCtx(f2)) => match (f.level.level(), f2.level.level()) {
            (Some(n1), Some(n2)) => {
                let both_left =
                    f.assoc == Associativity::LeftAssoc && f2.assoc == Associativity::LeftAssoc;
                if (both_left && n1 >= n2) || n1 > n2 {
                    no
                } else {
                    true
                }
            }
            _ => true,
        },
        Some(Precedence::RightOperandCtx(f2, _)) => match (f.level.level(), f2.level.level()) {
            (Some(n1), Some(n2)) => {
                let both_right =
                    f.assoc == Associativity::RightAssoc && f2.assoc == Associativity::RightAssoc;
                if (both_right && n1 >= n2) || n1 > n2 {
                    no
                } else {
                    true
                }
            }
            _ => true,
        },
        // `TopCtx` cannot occur in a stack; the empty stack means it.
        None
        | Some(Precedence::TopCtx)
        | Some(Precedence::FunctionSpaceDomainCtx)
        | Some(Precedence::InsideOperandCtx)
        | Some(Precedence::WithArgCtx)
        | Some(Precedence::WithFunCtx) => no,
        Some(_) => true,
    }
}

/// Does a lambda-like thing (lambda, let or pi) need brackets in the given
/// context?
///
/// A peculiar thing with lambdas is that they do not need brackets in certain
/// right operand contexts.  To decide we need to look at the whole stack of
/// precedences and not just the innermost one; example:
/// `m₁ >>= (λ x → x) >>= m₂` for a left associative `_>>=_`.
pub fn lam_brackets(ps: &PrecedenceStack) -> bool {
    for p in ps.iter_inside_out() {
        match p {
            // Excluded by the stack invariant.
            Precedence::TopCtx => {
                debug_assert!(false, "TopCtx in a PrecedenceStack");
                return false;
            }
            Precedence::ArgumentCtx(pref) | Precedence::RightOperandCtx(_, pref) => {
                if prefer_paren(*pref) {
                    return true;
                }
                // Otherwise keep looking further out.
            }
            Precedence::FunctionSpaceDomainCtx
            | Precedence::LeftOperandCtx(_)
            | Precedence::FunctionCtx
            | Precedence::InsideOperandCtx
            | Precedence::WithFunCtx
            | Precedence::WithArgCtx
            | Precedence::DotPatternCtx => return true,
        }
    }
    false
}

/// Does a function application need brackets?
pub fn app_brackets(ps: &PrecedenceStack) -> bool {
    app_brackets_lam(false, ps)
}

/// `appBrackets'`: [`app_brackets`], but told whether the argument of the
/// application is a parenless lambda — this is what allows `e + e₁ λ x → e₂`.
pub fn app_brackets_lam(is_lam: bool, ps: &PrecedenceStack) -> bool {
    match ps.top() {
        Some(Precedence::ArgumentCtx(_)) | Some(Precedence::DotPatternCtx) => true,
        _ => is_lam && lam_brackets(ps),
    }
}

/// Does a `with` application need brackets?
pub fn with_app_brackets(ps: &PrecedenceStack) -> bool {
    !matches!(
        ps.top(),
        None | Some(Precedence::TopCtx)
            | Some(Precedence::FunctionSpaceDomainCtx)
            | Some(Precedence::WithFunCtx)
    )
}

/// Does a function space need brackets?
pub fn pi_brackets(ps: &PrecedenceStack) -> bool {
    !ps.is_empty()
}

/// Does a round-fix (closed) notation need brackets?
pub fn round_fix_brackets(ps: &PrecedenceStack) -> bool {
    ps.head_precedence() == Precedence::DotPatternCtx
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::notation::Notation;
    use crate::position::{HasRange, Range};
    use std::cmp::Ordering;

    fn fixity(level: f64, assoc: Associativity) -> Fixity {
        Fixity::new(Range::None, FixityLevel::related(level), assoc)
    }

    fn stack(ps: &[Precedence]) -> PrecedenceStack {
        ps.iter().cloned().collect()
    }

    #[test]
    fn fixity_equality_ignores_the_range() {
        let mut f = fixity(20.0, Associativity::LeftAssoc);
        let g = f.clone();
        f.range = Range::beginning_of_file(crate::position::SrcFile::NONE);
        assert_eq!(f, g);
        assert_eq!(f.cmp(&g), Ordering::Equal);
        assert_ne!(f.range, g.range);
    }

    #[test]
    fn fixity_order_is_by_level_then_associativity() {
        assert!(fixity(10.0, Associativity::NonAssoc) < fixity(20.0, Associativity::NonAssoc));
        assert!(fixity(20.0, Associativity::NonAssoc) < fixity(20.0, Associativity::LeftAssoc));
        // Unrelated sorts below every declared level.
        assert!(Fixity::NONE < fixity(0.0, Associativity::NonAssoc));
    }

    #[test]
    fn fractional_levels_order_and_print() {
        assert!(fixity(0.5, Associativity::NonAssoc) < fixity(1.0, Associativity::NonAssoc));
        assert_eq!(FixityLevel::related(20.0).to_string(), "20");
        assert_eq!(FixityLevel::related(0.5).to_string(), "0.5");
        assert_eq!(FixityLevel::Unrelated.to_string(), "");
        assert_eq!(
            fixity(20.0, Associativity::LeftAssoc).to_string(),
            "infixl 20"
        );
        assert_eq!(Fixity::NONE.to_string(), "");
    }

    #[test]
    fn negative_and_positive_zero_agree() {
        let a = PrecedenceLevel(0.0);
        let b = PrecedenceLevel(-0.0);
        assert_eq!(a, b);
        assert_eq!(a.cmp(&b), Ordering::Equal);
        let hash = |x: PrecedenceLevel| {
            use std::hash::{Hash, Hasher};
            let mut h = rustc_hash::FxHasher::default();
            x.hash(&mut h);
            h.finish()
        };
        assert_eq!(hash(a), hash(b));
    }

    #[test]
    fn fixity_prime_equality_ignores_the_name_range() {
        let mut a = Fixity_::NONE;
        let b = Fixity_::NONE;
        a.name_range = Range::beginning_of_file(crate::position::SrcFile::NONE);
        assert_eq!(a, b);
        // But the range is what `getRange` reports.
        assert_ne!(a.range(), b.range());
        assert!(a.is_null());
    }

    #[test]
    fn kill_range_of_fixity_prime_kills_everything() {
        let f = Fixity_::new(
            Fixity::new(
                Range::beginning_of_file(crate::position::SrcFile::NONE),
                FixityLevel::related(20.0),
                Associativity::LeftAssoc,
            ),
            Notation::new(),
            Range::beginning_of_file(crate::position::SrcFile::NONE),
        )
        .kill_range();
        assert!(f.name_range.is_none());
        assert!(f.fixity.range.is_none());
    }

    #[test]
    fn pushing_top_ctx_empties_the_stack() {
        let mut s = stack(&[Precedence::FunctionCtx, Precedence::WithArgCtx]);
        assert_eq!(s.len(), 2);
        s.push(Precedence::TopCtx);
        assert!(s.is_empty());
        assert!(s.invariant());
        assert_eq!(s.head_precedence(), Precedence::TopCtx);
    }

    #[test]
    fn lam_brackets_looks_through_parenless_contexts() {
        use ParenPreference::*;
        // Empty stack: a lambda at the top level needs no brackets.
        assert!(!lam_brackets(&PrecedenceStack::new()));
        // An argument position preferring parens needs them.
        assert!(lam_brackets(&stack(&[Precedence::ArgumentCtx(
            PreferParen
        )])));
        // A parenless right operand at the top does not ...
        assert!(!lam_brackets(&stack(&[Precedence::RightOperandCtx(
            Fixity::DEFAULT,
            PreferParenless
        )])));
        // ... unless something further out demands them.
        assert!(lam_brackets(&stack(&[
            Precedence::FunctionCtx,
            Precedence::RightOperandCtx(Fixity::DEFAULT, PreferParenless),
        ])));
        // A left operand always needs them.
        assert!(lam_brackets(&stack(&[Precedence::LeftOperandCtx(
            Fixity::DEFAULT
        )])));
    }

    #[test]
    fn op_brackets_respects_associativity() {
        let l20 = fixity(20.0, Associativity::LeftAssoc);
        let r20 = fixity(20.0, Associativity::RightAssoc);
        let n20 = fixity(20.0, Associativity::NonAssoc);

        // `(a + b) + c` with a left associative `+` needs no brackets on the
        // left operand ...
        assert!(!op_brackets(
            &l20,
            &stack(&[Precedence::LeftOperandCtx(l20.clone())])
        ));
        // ... but `a + (b + c)` does, on the right.
        assert!(op_brackets(
            &l20,
            &stack(&[Precedence::RightOperandCtx(
                l20.clone(),
                ParenPreference::PreferParenless
            )])
        ));
        // Mirror image for a right associative operator.
        assert!(!op_brackets(
            &r20,
            &stack(&[Precedence::RightOperandCtx(
                r20.clone(),
                ParenPreference::PreferParenless
            )])
        ));
        assert!(op_brackets(
            &r20,
            &stack(&[Precedence::LeftOperandCtx(r20.clone())])
        ));
        // Non-associative at equal level always brackets.
        assert!(op_brackets(
            &n20,
            &stack(&[Precedence::LeftOperandCtx(n20.clone())])
        ));
    }

    #[test]
    fn op_brackets_respects_levels() {
        let tight = fixity(30.0, Associativity::NonAssoc);
        let loose = fixity(10.0, Associativity::NonAssoc);
        // A tighter operator inside a looser one needs no brackets, either side.
        assert!(!op_brackets(
            &tight,
            &stack(&[Precedence::LeftOperandCtx(loose.clone())])
        ));
        assert!(!op_brackets(
            &tight,
            &stack(&[Precedence::RightOperandCtx(
                loose.clone(),
                ParenPreference::PreferParenless
            )])
        ));
        // A looser one inside a tighter one does.
        assert!(op_brackets(
            &loose,
            &stack(&[Precedence::LeftOperandCtx(tight.clone())])
        ));
        // An operator with no declared level always brackets inside another.
        assert!(op_brackets(
            &Fixity::NONE,
            &stack(&[Precedence::LeftOperandCtx(tight.clone())])
        ));
    }

    #[test]
    fn op_brackets_in_neutral_contexts() {
        let f = fixity(20.0, Associativity::NonAssoc);
        for ctx in [
            PrecedenceStack::new(),
            stack(&[Precedence::FunctionSpaceDomainCtx]),
            stack(&[Precedence::InsideOperandCtx]),
            stack(&[Precedence::WithArgCtx]),
            stack(&[Precedence::WithFunCtx]),
        ] {
            assert!(!op_brackets(&f, &ctx), "{ctx:?}");
        }
        // ... but a parenless trailing lambda can still force them.
        assert!(op_brackets_lam(
            true,
            &f,
            &stack(&[Precedence::FunctionSpaceDomainCtx])
        ));
        assert!(!op_brackets_lam(true, &f, &PrecedenceStack::new()));
        assert!(op_brackets(&f, &stack(&[Precedence::FunctionCtx])));
        assert!(op_brackets(&f, &stack(&[Precedence::DotPatternCtx])));
    }

    #[test]
    fn app_and_pi_and_with_brackets() {
        assert!(!app_brackets(&PrecedenceStack::new()));
        assert!(app_brackets(&stack(&[Precedence::ArgumentCtx(
            ParenPreference::PreferParenless
        )])));
        assert!(app_brackets(&stack(&[Precedence::DotPatternCtx])));
        assert!(!app_brackets(&stack(&[Precedence::FunctionCtx])));
        // A parenless lambda argument brackets exactly when the lambda would.
        assert!(app_brackets_lam(true, &stack(&[Precedence::FunctionCtx])));
        assert!(!app_brackets_lam(true, &PrecedenceStack::new()));

        assert!(!pi_brackets(&PrecedenceStack::new()));
        assert!(pi_brackets(&stack(&[Precedence::FunctionCtx])));

        assert!(!with_app_brackets(&PrecedenceStack::new()));
        assert!(!with_app_brackets(&stack(&[Precedence::WithFunCtx])));
        assert!(!with_app_brackets(&stack(&[
            Precedence::FunctionSpaceDomainCtx
        ])));
        assert!(with_app_brackets(&stack(&[Precedence::WithArgCtx])));

        assert!(round_fix_brackets(&stack(&[Precedence::DotPatternCtx])));
        assert!(!round_fix_brackets(&PrecedenceStack::new()));
    }
}
