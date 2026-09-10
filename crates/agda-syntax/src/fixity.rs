//! Mirrors `Agda.Syntax.Fixity`: fixity, precedence levels, and the
//! "do I need parentheses here?" predicates the pretty-printer runs on.
//!
//! # Deviation from the Haskell original
//!
//! Upstream, the *types* [`Fixity`], [`Fixity_`], [`Associativity`],
//! [`FixityLevel`] and [`PrecedenceLevel`] were moved out of
//! `Agda.Syntax.Fixity` into `Agda.Syntax.Common` (issue #1346, 2019-08-16),
//! purely to break a Haskell import cycle: `Agda.Syntax.Common` needs `Fixity'`
//! for `Notation`, and `Agda.Syntax.Fixity` needs `Agda.Syntax.Common`.  Rust
//! resolves items across modules of a crate without a cycle restriction, so the
//! types live here, where they belong and where a reader looks for them, and
//! `crate::common` should re-export rather than redefine them.  Nothing about
//! their behaviour changes.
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

use crate::notation::Notation;
use crate::position::{HasRange, KillRange, Range};
use std::cmp::Ordering;

/* -------------------------------------------------------------------------- */
/* Fixity                                                                     */
/* -------------------------------------------------------------------------- */

/// Precedence level of an operator, e.g. the `20` in `infixl 20 _+_`.
///
/// # Deviation from the Haskell original
///
/// `type PrecedenceLevel = Double`.  Agda really does accept fractional levels
/// (`infix 0.5 _;_`), so the payload stays a `f64`, but it is wrapped in a
/// newtype in order to carry a total [`Ord`], which `f64` lacks.  The order is
/// [`f64::total_cmp`] on a value normalised so that `-0.0` and `0.0` compare
/// and hash alike, which agrees with Haskell's `Ord Double` on every value the
/// lexer can produce (a finite decimal literal).  `NaN` cannot arise from a
/// fixity declaration; if one were constructed by hand it would compare below
/// everything else rather than being incomparable, which is the one point where
/// this differs from the Haskell.
#[derive(Clone, Copy, Debug, Default)]
pub struct PrecedenceLevel(pub f64);

impl PrecedenceLevel {
    pub const fn new(level: f64) -> PrecedenceLevel {
        PrecedenceLevel(level)
    }

    /// The stored level with `-0.0` normalised to `0.0`, so that `Eq`, `Ord`
    /// and `Hash` agree.
    fn key(self) -> f64 {
        if self.0 == 0.0 {
            0.0
        } else {
            self.0
        }
    }
}

impl PartialEq for PrecedenceLevel {
    fn eq(&self, other: &Self) -> bool {
        self.key().to_bits() == other.key().to_bits()
    }
}
impl Eq for PrecedenceLevel {}
impl PartialOrd for PrecedenceLevel {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for PrecedenceLevel {
    fn cmp(&self, other: &Self) -> Ordering {
        self.key().total_cmp(&other.key())
    }
}
impl std::hash::Hash for PrecedenceLevel {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.key().to_bits().hash(state);
    }
}

/// `toStringWithoutDotZero`: `20`, not `20.0`.
impl std::fmt::Display for PrecedenceLevel {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // Rust's `{}` for `f64` already prints `20` for `20.0` and `0.5` for
        // `0.5`, which is what `show` followed by stripping a `.0` suffix does
        // for every level a fixity declaration can contain.
        write!(f, "{}", self.0)
    }
}

/// The declared precedence level of a name, if it has one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum FixityLevel {
    /// No fixity declared.
    #[default]
    Unrelated,
    /// Fixity level declared as the number.
    Related(PrecedenceLevel),
}

impl FixityLevel {
    /// `Related` from a raw level.
    pub const fn related(level: f64) -> FixityLevel {
        FixityLevel::Related(PrecedenceLevel::new(level))
    }

    /// The `Null` instance: `Unrelated` is the empty level.
    pub fn is_null(self) -> bool {
        matches!(self, FixityLevel::Unrelated)
    }

    /// The level, if related.
    pub fn level(self) -> Option<PrecedenceLevel> {
        match self {
            FixityLevel::Unrelated => None,
            FixityLevel::Related(l) => Some(l),
        }
    }
}

impl std::fmt::Display for FixityLevel {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            FixityLevel::Unrelated => Ok(()),
            FixityLevel::Related(l) => write!(f, "{l}"),
        }
    }
}

/// Associativity of an operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum Associativity {
    #[default]
    NonAssoc,
    LeftAssoc,
    RightAssoc,
}

impl std::fmt::Display for Associativity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Associativity::LeftAssoc => "infixl",
            Associativity::RightAssoc => "infixr",
            Associativity::NonAssoc => "infix",
        })
    }
}

/// Fixity of operators: where the declaration was, how tightly it binds, and
/// which way it associates.
#[derive(Clone, Debug, Default)]
pub struct Fixity {
    /// Range of the whole fixity declaration.
    pub range: Range,
    pub level: FixityLevel,
    pub assoc: Associativity,
}

impl Fixity {
    /// `noFixity`: what a name that has no fixity declaration gets.
    pub const NONE: Fixity = Fixity {
        range: Range::None,
        level: FixityLevel::Unrelated,
        assoc: Associativity::NonAssoc,
    };

    /// `defaultFixity`: `infix 20`, the fixity `Unrelated` names are treated as
    /// having once parsing actually has to happen.
    pub const DEFAULT: Fixity = Fixity {
        range: Range::None,
        level: FixityLevel::related(20.0),
        assoc: Associativity::NonAssoc,
    };

    pub fn new(range: Range, level: FixityLevel, assoc: Associativity) -> Fixity {
        Fixity {
            range,
            level,
            assoc,
        }
    }

    /// The `Null` instance: a fixity is empty when its level is `Unrelated`.
    pub fn is_null(&self) -> bool {
        self.level.is_null()
    }

    /// The key `Eq` and `Ord` compare on.  See the [`PartialEq`] impl.
    fn key(&self) -> (FixityLevel, Associativity) {
        (self.level, self.assoc)
    }
}

/// Two fixities are equal when their level and associativity agree.
///
/// The range is deliberately *not* compared: upstream defines
/// `compare = compare `on` (fixityLevel &&& fixityAssoc)` and `(==)` in terms of
/// `compare`, because fixities are compared to decide bracketing and to merge
/// notations, where the position of the declaration is irrelevant — two
/// `infixl 20` declarations in different files must count as the same fixity.
impl PartialEq for Fixity {
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}
impl Eq for Fixity {}
impl PartialOrd for Fixity {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
/// Ordered by level, then associativity; the range is ignored, as for [`Eq`].
impl Ord for Fixity {
    fn cmp(&self, other: &Self) -> Ordering {
        self.key().cmp(&other.key())
    }
}
impl std::hash::Hash for Fixity {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.key().hash(state);
    }
}

impl HasRange for Fixity {
    fn range(&self) -> Range {
        self.range.clone()
    }
}

impl KillRange for Fixity {
    fn kill_range(self) -> Fixity {
        Fixity {
            range: Range::None,
            ..self
        }
    }
}

/// `infixl 20`, or nothing at all for an unrelated fixity.
impl std::fmt::Display for Fixity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.level {
            FixityLevel::Unrelated => Ok(()),
            FixityLevel::Related(_) => write!(f, "{} {}", self.assoc, self.level),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Notation coupled with fixity                                               */
/* -------------------------------------------------------------------------- */

/// `Fixity'`: a fixity together with the notation declared for the same name.
///
/// The notation is handled like the fixity in the renamer, hence they are
/// grouped together in one type.
#[derive(Clone, Debug, Default)]
pub struct Fixity_ {
    pub fixity: Fixity,
    pub notation: Notation,
    /// Range of the *name* in the fixity declaration.
    ///
    /// Kept separately from `fixity.range` for correct highlighting; see Agda
    /// issue #2140.
    pub name_range: Range,
}

impl Fixity_ {
    /// `noFixity'`.
    pub const NONE: Fixity_ = Fixity_ {
        fixity: Fixity::NONE,
        notation: Notation::new(),
        name_range: Range::None,
    };

    pub fn new(fixity: Fixity, notation: Notation, name_range: Range) -> Fixity_ {
        Fixity_ {
            fixity,
            notation,
            name_range,
        }
    }

    /// The `Null` instance: no fixity *and* no notation.
    pub fn is_null(&self) -> bool {
        self.fixity.is_null() && self.notation.is_empty()
    }
}

/// Equality ignores `name_range`.
///
/// Upstream: `Fixity' f n _ == Fixity' f' n' _ = f == f' && n == n'`.  The
/// range is highlighting information about *this occurrence* of the name, not
/// part of the fixity being declared, so two identical declarations of the same
/// operator in different places are equal.  Note that this is not the same as
/// ignoring all ranges: it is `Fixity`'s own `Eq` (also range-blind) and
/// `Notation`'s (range-blind part by part) that do the rest.
impl PartialEq for Fixity_ {
    fn eq(&self, other: &Self) -> bool {
        self.fixity == other.fixity && self.notation == other.notation
    }
}
impl Eq for Fixity_ {}

/// `getRange` is the *name* range, not the declaration range: the Haskell
/// comment notes that there are ranges in `Fixity` and `Notation` too, but that
/// error reporting wants this one.
impl HasRange for Fixity_ {
    fn range(&self) -> Range {
        self.name_range.clone()
    }
}

/// Kills all ranges, not just `name_range`.
impl KillRange for Fixity_ {
    fn kill_range(self) -> Fixity_ {
        Fixity_ {
            fixity: self.fixity.kill_range(),
            notation: self.notation.kill_range(),
            name_range: Range::None,
        }
    }
}

impl std::fmt::Display for Fixity_ {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.notation.is_empty() {
            write!(f, "{}", self.fixity)
        } else {
            write!(f, "syntax ")?;
            for part in &self.notation {
                write!(f, "{part}")?;
            }
            Ok(())
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Lenses                                                                     */
/* -------------------------------------------------------------------------- */

/// `class LensFixity`: things that contain a [`Fixity`].
pub trait LensFixity {
    fn fixity(&self) -> &Fixity;
    fn fixity_mut(&mut self) -> &mut Fixity;

    /// `set lensFixity`.
    fn set_fixity(&mut self, f: Fixity) {
        *self.fixity_mut() = f;
    }
}

/// `class LensFixity'`: things that contain a [`Fixity_`].
pub trait LensFixity_ {
    fn fixity_with_notation(&self) -> &Fixity_;
    fn fixity_with_notation_mut(&mut self) -> &mut Fixity_;
}

impl LensFixity for Fixity {
    fn fixity(&self) -> &Fixity {
        self
    }
    fn fixity_mut(&mut self) -> &mut Fixity {
        self
    }
}

impl LensFixity for Fixity_ {
    fn fixity(&self) -> &Fixity {
        &self.fixity
    }
    fn fixity_mut(&mut self) -> &mut Fixity {
        &mut self.fixity
    }
}

impl LensFixity_ for Fixity_ {
    fn fixity_with_notation(&self) -> &Fixity_ {
        self
    }
    fn fixity_with_notation_mut(&mut self) -> &mut Fixity_ {
        self
    }
}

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
/// `type PrecedenceStack = [Precedence]` with the innermost context at the
/// *head*.  A cons list is the wrong shape in Rust, so this is a `Vec` with the
/// innermost context at the *end*: [`PrecedenceStack::head_precedence`] is
/// `last`, and the scans in [`lam_brackets`] run back to front.  The invariant
/// (`notElem TopCtx`) and every answer computed are unchanged.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PrecedenceStack(Vec<Precedence>);

impl PrecedenceStack {
    /// The empty stack, equivalent to `TopCtx`.
    pub const fn new() -> PrecedenceStack {
        PrecedenceStack(Vec::new())
    }

    /// `pushPrecedence`: pushing `TopCtx` empties the stack, which is what
    /// maintains the invariant that `TopCtx` never occurs in one.
    pub fn push(&mut self, p: Precedence) {
        if p == Precedence::TopCtx {
            self.0.clear();
        } else {
            self.0.push(p);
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
        self.0.last()
    }

    /// `headPrecedence`: the innermost context, `TopCtx` for the empty stack.
    pub fn head_precedence(&self) -> Precedence {
        self.top().cloned().unwrap_or(Precedence::TopCtx)
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// The contexts from innermost to outermost.
    pub fn iter_inside_out(&self) -> impl Iterator<Item = &Precedence> {
        self.0.iter().rev()
    }

    /// `invariant`: `TopCtx` never occurs in a stack.
    pub fn invariant(&self) -> bool {
        !self.0.contains(&Precedence::TopCtx)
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
