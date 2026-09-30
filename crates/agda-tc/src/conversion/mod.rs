//! `Agda.TypeChecking.Conversion`: the conversion checker.
//!
//! PORTING.md rule 2 licenses subdividing a Haskell module over ~1500 lines
//! into a directory with private submodules and an unchanged *public* path.
//! `Conversion.hs` is 2376 lines, so it is a directory:
//!
//! | submodule | upstream section |
//! |---|---|
//! | this file | `compareTerm`, `compareAs`, `compareTerm'`, `compareType`, `coerce`, the direction/`CompareAs` machinery |
//! | [`atom`] | `compareAtom`, `compareMetas`, `compareDom`, `bothAbsurd` |
//! | [`elims`] | `compareElims`, `compareIrrelevant`, `antiUnify` |
//! | [`sorts`] | `compareSort`, `leqSort`, `equalSort`, and sort reduction |
//! | [`levels`] | `compareLevel`, `leqLevel`, `equalLevel`, and level arithmetic |
//! | [`cubical`] | `compareInterval`, `leqInterval`, `compareTermOnFace` |
//! | [`lossy`] | `--lossy-unification`'s first-order approximation, i.e. the `Def f es =?= Def f es'` arm of `compareAs` |
//!
//! Everything a caller needs is re-exported here, so `agda_tc::conversion::…`
//! is the only path anyone writes.
//!
//! # Deviation from the Haskell original: syntactic equality
//!
//! Upstream opens almost every entry point with
//! `guardPointerEquality … $ SynEq.checkSyntacticEquality …`: a fuel-limited
//! structural walk, plus an `unsafeComparePointers` fast path that is
//! explicitly documented as unreliable.  The persistent arena tier here is
//! hash-consed (`syntax_internal::Terms::intern`), so two structurally equal
//! persistent terms **are the same `TermId`**.  [`syntactically_equal`] is
//! therefore an integer comparison, is exact rather than fuel-limited, and
//! needs no `unsafe`.  It is deliberately *not* applied to scratch ids, where
//! equal terms may have different ids.
//!
//! # What is deferred
//!
//! * **Sized types.**  `compareSizes`, `coerceSize` and `trySizeUniv` need
//!   `TypeChecking/SizedTypes.hs`, which is a detachable module
//!   (PORTING.md rule 3) and is not in this wave.  `AsSizes` therefore falls
//!   back to ordinary term comparison, which is sound but incomplete.
//! * **Injectivity.**  `useInjectivity` needs `TypeChecking/Injectivity.hs`;
//!   the blocked/blocked case falls through to `checkDefinitionalEquality`,
//!   which is what upstream does when injectivity is exhausted.
//! * **The Glue/hcomp/Sub special cases** of `cmpDef` need the builtin table
//!   (`Monad/Builtin.hs`, unported — the same gap `reduce.rs` records for
//!   natural-number literals).  See [`cubical`].

use crate::monad::base::{Comparison, Tc, TCErr, TCM, TypeError, TypeErrorData};
use crate::monad::state::{CompareAsKind, Defn, EtaEquality};
use crate::syntax_internal::{
    AbsKind, Blocker, Elim, Persistent, QNameId, Term, TermId, Tier, Type,
};
use agda_syntax::common::MetaId;

pub mod atom;
pub mod cubical;
pub mod elims;
pub mod levels;
pub mod lossy;
pub mod sorts;

pub use atom::{both_absurd, compare_atom, compare_atom_dir, compare_dom, compare_metas};
pub use cubical::{compare_interval, compare_term_on_face, equal_term_on_face};
pub use elims::{compare_args, compare_elims, compare_irrelevant};
pub use levels::{compare_level, equal_level, leq_level};
pub use sorts::{compare_sort, equal_sort, has_bigger_sort, leq_sort, reduce_sort};

/* -------------------------------------------------------------------------- */
/* CompareAs and CompareDirection                                             */
/* -------------------------------------------------------------------------- */

/// `CompareAs`: what two terms are being compared *as*.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CompareAs {
    /// `AsTermsOf a`.
    AsTermsOf(Type),
    /// `AsSizes`.
    AsSizes,
    /// `AsTypes`.
    AsTypes,
}

impl CompareAs {
    /// The type, when there is one.
    #[must_use]
    pub fn ty(self) -> Option<Type> {
        match self {
            CompareAs::AsTermsOf(a) => Some(a),
            _ => None,
        }
    }
    #[must_use]
    pub fn kind(self) -> CompareAsKind {
        match self {
            CompareAs::AsTermsOf(_) => CompareAsKind::TermsOf,
            CompareAs::AsSizes => CompareAsKind::Sizes,
            CompareAs::AsTypes => CompareAsKind::Types,
        }
    }
}

/// `CompareDirection`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CompareDirection {
    DirEq,
    DirLeq,
    DirGeq,
}

impl CompareDirection {
    /// `fromCmp`.
    #[must_use]
    pub fn from_cmp(cmp: Comparison) -> CompareDirection {
        match cmp {
            Comparison::CmpEq => CompareDirection::DirEq,
            Comparison::CmpLeq => CompareDirection::DirLeq,
        }
    }
    /// `flipCmp`.
    #[must_use]
    pub fn flip(self) -> CompareDirection {
        match self {
            CompareDirection::DirEq => CompareDirection::DirEq,
            CompareDirection::DirLeq => CompareDirection::DirGeq,
            CompareDirection::DirGeq => CompareDirection::DirLeq,
        }
    }
    /// `dirToCmp`: run a comparison in this direction, swapping the arguments
    /// for `DirGeq`.
    pub fn run<A, R>(
        self,
        f: impl FnOnce(Comparison, A, A) -> R,
        u: A,
        v: A,
    ) -> R {
        match self {
            CompareDirection::DirEq => f(Comparison::CmpEq, u, v),
            CompareDirection::DirLeq => f(Comparison::CmpLeq, u, v),
            CompareDirection::DirGeq => f(Comparison::CmpLeq, v, u),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Options                                                                    */
/* -------------------------------------------------------------------------- */

/// The pragma options the conversion checker reads.
///
/// # Where these come from
///
/// [`opts`] projects them out of `TCState`'s
/// [`PragmaOptions`](crate::monad::options::PragmaOptions), which the driver
/// sets once from the command line and the file's `{-# OPTIONS #-}` header.
/// The two switches that are genuine Agda/Mikan *dialect* forks —
/// `sized_types` and `cubical` — are the conjunction of the option and
/// [`crate::dialect::DialectPolicy`] (PORTING.md rule 2: never a `#[cfg]`,
/// never an `if dialect == Mikan`), because Mikan deletes the feature outright
/// and an option cannot re-enable what the dialect does not have.
///
/// This struct stays a separate projection rather than being replaced by
/// `PragmaOptions` itself: it is the *contract of this module* — the ten
/// switches the conversion checker is allowed to branch on — and widening it
/// should be a deliberate edit here rather than a field that appears because
/// somebody added one to the record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Options {
    /// `--prop`.  Off by default upstream.
    pub prop: bool,
    /// `--type-in-type`.  Off by default.
    pub type_in_type: bool,
    /// `--omega-in-omega`.  Off by default.
    pub omega_in_omega: bool,
    /// `--cumulativity`.  Off by default.
    pub cumulativity: bool,
    /// `--level-universe`.  Off by default.
    pub level_universe: bool,
    /// `--guarded`.  Off by default.
    pub guarded: bool,
    /// `--sized-types`: a genuine dialect fork (Mikan deletes it).
    pub sized_types: bool,
    /// `--cubical`: a genuine dialect fork.
    pub cubical: bool,
    /// `--first-order` (lossy unification).  Off by default.
    pub first_order: bool,
    /// `--double-check`.  Off by default.
    pub double_check: bool,
}

/// Read the options out of the state's `PragmaOptions` and dialect policy.
#[must_use]
pub fn opts(tc: &Tc<'_>) -> Options {
    let p = tc.st.policy();
    let o = tc.st.pragma_options();
    Options {
        prop: o.prop_enabled(),
        type_in_type: o.type_in_type(),
        omega_in_omega: o.omega_in_omega,
        cumulativity: o.cumulativity,
        level_universe: o.level_universe,
        guarded: o.guarded,
        // `DialectPolicy::sized_types` is "does this dialect *have* sized
        // types" (Agda yes, Mikan deleted them), which is not the same
        // question as `sizedTypesOption`.  Reading it as the option — which
        // this function used to do — made `--sized-types` permanently *on*
        // for Agda, so `equalSort`'s `Inf u 0` predecessor set contained
        // `SizeUniv` on every run (`Conversion.hs:2018`).  A flag cannot
        // switch on what the dialect deleted, so the two conjoin.
        sized_types: o.sized_types && p.sized_types,
        // Mikan has no non-cubical mode (`DialectPolicy::cubical` is always
        // `true` there), so here the two *dis*join: Agda is cubical iff the
        // flag says so.
        cubical: o.cubical.is_some() || p.cubical,
        first_order: o.first_order,
        double_check: o.double_check,
    }
}

/* -------------------------------------------------------------------------- */
/* Small shared helpers                                                       */
/* -------------------------------------------------------------------------- */

/// Exact syntactic equality, for free.
///
/// See the module header: on the persistent tier the arena is hash-consed, so
/// structural equality *is* handle equality.  Scratch ids are excluded because
/// the scratch tier is bump-allocated and deliberately not interned.
#[must_use]
pub fn syntactically_equal(u: TermId, v: TermId) -> bool {
    u == v && !u.is_scratch()
}

/// Bump the recursion depth, or fail with [`TCErr::DepthExceeded`].
///
/// §6.1 item 3.  Conversion recursion follows the structure of a *type*, which
/// is normally shallow, but a pathological development can nest `Pi`s
/// arbitrarily and a stack overflow is a SIGSEGV rather than an error message.
/// The spine walk in [`elims::compare_elims`] and the occurs check in
/// `meta_vars::occurs` follow *normal forms* instead, and those are explicit
/// machines rather than guarded recursions.
pub fn deeper<R>(
    tc: &mut Tc<'_>,
    what: &'static str,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let limit = tc.st.depth_limit();
    if u32::from(tc.env.call_depth) >= limit {
        return Err(TCErr::DepthExceeded(Box::new(
            crate::monad::base::DepthErrorData {
                what,
                limit,
                call: tc.env.call.clone(),
            },
        )));
    }
    tc.env.call_depth += 1;
    let r = k(tc);
    tc.env.call_depth -= 1;
    r
}

/// `convError`: a conversion failure, suppressed in irrelevant context.
///
/// Upstream: `unlessM (isIrrelevant <$> viewTC eRelevance) (typeError err)`.
/// Comparing in irrelevant position always succeeds.
///
/// # No caller, and none should be added
///
/// Upstream's `convError` (`Conversion.hs:135`) has no call site in Agda 2.9.0
/// either — `Conversion/Errors.hs`'s `failConversion` replaced it, and every
/// conversion failure now names a constructor.  This port used it as a
/// `GenericError` catch-all instead, and that one site owned the entire
/// remaining `GenericError` bucket in both corpora: **48 of 1849 `test/Fail`
/// cases and 50 of 1994 `test/Succeed` cases**, every one of them a guaranteed
/// non-pass, because no golden contains `[GenericError]`.  All eleven call
/// sites now raise the constructor upstream raises at that point
/// ([`not_leq_sort`], [`fail_conversion`]) or, in two cases, do not raise at
/// all because upstream cannot ([`sorts::has_bigger_sort`]).
///
/// Kept because it is the faithful transcription of a function that exists
/// upstream.  A *new* caller would be re-opening the bucket.
pub fn conv_error(tc: &mut Tc<'_>, what: &'static str) -> TCM<()> {
    if agda_syntax::common::is_irrelevant(&tc.env.cold.modality) {
        return Ok(());
    }
    Err(TCErr::TypeError(Box::new(TypeErrorData {
        call: tc.env.call.clone(),
        range: tc.env.cold.range,
        context: crate::monad::context::ContextId::EMPTY,
        checkpoint: tc.env.current_checkpoint,
        kind: TypeError::GenericError(
            format!("conversion failed while comparing {what}s").into_boxed_str(),
        ),
    })))
}

/// Raise a [`TypeError`] the way [`conv_error`] does: same range, same call
/// stack, same suppression in irrelevant context.
///
/// Only the *constructor* moves; the control flow does not.  That matters,
/// because the irrelevance guard is a deviation this module applies uniformly
/// (upstream 2.9.0 does the suppression earlier, in `compareAs'`, and neither
/// `typeError` nor `failConversion` checks `eRelevance` at the raise site).
/// Keeping it uniform means a raise site that changes its name does not also
/// silently change how many programs it rejects.
fn raise_conv(tc: &mut Tc<'_>, kind: TypeError) -> TCM<()> {
    if agda_syntax::common::is_irrelevant(&tc.env.cold.modality) {
        return Ok(());
    }
    Err(TCErr::TypeError(Box::new(TypeErrorData {
        call: tc.env.call.clone(),
        range: tc.env.cold.range,
        context: crate::monad::context::ContextId::EMPTY,
        checkpoint: tc.env.current_checkpoint,
        kind,
    })))
}

/// `NotLeqSort s1 s2` (`Conversion.hs:1442`, `:1556`).
///
/// The two sites that raise it are `leqSort`'s `postponeIfBlocked` and
/// `leqLevel`'s `notok`; the latter wraps its two levels in `Type`, which is
/// the caller's job here too.
pub fn not_leq_sort(
    tc: &mut Tc<'_>,
    s1: crate::syntax_internal::SortId,
    s2: crate::syntax_internal::SortId,
) -> TCM<()> {
    let t1 = tc.st.terms.sort_term(crate::syntax_internal::Tier::Scratch, s1);
    let t2 = tc.st.terms.sort_term(crate::syntax_internal::Tier::Scratch, s2);
    let (lhs, rhs) = (tc.st.terms.promote(t1), tc.st.terms.promote(t2));
    raise_conv(tc, TypeError::NotLeqSort(lhs, rhs))
}

/// `failConversion`: the conversion-failure error, with the terms promoted so
/// the message survives the scratch tier being reclaimed.
///
/// # Which constructor
///
/// Upstream raises one constructor, `ConversionError_`, carrying a
/// `FailedCompareAs` that `typeErrorName` splits on
/// (`Conversion/Errors.hs:259`, `Errors/Names.hs:40`):
///
/// ```haskell
/// as <- case cas of
///   AsTypes     -> pure FailAsTypes            -- [UnequalTypes]
///   AsTermsOf t -> pure $ FailAsTermsOf t t    -- [UnequalTerms]
///   AsSizes     -> do t <- sizeType            -- [UnequalTerms]
///                     pure $ FailAsTermsOf t t
/// ```
///
/// So the tag is decided by the `CompareAs` the comparison ran under, **not**
/// by whether a type is available: `AsSizes` has no type in this port (no
/// `sizeType`), and it is still `UnequalTerms`.  Keying on `a.ty().is_some()`
/// would silently relabel every size comparison.
pub fn fail_conversion(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    m: TermId,
    n: TermId,
    a: CompareAs,
) -> TCM<()> {
    if agda_syntax::common::is_irrelevant(&tc.env.cold.modality) {
        return Ok(());
    }
    let lhs = tc.st.terms.promote(m);
    let rhs = tc.st.terms.promote(n);
    let kind = match a.kind() {
        crate::monad::state::CompareAsKind::Types => {
            TypeError::UnequalTypes { cmp, lhs, rhs }
        }
        crate::monad::state::CompareAsKind::TermsOf
        | crate::monad::state::CompareAsKind::Sizes => {
            let ty = a.ty().map(|t| tc.st.terms.promote_ty(t));
            TypeError::UnequalTerms { cmp, lhs, rhs, ty }
        }
    };
    Err(TCErr::TypeError(Box::new(TypeErrorData {
        call: tc.env.call.clone(),
        range: tc.env.cold.range,
        context: crate::monad::context::ContextId::EMPTY,
        checkpoint: tc.env.current_checkpoint,
        kind,
    })))
}

/// `sameVars`: are two spines the same list of distinct-free variables?
///
/// Precondition, as upstream: the spines have the same length.
#[must_use]
pub fn same_vars(terms: &crate::syntax_internal::Terms, xs: &[Elim], ys: &[Elim]) -> bool {
    xs.len() == ys.len()
        && xs.iter().zip(ys).all(|(x, y)| match (x, y) {
            (Elim::Apply(_, u), Elim::Apply(_, v)) => {
                match (terms.term(*u), terms.term(*v)) {
                    (Term::Var(n, a), Term::Var(m, b)) => n == m && a.is_empty() && b.is_empty(),
                    _ => false,
                }
            }
            _ => false,
        })
}

/// `intersectVars`: if every relevant element of both spines is a variable,
/// the prune list saying which positions differ.
#[must_use]
pub fn intersect_vars(
    terms: &crate::syntax_internal::Terms,
    xs: &[Elim],
    ys: &[Elim],
) -> Option<Vec<bool>> {
    if xs.len() != ys.len() {
        return None;
    }
    let mut out = Vec::with_capacity(xs.len());
    for (x, y) in xs.iter().zip(ys) {
        match (x, y) {
            (Elim::Apply(i, u), Elim::Apply(_, v)) => {
                if agda_syntax::common::is_irrelevant(terms.arg_info(*i)) {
                    // Ignore irrelevant arguments: do not prune.
                    out.push(false);
                    continue;
                }
                match (terms.term(*u), terms.term(*v)) {
                    (Term::Var(n, a), Term::Var(m, b)) if a.is_empty() && b.is_empty() => {
                        out.push(n != m);
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
    }
    Some(out)
}

/// `allApplyElims = mapM isApplyElim` (`Syntax/Internal/Elim.hs:61`): the
/// arguments, if no elimination is a projection.
///
/// `isApplyElim (IApply _ _ r) = Just (defaultArg r)`: a path application
/// counts as applying its interval argument.  This used to answer `None` for
/// an `IApply`, so a meta applied to an interval variable -- `?B i =?= B i`
/// when `compPathP`'s implicit path is inferred -- was not a pattern and was
/// never solved (`Cubical.Foundations.Prelude`'s `compPathP-filler`).
#[must_use]
pub fn all_apply_elims(es: &[Elim]) -> Option<Vec<(crate::syntax_internal::ArgInfoId, TermId)>> {
    es.iter()
        .map(|e| match e {
            Elim::Apply(i, t) => Some((*i, *t)),
            Elim::IApply(_, _, r) => Some((crate::syntax_internal::ArgInfoId::DEFAULT, *r)),
            Elim::Proj(..) => None,
        })
        .collect()
}

/* -------------------------------------------------------------------------- */
/* Entry points                                                               */
/* -------------------------------------------------------------------------- */

/// `equalTerm`.
pub fn equal_term(tc: &mut Tc<'_>, a: Type, u: TermId, v: TermId) -> TCM<()> {
    compare_term(tc, Comparison::CmpEq, a, u, v)
}

/// `equalType`.
pub fn equal_type(tc: &mut Tc<'_>, a: Type, b: Type) -> TCM<()> {
    compare_type(tc, Comparison::CmpEq, a, b)
}

/// `equalAtom`.
pub fn equal_atom(tc: &mut Tc<'_>, a: CompareAs, u: TermId, v: TermId) -> TCM<()> {
    compare_atom(tc, Comparison::CmpEq, a, u, v)
}

/// `compareTerm`.
pub fn compare_term(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    a: Type,
    u: TermId,
    v: TermId,
) -> TCM<()> {
    compare_as(tc, cmp, CompareAs::AsTermsOf(a), u, v)
}

/// `compareType`.
pub fn compare_type(tc: &mut Tc<'_>, cmp: Comparison, a: Type, b: Type) -> TCM<()> {
    compare_as(tc, cmp, CompareAs::AsTypes, a.term, b.term)
}

/// `leqType`.
pub fn leq_type(tc: &mut Tc<'_>, a: Type, b: Type) -> TCM<()> {
    compare_type(tc, Comparison::CmpLeq, a, b)
}

/// `pureCompareAs cmp a u v = pureConversion (pure False) patternViolation
/// (\_ -> pure True) (compareAs cmp a u v)` (`Conversion/Pure.hs`): run the
/// comparison with `envCompareBlocked` on and without touching the meta or
/// constraint state, then restore the state whatever happened.
///
/// # Deviation from the Haskell original
///
/// Upstream's `ePureConversion` makes every meta assignment and every new
/// constraint a pattern violation *at the point it happens*.  Here assignments
/// are refused the same way (`envAssignMetas` off, whose readers raise a
/// pattern violation), and a new constraint is detected afterwards, by the
/// constraint arena having grown; it counts as the caller's `blocker`, i.e. as
/// a flexible block, which is upstream's classification of it.  A type error
/// is `False`, as upstream's `pureConversion` treats `TypeError` as rigid.
pub fn pure_compare_as(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    t: CompareAs,
    u: TermId,
    v: TermId,
    blocker: &crate::syntax_internal::Blocker,
) -> TCM<bool> {
    let mark = tc.st.undo_mark();
    let before = tc.st.constraint_arena_len();
    let r = tc.scoped(
        |e| {
            e.flags.set_compare_blocked(true);
            e.flags.set_assign_metas(false);
        },
        |tc| compare_as(tc, cmp, t, u, v),
    );
    let grew = tc.st.constraint_arena_len() != before;
    tc.st.rollback(mark);
    match r {
        Ok(()) if !grew => Ok(true),
        Ok(()) => crate::monad::base::pattern_violation(blocker.clone()),
        Err(TCErr::PatternErr(b)) if b.is_never() => Ok(false),
        Err(TCErr::PatternErr(b)) => crate::monad::base::pattern_violation(b),
        Err(TCErr::TypeError(_)) => Ok(false),
        Err(e) => Err(e),
    }
}

/// `compareAs`: the meta shortcut, then [`compare_as_prime`].
///
/// The shortcut is what stops the checker unfolding a large term only to
/// discover that one side was an unsolved meta all along.  It is deliberately
/// **not** taken under subtyping (`cmp /= CmpEq`), because assignment is
/// unsound there — upstream's comment of 2012-02-14.
pub fn compare_as(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    a: CompareAs,
    u: TermId,
    v: TermId,
) -> TCM<()> {
    if syntactically_equal(u, v) {
        return Ok(());
    }
    let dir = CompareDirection::from_cmp(cmp);
    let rid = dir.flip();

    // `unlessSubtyping`: at `CmpLeq` the shortcut is unsound *when the type is
    // `Size`*, because sized types have real subtyping.  Upstream tests
    // `isSizeType` for exactly that; with `--sized-types` off nothing is a size
    // type, so the test is vacuously false and the shortcut applies.  With it
    // on we are conservative and fall through, which costs completeness rather
    // than soundness.
    let subtyping = cmp != Comparison::CmpEq && opts(tc).sized_types;

    let (ut, vt) = (tc.st.terms.term(u), tc.st.terms.term(v));
    match (ut, vt) {
        (Term::MetaV(x, _), Term::MetaV(y, _)) if x != y && !subtyping => {
            let us: Vec<Elim> = tc.st.terms.spine(u).to_vec();
            let vs: Vec<Elim> = tc.st.terms.spine(v).to_vec();
            // Try the older meta first (upstream orders on the id).
            // `solve1 `orelse` solve2 `orelse` fallback`.
            let (d1, x1, es1, w1, d2, x2, es2, w2) = if x > y {
                (dir, x, &us, v, rid, y, &vs, u)
            } else {
                (rid, y, &vs, u, dir, x, &us, v)
            };
            if try_shortcut(tc, d1, x1, es1, w1, a) {
                return Ok(());
            }
            if try_shortcut(tc, d2, x2, es2, w2, a) {
                return Ok(());
            }
            compare_as_prime(tc, cmp, a, u, v)
        }
        (Term::MetaV(x, _), _) if !subtyping => {
            let us: Vec<Elim> = tc.st.terms.spine(u).to_vec();
            if try_shortcut(tc, dir, x, &us, v, a) {
                return Ok(());
            }
            compare_as_prime(tc, cmp, a, u, v)
        }
        (_, Term::MetaV(y, _)) if !subtyping => {
            let vs: Vec<Elim> = tc.st.terms.spine(v).to_vec();
            if try_shortcut(tc, rid, y, &vs, u, a) {
                return Ok(());
            }
            compare_as_prime(tc, cmp, a, u, v)
        }
        // `(Def f es, Def f' es') | f == f'`: `--lossy-unification`'s
        // first-order approximation, which sits in this same `case (u, v)`
        // upstream.  [`lossy::try_first_order`] re-tests every guard itself —
        // the flag, the equal head, `unlessSubtyping`, `notFirstOrder` — and
        // returns `false` having changed nothing whenever it declines, or
        // having *rolled back* whatever the attempt did when it fails.  With
        // the flag off (the default) it is one `bool` test and this arm is
        // indistinguishable from the `_` arm below.
        (Term::Def(..), Term::Def(..)) => {
            if lossy::try_first_order(tc, cmp, u, v) {
                return Ok(());
            }
            compare_as_prime(tc, cmp, a, u, v)
        }
        _ => compare_as_prime(tc, cmp, a, u, v),
    }
}

/// `assign` under upstream's `orelse`: attempt the shortcut assignment, and
/// **undo everything it did** if it fails.
///
/// ```haskell
/// -- Should be ok with catchError_ but catchError is much safer since we
/// -- don't rethrow errors.
/// orelse :: TCM () -> TCM () -> TCM ()
/// orelse m h = catchError m (\_ -> h)
/// ```
///
/// # The rollback is the whole point, and its absence was a wrong accept
///
/// `catchError` — not `catchError_` — is `Monad/Base.hs`'s state-restoring
/// handler: on any error other than a `PatternErr` it rewinds the `TCState`
/// to what it was before `m` ran.  Without that rewind, a *failed*
/// speculative assignment still leaves its meta solved, and the fallback then
/// re-runs on a state where the very thing that made the comparison wrong has
/// already been decided — so the fallback succeeds and the error is lost.
///
/// That is not hypothetical.  `assign` calls `wakeupConstraints`, so a
/// constraint parked earlier is re-run *inside* the shortcut, and a genuine
/// `TypeError` from that constraint came straight back here to be discarded.
/// For
///
/// ```agda
/// T true = Unit; T false = Empty
/// data D (b : Bool) : Set where mk : (x : T b) → D b
/// bad : Unit → D false
/// bad = mk
/// ```
///
/// the parked constraint is `Unit ≤ T ?b`; solving `?b := false` while
/// comparing `D ?b` with `D false` wakes it, it reports `Unit ≰ Empty`, and
/// the old code threw that away and retried — on a state where `?b` was
/// already `false`, so the retry compared `D false` with `D false` and said
/// yes.  Both files were accepted, and so was a closed `boom : Empty` built
/// the same way.  See `conversion/tests/solver.rs`'s
/// `a_failed_shortcut_assignment_is_rolled_back`.
///
/// [`try_speculative`](crate::monad::base::try_speculative) is exactly
/// `catchError`, including the deliberate asymmetry that a `PatternErr` is
/// *not* rolled back (Agda issue #2978, and `attemptPruning`'s committed side
/// effects).  Returns `true` when the shortcut succeeded and was committed.
fn try_shortcut(
    tc: &mut Tc<'_>,
    dir: CompareDirection,
    x: MetaId,
    es: &[Elim],
    v: TermId,
    a: CompareAs,
) -> bool {
    crate::monad::base::try_speculative(tc, |tc| shortcut_assign(tc, dir, x, es, v, a)).is_some()
}

/// `compareAs`'s inner `assign`.
fn shortcut_assign(
    tc: &mut Tc<'_>,
    dir: CompareDirection,
    x: MetaId,
    es: &[Elim],
    v: TermId,
    a: CompareAs,
) -> TCM<()> {
    // Already instantiated: retry from the top rather than assigning again.
    if !tc.st.is_open_meta(x) {
        return crate::monad::base::pattern_violation(Blocker::always());
    }
    assign_e(tc, dir, x, es, v, a, move |tc, u, w| {
        compare_as_dir(tc, dir, a, u, w)
    })
}

/// `assignE`: try to solve `x es := v`; if `x` is *projected*, eta-expand it
/// and compare again.
pub fn assign_e(
    tc: &mut Tc<'_>,
    dir: CompareDirection,
    x: MetaId,
    es: &[Elim],
    v: TermId,
    a: CompareAs,
    comp: impl FnOnce(&mut Tc<'_>, TermId, TermId) -> TCM<()>,
) -> TCM<()> {
    match all_apply_elims(es) {
        Some(vs) => crate::meta_vars::assign(tc, dir, x, &vs, v, a),
        None => {
            crate::meta_vars::eta_expand_meta_records(tc, x)?;
            match crate::meta_vars::is_instantiated_meta(tc, x)? {
                Some(u) => {
                    let w = crate::substitute::apply_elims(
                        &mut tc.st.terms,
                        Tier::Scratch,
                        u,
                        es,
                    );
                    comp(tc, w, v)
                }
                // Nothing happened; give up and wait for `x`.
                None => crate::monad::base::pattern_violation(Blocker::UnblockOnMeta(x)),
            }
        }
    }
}

/// `compareAsDir`.
pub fn compare_as_dir(
    tc: &mut Tc<'_>,
    dir: CompareDirection,
    a: CompareAs,
    u: TermId,
    v: TermId,
) -> TCM<()> {
    match dir {
        CompareDirection::DirEq => compare_as_prime(tc, Comparison::CmpEq, a, u, v),
        CompareDirection::DirLeq => compare_as_prime(tc, Comparison::CmpLeq, a, u, v),
        CompareDirection::DirGeq => compare_as_prime(tc, Comparison::CmpLeq, a, v, u),
    }
}

/// `compareAs'`.
pub fn compare_as_prime(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    a: CompareAs,
    m: TermId,
    n: TermId,
) -> TCM<()> {
    match a {
        CompareAs::AsTermsOf(t) => compare_term_prime(tc, cmp, t, m, n),
        // `compareSizes` needs the sized-types module; comparing as ordinary
        // terms is sound (it just misses the size solver's completeness).
        CompareAs::AsSizes => compare_atom(tc, cmp, a, m, n),
        CompareAs::AsTypes => compare_atom(tc, cmp, CompareAs::AsTypes, m, n),
    }
}

/// `compareTerm'`: the type-directed step.
pub fn compare_term_prime(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    a: Type,
    m: TermId,
    n: TermId,
) -> TCM<()> {
    deeper(tc, "compareTerm", |tc| {
        let ab = crate::reduce::whnf(tc, a.term)?;
        let a2 = Type {
            sort: a.sort,
            term: *ab.value(),
        };
        let ba = ab.blocker();
        crate::constraints::catch_value_constraint(
            tc,
            cmp,
            CompareAs::AsTermsOf(a2),
            m,
            n,
            move |tc| {
                crate::constraints::block_on_error(tc, ba.clone(), move |tc| {
                    compare_term_at(tc, cmp, a2, m, n)
                })
            },
        )
    })
}

fn compare_term_at(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    a: Type,
    m: TermId,
    n: TermId,
) -> TCM<()> {
    let sb = sorts::reduce_sort(tc, a.sort)?;
    let s = *sb.value();
    let a = Type { sort: s, term: a.term };
    let bs = sb.blocker();

    // Proof irrelevance: everything in `Prop` is equal.
    if opts(tc).prop && tc.st.terms.sort(s).is_prop() {
        return elims::compare_irrelevant(tc, a, m, n);
    }

    crate::constraints::block_on_error(tc, bs, move |tc| match tc.st.terms.term(a.term) {
        Term::Pi(dom, cod) => equal_fun(tc, cmp, s, dom, cod, m, n),
        Term::Lam(..) => crate::monad::base::impossible(),
        Term::Def(r, _) => {
            // `Def q [] | Just q == mI -> compareInterval cmp a' m n`
            // (`Conversion.hs:549`).
            //
            // # This arm was missing, and its absence made the whole interval
            // lattice dead code
            //
            // [`cubical::compare_interval`] — `leqInterval`, `leqConj`,
            // `decomposeInterval`, De Morgan and all — had **no caller**
            // outside its own unit tests until this line existed, so every
            // comparison at type `I` went to [`compare_atom`] and was decided
            // *syntactically*.  That is sound (it only over-rejects) but it
            // rejects `i ∨ ~ i` against `~ i ∨ i`, which is exactly the
            // comparison `rules::def::system`'s coverage check makes, and it
            // is what `scripts/partial-lhs-oracle.sh`'s `AccSysCover` caught.
            // It is this project's signature defect — a function with no
            // consumer — and it was a *gate*, not an optimisation.
            if tc.st.terms.spine(a.term).is_empty()
                && tc.st.cubical_names().interval == Some(r)
            {
                return cubical::compare_interval(tc, cmp, a, m, n);
            }
            // ```haskell
            // a | Just a == mlvl -> ret do
            //   a <- levelView m
            //   b <- levelView n
            //   nowConversionChecking cmp (Level a) (Level b) (AsTermsOf a') $
            //     equalLevel a b
            // ```
            //
            // where `mlvl = getBuiltin' builtinLevel` (`Conversion.hs:301`).
            //
            // # This arm was missing, and comparison at type `Level` was
            // therefore *syntactic*
            //
            // `compareAtom`'s `unLevel` is only half of upstream's: upstream's
            // `unlevelWithKit` turns `Max 0 []` into `Def primLevelZero []`,
            // while [`levels::un_level`] — which is pure, and so cannot look a
            // builtin up or allocate — only unwraps the `Max 0 [Plus 0 a]`
            // shape and leaves a `ClosedLevel` as a `Term::Level`.  Two
            // `Term::Level` nodes then reach `compare_atom_heads`, which has no
            // arm for them, and **two closed levels of 0 in different arena
            // tiers compared unequal**: `syntactically_equal` is id equality and
            // is exact only in the persistent tier, so it saved every case where
            // both sides came from the same interned node and none where one
            // side was freshly built.
            //
            // That is sound (it only ever over-rejects) and it stayed invisible
            // because a level argument is almost always either a metavariable,
            // which the meta arms assign, or literally the same persistent node
            // on both sides.  It surfaced on `primStringUncons`, whose expected
            // type is the first in this port to carry a **built** closed level:
            // `Primitive.hs`'s `PrimTerm (a, b)` writes `primSigma <#> Level la
            // <#> Level lb`, and `la`/`lb` there are `ClosedLevel 0`.
            //
            // # Deviation: the test is on the head name, not on the term
            //
            // Upstream compares `unEl a'` with the stored `BUILTIN LEVEL` term
            // for equality.  Term equality here is `TermId` equality, which is
            // structural only in the persistent tier (PORTING.md), and `a.term`
            // has just come out of `whnf` in the scratch tier — so the term test
            // would answer `false` for a perfectly good `Level`.  The name test
            // is `Level.hs`'s own `isLevelType`, minus the `reduce` that
            // [`compare_term_prime`] has already done, and it answers the same
            // question: `Def f []` whose `f` is `BUILTIN LEVEL`'s name.
            //
            // `equalLevel` and not `compareLevel cmp`, exactly as upstream:
            // there is no subtyping on levels, so `CmpLeq` here is equality too.
            if tc.st.terms.spine(a.term).is_empty()
                && crate::monad::builtin::get_builtin_name(
                    tc.st,
                    agda_syntax::builtin::BuiltinId::BuiltinLevel,
                ) == Some(r)
            {
                let av = levels::level_view(tc, m)?;
                let bv = levels::level_view(tc, n)?;
                return levels::equal_level(tc, &av, &bv);
            }
            if is_eta_record(tc, r) {
                compare_at_eta_record(tc, cmp, a, r, m, n)
            } else if let crate::monad::builtin::PathView::PathType {
                sort: ps,
                ty: (_, pa),
                lhs: (_, x),
                rhs: (_, y),
                ..
            } = crate::monad::builtin::path_view(tc, a)
            {
                equal_path(tc, cmp, ps, pa, x, y, m, n)
            } else {
                compare_atom(tc, cmp, CompareAs::AsTermsOf(a), m, n)
            }
        }
        _ => compare_atom(tc, cmp, CompareAs::AsTermsOf(a), m, n),
    })
}

/// `equalPath` (`Conversion.hs:472`): the eta rule for paths.
///
/// ```haskell
/// equalPath (PathType s _ l a x y) _ m n = do
///   interval <- el primInterval
///   let (m', n') = raise 1 (m, n) `applyE`
///                    [IApply (raise 1 $ unArg x) (raise 1 $ unArg y) (var 0)]
///   addContext ("i", defaultDom interval) $ cutConversionErrors $
///     compareTerm cmp (El (raise 1 s) $ raise 1 (unArg a) `apply` [argN $ var 0]) m' n'
/// ```
///
/// Two paths are equal when they agree at a fresh interval variable.  Without
/// this, `λ i → p i` and `p` are distinct and a path is only ever equal to
/// itself syntactically.
#[allow(clippy::too_many_arguments)]
fn equal_path(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    s: crate::syntax_internal::SortId,
    a: TermId,
    x: TermId,
    y: TermId,
    m: TermId,
    n: TermId,
) -> TCM<()> {
    let interval = crate::primitive::cubical::base::prim_interval_type(tc)?;
    let terms = &mut tc.st.terms;
    let r1 = crate::substitute::raise_s(terms, 1);
    let (m1, n1, x1, y1, a1) = (
        crate::substitute::apply_subst_term(terms, Tier::Scratch, r1, m),
        crate::substitute::apply_subst_term(terms, Tier::Scratch, r1, n),
        crate::substitute::apply_subst_term(terms, Tier::Scratch, r1, x),
        crate::substitute::apply_subst_term(terms, Tier::Scratch, r1, y),
        crate::substitute::apply_subst_term(terms, Tier::Scratch, r1, a),
    );
    let s1 = crate::substitute::apply_subst_sort(terms, Tier::Scratch, r1, s);
    let v0 = terms.var(Tier::Scratch, 0, &[]);
    let ia = [Elim::IApply(x1, y1, v0)];
    let m2 = crate::substitute::apply_elims(terms, Tier::Scratch, m1, &ia);
    let n2 = crate::substitute::apply_elims(terms, Tier::Scratch, n1, &ia);
    let info = terms.intern_arg_info(agda_syntax::common::default_arg_info());
    let body = crate::substitute::apply_elims(terms, Tier::Scratch, a1, &[Elim::Apply(info, v0)]);
    let bt = Type { sort: s1, term: body };
    let dom = terms.alloc_dom(
        Tier::Scratch,
        crate::syntax_internal::Dom {
            info,
            name: crate::syntax_internal::NamedNameId::NONE,
            is_finite: false,
            tactic: None,
            sort: Some(interval.sort),
            value: interval.term,
        },
    );
    let entry = crate::monad::context::CxEntry {
        name: agda_utils::intern("i"),
        dom,
    };
    tc.add_context(entry, |tc| compare_term(tc, cmp, bt, m2, n2))
}

/// Equality at a function type, accounting for eta.
fn equal_fun(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    s: crate::syntax_internal::SortId,
    dom: crate::syntax_internal::DomId,
    cod: crate::syntax_internal::Abs<Type>,
    m: TermId,
    n: TermId,
) -> TCM<()> {
    let d = *tc.st.terms.dom(dom);
    if d.is_finite {
        // ```haskell
        // equalFun s a@(Pi dom b) m n | domIsFinite dom = do
        //    mp <- fmap getPrimName <$> getBuiltin' builtinIsOne
        //    let dom' = set dIsFinite False dom
        //    let asFn = El s (Pi dom' b)
        //    case unEl $ unDom dom of
        //       Def q [Apply phi]
        //           | Just q == mp -> compareTermOnFace cmp (unArg phi) asFn m n
        //       _                  -> equalFun s (unEl asFn) m n
        // ```
        //
        // A partial element `u : Partial φ A` is only defined on the face `φ`,
        // so two of them are equal when they agree *there*.  Comparing them
        // everywhere rejected `hcomp (doubleComp-faces p r i) (q i)` in
        // `Cubical.Foundations.Prelude`, whose faces agree with the base only
        // on `i ∨ ~ i` -- a false rejection of the cubical library's first
        // real definition.
        let dom2 = tc.st.terms.alloc_dom(
            Tier::Scratch,
            crate::syntax_internal::Dom {
                is_finite: false,
                ..d
            },
        );
        let is_one = crate::monad::builtin::get_builtin_name(
            tc.st,
            agda_syntax::builtin::BuiltinId::BuiltinIsOne,
        );
        let dt = tc.st.terms.dom(dom).as_type().term;
        if let Term::Def(q, _) = tc.st.terms.term(dt) {
            if Some(q) == is_one {
                if let [Elim::Apply(_, phi)] = tc.st.terms.spine(dt)[..] {
                    let pi = tc.st.terms.pi(Tier::Scratch, dom2, cod);
                    let as_fn = Type { sort: s, term: pi };
                    return compare_term_on_face(tc, cmp, phi, as_fn, m, n);
                }
            }
        }
        return equal_fun_plain(tc, cmp, s, dom2, cod, m, n);
    }
    equal_fun_plain(tc, cmp, s, dom, cod, m, n)
}

fn equal_fun_plain(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    _s: crate::syntax_internal::SortId,
    dom: crate::syntax_internal::DomId,
    cod: crate::syntax_internal::Abs<Type>,
    m: TermId,
    n: TermId,
) -> TCM<()> {
    let info = tc.st.terms.dom(dom).info;
    let (mb, nb) = (tc.st.terms.term(m), tc.st.terms.term(n));
    let name = cod.name;
    let entry = crate::monad::context::CxEntry { name, dom };
    match (mb, nb) {
        (Term::Lam(_, bm), Term::Lam(_, bn)) => {
            // Both are lambdas: go under the binder directly.
            // `compareTerm cmp (absBody b) …` — `absBody`, not `unAbs`.
            let body_ty = open_abs_type(tc, cod);
            let (bm, bn) = (open_abs(tc, bm), open_abs(tc, bn));
            tc.add_context(entry, |tc| compare_term(tc, cmp, body_ty, bm, bn))
        }
        _ => {
            // Eta: compare `m x` with `n x` under one more binder.
            let raise1 = crate::substitute::raise_s(&mut tc.st.terms, 1);
            let m1 = crate::substitute::apply_subst_term(
                &mut tc.st.terms,
                Tier::Scratch,
                raise1,
                m,
            );
            let n1 = crate::substitute::apply_subst_term(
                &mut tc.st.terms,
                Tier::Scratch,
                raise1,
                n,
            );
            let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
            let e = [Elim::Apply(info, v0)];
            let m1 = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, m1, &e);
            let n1 = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, n1, &e);
            let body_ty = open_abs_type(tc, cod);
            tc.add_context(entry, |tc| compare_term(tc, cmp, body_ty, m1, n1))
        }
    }
}

/// The body of an `Abs`, with a `NoAbs` weakened so that both sides live under
/// the same binder.
fn open_abs(tc: &mut Tc<'_>, b: crate::syntax_internal::Abs<TermId>) -> TermId {
    match b.kind {
        AbsKind::Abs => b.body,
        AbsKind::NoAbs => {
            let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
            crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, b.body)
        }
    }
}

/// `absBody` at `Abs Type`:
///
/// ```haskell
/// absBody (Abs   _ v) = v
/// absBody (NoAbs _ v) = raise 1 v
/// ```
///
/// The `raise` is the whole point and the arena does not do it for you: `Abs`'s
/// own doc-comment says "`unAbs`.  Danger, as upstream: this does not shift
/// variables."  A `NoAbs` body lives in the *outer* context, so entering the
/// binder and then reading `.body` reads a type whose every loose variable is
/// one too small — the `@0` where `@1` was meant.
///
/// This is exactly the bug that made `f = _::_` fail where `f x xs = x :: xs`
/// checked.  `(x : A) → L A` is an `A.Pi`, so `check_pi_binders` builds
/// `Pi _ (Abs "x" …)`; the ascribed `A → L A` is an `A.Fun`, so `is_type_go`
/// builds `Pi _ (NoAbs "_" …)`.  Comparing the two in `equal_fun_ty` went under
/// the binder with one side unraised and reported `[UnequalTerms]` on `L @0`
/// against `L @1`.  Writing the *same* constructor type without binder names
/// (`c : A → L A`) made both sides `NoAbs` and the file checked, which is why
/// the symptom looked like it was about constructors.
pub(crate) fn open_abs_type(tc: &mut Tc<'_>, b: crate::syntax_internal::Abs<Type>) -> Type {
    match b.kind {
        AbsKind::Abs => b.body,
        AbsKind::NoAbs => {
            let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
            crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, b.body)
        }
    }
}

/// Is `r` a record type with eta?
#[must_use]
pub fn is_eta_record(tc: &Tc<'_>, r: QNameId) -> bool {
    let Some(d) = tc.st.def_id(r).and_then(|i| tc.st.definition(i)) else {
        return false;
    };
    match &d.the_def {
        Defn::Record(rd) => matches!(
            rd.eta_equality,
            EtaEquality::Specified(true) | EtaEquality::Inferred(true)
        ),
        _ => false,
    }
}

/// `compareTerm'`'s eta-record branch.
fn compare_at_eta_record(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    a: Type,
    r: QNameId,
    m: TermId,
    n: TermId,
) -> TCM<()> {
    let ps: Vec<Elim> = tc.st.terms.spine(a.term).to_vec();
    let mb = crate::reduce::whnf(tc, m)?;
    let nb = crate::reduce::whnf(tc, n)?;
    let (m, n) = (*mb.value(), *nb.value());
    let is_meta = |tc: &Tc<'_>, t: TermId| matches!(tc.st.terms.term(t), Term::MetaV(..));

    if is_meta(tc, m) || is_meta(tc, n) {
        return compare_atom(tc, cmp, CompareAs::AsTermsOf(a), m, n);
    }
    let m_neutral = is_neutral(tc, &mb);
    let n_neutral = is_neutral(tc, &nb);
    if m_neutral && n_neutral {
        // Do not eta-expand two neutrals.
        return compare_atom(tc, cmp, CompareAs::AsTermsOf(a), m, n);
    }
    match (
        atom::eta_expand_record(tc, r, &ps, m)?,
        atom::eta_expand_record(tc, r, &ps, n)?,
    ) {
        (Some((tel, ms)), Some((_, ns))) => {
            // No subtyping on record terms, but record *constructors* are
            // covariant in their arguments (test/succeed/CovariantConstructors).
            let raised = crate::substitute::raise_s(&mut tc.st.terms, tel.len() as u32);
            let inner =
                crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, raised, a);
            let cty = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &tel, inner);
            let con = record_con(tc, r).expect("an eta record has a constructor");
            let head =
                tc.st
                    .terms
                    .con(Tier::Scratch, con, agda_syntax::common::ConOrigin::ConOSystem, &[]);
            let pol = vec![crate::monad::state::Polarity::Invariant; ms.len()];
            let pol = if cmp == Comparison::CmpLeq {
                vec![crate::monad::state::Polarity::Covariant; ms.len()]
            } else {
                pol
            };
            elims::compare_args(tc, &pol, &[], cty, head, &ms, &ns)
        }
        // Agda #8636: eta expansion can fail if a term is a constructor of a
        // *different* record type.  Fall back to atomic comparison, which
        // produces a proper conversion error rather than an internal one.
        _ => compare_atom(tc, cmp, CompareAs::AsTermsOf(a), m, n),
    }
}

/// The constructor of a record type.
#[must_use]
pub fn record_con(tc: &Tc<'_>, r: QNameId) -> Option<crate::syntax_internal::ConHeadId> {
    let d = tc.st.def_id(r).and_then(|i| tc.st.definition(i))?;
    match &d.the_def {
        Defn::Record(rd) => Some(rd.con_head),
        _ => None,
    }
}

/// `isNeutral`: a reduct that no further instantiation can make reduce.
fn is_neutral(tc: &Tc<'_>, b: &crate::syntax_internal::Blocked<TermId>) -> bool {
    use crate::syntax_internal::Blocked;
    let t = *b.value();
    if matches!(b, Blocked::Blocked(..)) {
        return false;
    }
    match tc.st.terms.term(t) {
        Term::Con(..) => false,
        // A definition by copatterns can still reduce when projected.
        Term::Def(q, _) => !uses_copatterns(tc, q),
        _ => true,
    }
}

fn uses_copatterns(tc: &Tc<'_>, q: QNameId) -> bool {
    tc.st
        .def_id(q)
        .and_then(|i| tc.st.definition(i))
        .is_some_and(|d| d.copattern_lhs)
}

/* -------------------------------------------------------------------------- */
/* Speculation                                                                */
/* -------------------------------------------------------------------------- */

/// `tryConversion'`: run a conversion problem, keeping its effects only if it
/// both succeeds *and* leaves no new constraints behind.
///
/// The rollback is [`crate::monad::base::try_speculative`]'s, i.e. the journal,
/// **not** upstream's whole-state snapshot.  Note that `PatternErr` still does
/// not roll back — see the comment on `try_speculative`, Agda issue #2978 and
/// the +20%-on-the-standard-library measurement it records.
pub fn try_conversion(tc: &mut Tc<'_>, f: impl FnOnce(&mut Tc<'_>) -> TCM<()>) -> bool {
    try_conversion_opt(tc, f).is_some()
}

/// [`try_conversion`] returning the result.
pub fn try_conversion_opt<T>(
    tc: &mut Tc<'_>,
    f: impl FnOnce(&mut Tc<'_>) -> TCM<T>,
) -> Option<T> {
    crate::monad::base::try_speculative(tc, |tc| crate::constraints::no_constraints(tc, f))
}

/// `coerce`, degraded to `compareType`.
///
/// # What is deferred
///
/// Upstream's `coerce` inserts hidden arguments and then calls `coerceSize`.
/// Inserting implicit arguments is `Rules/Application.hs` (Wave 4) and
/// `coerceSize` is the sized-types module, so this wave's `coerce` is exactly
/// the subtyping check, which is what `coerce` degenerates to when neither
/// applies.
pub fn coerce(tc: &mut Tc<'_>, cmp: Comparison, v: TermId, t1: Type, t2: Type) -> TCM<TermId> {
    // `blockTerm t2 $ do …`: the coerced term is only valid once the type
    // comparison is discharged, so if it leaves constraints behind the result
    // is a meta blocked on that problem rather than `v` itself.
    //
    // # This was missing, and its absence was a wrong accept
    //
    // `test/Fail/Issue1258`: `Beta = Alpha` checks `Alpha : Bool` against
    // `Foo Alpha`, where `Alpha = _`.  `Bool =< Foo _15` cannot be decided,
    // so upstream's `Beta` is a *blocked* meta, and a later `Beta == false`
    // cannot see through it.  Here `Beta` was `Alpha` outright, the later
    // comparison assigned `_15 := false`, the stuck constraint then solved,
    // and the file was accepted -- which only stayed hidden while
    // `constraints_for_problem` counted the `UnBlock` of a blocked term as
    // one of its own problem's constraints and so never woke it.
    let mut out = v;
    let pid = crate::constraints::new_problem(tc, |tc| {
        out = coerce_unblocked(tc, cmp, v, t1, t2)?;
        Ok(())
    })?;
    crate::meta_vars::block_term_on_problem(tc, t2, out, pid)
}

/// The body of `coerce` under `blockTerm` (`Conversion.hs:1311`):
///
/// ```haskell
/// TelV tel1 b1 <- telViewUpTo' (-1) notVisible t1
/// TelV tel2 b2 <- telViewUpTo' (-1) notVisible t2
/// let n = size tel1 - size tel2
/// if n <= 0 then fallback else do
///   ifBlocked b2 (\ _ _ -> fallback) $ \ _ _ -> do
///     (args, t1') <- implicitArgs n notVisible t1
///     let v' = v `apply` args
///     v' <$ coerceSize cmp v' t1' t2
/// where
///   fallback = v <$ coerceSize cmp v t1 t2
/// ```
///
/// `coerceSize` is `compareType` unless sized types are on; sized types are
/// not ported (see the module header), so it is `compareType` here.
fn coerce_unblocked(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    v: TermId,
    t1: Type,
    t2: Type,
) -> TCM<TermId> {
    let n1 = leading_not_visible(tc, t1)?;
    let (n2, b2) = {
        let mut t = t2;
        let mut n = 0usize;
        loop {
            let b = crate::reduce::whnf(tc, t.term)?;
            let head = *b.value();
            let Term::Pi(dom, cod) = tc.st.terms.term(head) else {
                break (n, b);
            };
            let info = tc.st.terms.dom(dom).info;
            if agda_syntax::common::visible(&tc.st.terms.arg_info(info).hiding) {
                break (n, b);
            }
            n += 1;
            // Only the count matters; the body is opened under a dummy so that
            // a dependent codomain can still be inspected.
            let d = tc.st.terms.dummy(Tier::Scratch, agda_utils::intern("coerce"), &[]);
            t = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, cod, d);
        }
    };
    if n1 <= n2 || matches!(b2, crate::syntax_internal::Blocked::Blocked(..)) {
        compare_type(tc, cmp, t1, t2)?;
        return Ok(v);
    }
    let n = n1 - n2;
    let (args, t1p) = implicit_args_n(tc, n, t1)?;
    let vp = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, v, &args);
    compare_type(tc, cmp, t1p, t2)?;
    Ok(vp)
}

/// `size tel` of `telViewUpTo' (-1) notVisible t`.
fn leading_not_visible(tc: &mut Tc<'_>, mut t: Type) -> TCM<usize> {
    let mut n = 0usize;
    loop {
        let b = crate::reduce::whnf(tc, t.term)?;
        let head = b.ignore();
        let Term::Pi(dom, cod) = tc.st.terms.term(head) else {
            return Ok(n);
        };
        let info = tc.st.terms.dom(dom).info;
        if agda_syntax::common::visible(&tc.st.terms.arg_info(info).hiding) {
            return Ok(n);
        }
        n += 1;
        let d = tc.st.terms.dummy(Tier::Scratch, agda_utils::intern("coerce"), &[]);
        t = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, cod, d);
    }
}

/// `implicitArgs n notVisible t`: insert metas for the first `n` leading
/// non-visible domains of `t`, with `newMetaArg`'s dispatch (an instance
/// domain gets an instance meta).
fn implicit_args_n(tc: &mut Tc<'_>, n: usize, mut t: Type) -> TCM<(Vec<Elim>, Type)> {
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        let b = crate::reduce::whnf(tc, t.term)?;
        let head = b.ignore();
        let Term::Pi(dom, cod) = tc.st.terms.term(head) else {
            break;
        };
        let info = tc.st.terms.dom(dom).info;
        let h = tc.st.terms.arg_info(info).hiding;
        if agda_syntax::common::visible(&h) {
            break;
        }
        let a = crate::rules::term::dom_type(tc, dom);
        let (_, u) = crate::rules::application::inserted_meta(tc, h, a)?;
        out.push(Elim::Apply(info, u));
        t = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, cod, u);
    }
    Ok((out, t))
}

/// Promote a [`CompareAs`] so that it can be stored in a constraint.
pub(crate) fn promote_as(tc: &mut Tc<'_>, a: CompareAs) -> (CompareAsKind, Persistent<Type>) {
    match a {
        CompareAs::AsTermsOf(t) => (CompareAsKind::TermsOf, tc.st.terms.promote_ty(t)),
        CompareAs::AsSizes | CompareAs::AsTypes => (a.kind(), dummy_type(tc)),
    }
}

/// The `ty` field of a `ValueCmp` that has no meaningful type.
pub(crate) fn dummy_type(tc: &mut Tc<'_>) -> Persistent<Type> {
    let s = tc
        .st
        .terms
        .dummy_s(Tier::Persistent, agda_utils::intern("CompareAs"));
    let t = tc.st.terms.dummy(
        Tier::Persistent,
        agda_utils::intern("CompareAs"),
        &[],
    );
    tc.st.terms.promote_ty(Type { sort: s, term: t })
}

/// Rebuild a [`CompareAs`] from a stored constraint.
pub(crate) fn unpromote_as(kind: CompareAsKind, ty: Persistent<Type>) -> CompareAs {
    match kind {
        CompareAsKind::TermsOf => CompareAs::AsTermsOf(ty.get()),
        CompareAsKind::Sizes => CompareAs::AsSizes,
        CompareAsKind::Types => CompareAs::AsTypes,
    }
}

#[cfg(test)]
mod tests;
