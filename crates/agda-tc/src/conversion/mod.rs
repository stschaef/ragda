//! `Agda.TypeChecking.Conversion`: the conversion checker.
//!
//! A Haskell module over ~1500 lines may be subdivided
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
//!   and is not in this wave.  `AsSizes` therefore falls
//!   back to ordinary term comparison, which is sound but incomplete.
//! * **Injectivity.**  `useInjectivity` is [`crate::injectivity`]; see its
//!   module header for the steps it does less than upstream.  The
//!   blocked/blocked case is upstream's pure `checkDefinitionalEquality`
//!   ([`pure_compare_as`]).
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
pub mod syn_eq;

pub use atom::{both_absurd, is_absurd_lambda_name, compare_atom, compare_atom_dir, compare_dom, compare_metas};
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
/// `sized_types` is the conjunction of the option and
/// [`crate::dialect::DialectPolicy`]'s subsystem switch (never a
/// `#[cfg]`), because an option cannot re-enable a subsystem the
/// policy has switched off.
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
    /// `--sized-types`, conjoined with the policy's subsystem switch.
    pub sized_types: bool,
    /// `--cubical`.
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
        // `DialectPolicy::sized_types` is "is the sized-types subsystem
        // present at all", which is not the same question as
        // `sizedTypesOption`.  Reading it as the option — which
        // this function used to do — made `--sized-types` permanently *on*
        // for Agda, so `equalSort`'s `Inf u 0` predecessor set contained
        // `SizeUniv` on every run (`Conversion.hs:2018`).  A flag cannot
        // switch on a subsystem the policy has off, so the two conjoin.
        sized_types: o.sized_types && p.sized_types,
        cubical: o.cubical.is_some(),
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

/// Upstream's syntactic `==` on two terms (`Eq Term`), for a site that used
/// to compare promoted handles.  Handle equality on the persistent tier is
/// structural equality *including* the occurrence spellings a name handle
/// carries (`syntax_internal::QNameId`), which `Eq QName` ignores: a type
/// written `QName` through `renaming (Name to QName)` is a different handle
/// from the builtin's `Name` (`Succeed/Issue1221`).  Handle equality is
/// still the fast path; [`crate::rules::with::equal_sy`] (upstream's `Eq`,
/// ignoring what it ignores) decides the rest.
pub fn same_term_upto_spelling(tc: &mut Tc<'_>, u: TermId, v: TermId) -> bool {
    let pu = tc.st.terms.promote(u).get();
    let pv = tc.st.terms.promote(v).get();
    pu == pv || crate::rules::with::equal_sy(&tc.st.terms, pu, pv)
}

/// Recurse in conversion, growing the stack on demand (`agda_utils::stack`).
///
/// Conversion recursion follows the structure of a *type* (and of terms under
/// binders), which a development can nest arbitrarily; upstream has no limit,
/// and neither has this.  `what` names the recursion, for profiles.
/// The spine walk in [`elims::compare_elims`] and the occurs check in
/// `meta_vars::occurs` follow *normal forms* instead, and those are explicit
/// machines rather than guarded recursions.
pub fn deeper<R>(
    tc: &mut Tc<'_>,
    what: &'static str,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let _ = what;
    agda_utils::stack::ensure_sufficient_stack(|| k(tc))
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
        range: tc.error_cold_range(),
        context: crate::monad::context::ContextId::EMPTY,
        checkpoint: tc.env.current_checkpoint,
        site: 0,
        kind: TypeError::GenericError(
            format!("conversion failed while comparing {what}s").into_boxed_str(),
        ),
    })))
}

/// Raise a [`TypeError`] with the range and call stack [`conv_error`] uses.
///
/// # No suppression in irrelevant context
///
/// This used to return `Ok(())` when the ambient relevance was irrelevant,
/// as [`conv_error`] does, on the claim that upstream suppresses there
/// "earlier, in `compareAs'`".  It does not: `compareAs'`
/// (`Conversion.hs:271-275`) dispatches straight to `compareTerm'`,
/// `compareSizes` or `compareAtom`, `typeError` and `failConversion` do not
/// read `eRelevance`, and `convError` has no caller.  An irrelevant argument
/// is still type checked (`f : .⊥ → ⊤` at `f tt` is `[UnequalTypes]` in
/// agda 2.9.0), and so is the body of an irrelevant definition; the
/// suppression accepted both, ill typed (wrong accepts on default options).
/// The irrelevant *comparisons* upstream does skip are skipped where it
/// skips them, in `compareIrrelevant` and `compareElims`' irrelevant
/// arguments.
fn raise_conv(tc: &mut Tc<'_>, kind: TypeError, site: u32) -> TCM<()> {
    Err(TCErr::TypeError(Box::new(TypeErrorData {
        call: tc.env.call.clone(),
        range: tc.error_cold_range(),
        context: crate::monad::context::ContextId::EMPTY,
        checkpoint: tc.env.current_checkpoint,
        site,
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
    // `agda-cli` does not print the two sorts of a refused `NotLeqSort`, so a
    // census cannot bucket these raises by shape without a rebuild.  Same
    // shape as `RAGDA_COVER_DEBUG`: env-gated, one `var_os` on the raise path.
    if std::env::var_os("RAGDA_SORT_DEBUG").is_some() {
        eprintln!(
            "SORTDEBUG NotLeqSort {} <= {} call={:?}",
            agda_syntax::common::pretty::render(&crate::pretty::raw_sort(&tc.st.terms, s1)),
            agda_syntax::common::pretty::render(&crate::pretty::raw_sort(&tc.st.terms, s2)),
            tc.env.call.as_ref().map(|c| format!("{:?}", c.call).chars().take(300).collect::<String>()),
        );
    }
    let t1 = tc.st.terms.sort_term(crate::syntax_internal::Tier::Scratch, s1);
    let t2 = tc.st.terms.sort_term(crate::syntax_internal::Tier::Scratch, s2);
    // The two sorts as of the throw, for the body (`error_pretty`).
    let site = crate::error_pretty::record_error_site(tc, &[t1, t2]);
    let (lhs, rhs) = (tc.st.terms.promote(t1), tc.st.terms.promote(t2));
    raise_conv(tc, TypeError::NotLeqSort(lhs, rhs), site)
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
    // No suppression in irrelevant context: see [`raise_conv`].
    // ```haskell
    // typeError case (l, r) of
    //   (Sort MetaS{} , t            ) -> ShouldBeASort $ El __IMPOSSIBLE__ t
    //   (s            , Sort MetaS{} ) -> ShouldBeASort $ El __IMPOSSIBLE__ s
    //   (Sort DefS{}  , t            ) -> ShouldBeASort $ El __IMPOSSIBLE__ t
    //   (s            , Sort DefS{}  ) -> ShouldBeASort $ El __IMPOSSIBLE__ s
    // ```
    // (`Conversion/Errors.hs:262-266`).  The sort of the reported type is
    // never inspected upstream (`__IMPOSSIBLE__`); `Set₀` stands in.
    let odd_sort = |tc: &Tc<'_>, t: TermId| match tc.st.terms.term(t) {
        Term::Sort(s) => matches!(
            tc.st.terms.sort(s),
            crate::syntax_internal::Sort::MetaS(..) | crate::syntax_internal::Sort::DefS(..)
        ),
        _ => false,
    };
    let other = if odd_sort(tc, m) {
        Some(n)
    } else if odd_sort(tc, n) {
        Some(m)
    } else {
        None
    };
    if let Some(t) = other {
        let l0 = tc.st.terms.closed_level(Tier::Persistent, 0);
        let s0 = tc
            .st
            .terms
            .univ_sort(Tier::Persistent, crate::syntax_internal::Univ::UType, l0);
        let ty = tc.st.terms.promote_ty(Type { sort: s0, term: t });
        return Err(TCErr::TypeError(Box::new(TypeErrorData {
            call: tc.env.call.clone(),
            range: tc.error_cold_range(),
            context: crate::monad::context::ContextId::EMPTY,
            checkpoint: tc.env.current_checkpoint,
            site: 0,
            kind: TypeError::ShouldBeASort(ty),
        })));
    }
    let lhs = tc.st.terms.promote(m);
    let rhs = tc.st.terms.promote(n);
    // `RAGDA_CONV_DEBUG`: the two terms, raw, at every conversion failure
    // (including ones a speculative caller catches).
    if std::env::var_os("RAGDA_CONV_DEBUG").is_some() {
        eprintln!(
            "conv-fail: {}  /=  {}",
            agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, m)),
            agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, n))
        );
    }
    // `AsSizes -> do t <- sizeType; pure $ FailAsTermsOf t t`
    // (`Conversion/Errors.hs:263`).
    let fail_ty = match a.kind() {
        crate::monad::state::CompareAsKind::Sizes => crate::sized_types::size_type(tc).ok(),
        _ => a.ty(),
    };
    let kind = match a.kind() {
        crate::monad::state::CompareAsKind::Types => {
            TypeError::UnequalTypes { cmp, lhs, rhs, zip: crate::monad::base::ConvZip::stop() }
        }
        crate::monad::state::CompareAsKind::TermsOf
        | crate::monad::state::CompareAsKind::Sizes => {
            let ty = fail_ty.map(|t| tc.st.terms.promote_ty(t));
            TypeError::UnequalTerms { cmp, lhs, rhs, ty, zip: crate::monad::base::ConvZip::stop() }
        }
    };
    // The printing site, recorded only by a run that renders error bodies.
    let site = if crate::error_pretty::recording(tc) {
        match fail_ty {
            Some(t) => crate::error_pretty::record_error_site(tc, &[m, n, t.term]),
            None => crate::error_pretty::record_error_site(tc, &[m, n]),
        }
    } else {
        0
    };
    Err(TCErr::TypeError(Box::new(TypeErrorData {
        call: tc.env.call.clone(),
        range: tc.error_cold_range(),
        context: crate::monad::context::ContextId::EMPTY,
        checkpoint: tc.env.current_checkpoint,
        site,
        kind,
    })))
}

/// `addConversionContext ext cont` (`Conversion/Errors.hs:285-305`): push a
/// frame onto a *floating* conversion error raised by `k`.
pub fn add_conversion_context<T>(
    tc: &mut Tc<'_>,
    frame: crate::monad::base::ConvFrame,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<T>,
) -> TCM<T> {
    use crate::monad::base::ConvZip;
    match k(tc) {
        Err(TCErr::TypeError(mut d)) => {
            if let TypeError::UnequalTerms { zip: ConvZip::Floating(fs), .. }
            | TypeError::UnequalTypes { zip: ConvZip::Floating(fs), .. } = &mut d.kind
            {
                fs.push(frame);
                // `catchConversionContext` rebuilds the error's closure here
                // (`buildClosure`), keeping only the old `eCall`: the error's
                // `envRange` becomes this frame's.  So a sort mismatch under
                // `CheckMetaSolution (getRange mvar)` is reported where the
                // enclosing comparison ran, not at the meta (`test/Fail/Issue659`).
                // A range this port does not compute here keeps the old one.
                let cold = tc.error_cold_range();
                if !matches!(tc.st.side.range(cold), agda_syntax::position::Range::None) {
                    d.range = cold;
                } else if let Ok(r) = tc.env_range() {
                    if !matches!(r, agda_syntax::position::Range::None) {
                        d.range = tc.st.side.intern_range(r);
                    }
                }
            }
            Err(TCErr::TypeError(d))
        }
        r => r,
    }
}

/// `nowConversionChecking cmp l r cas cont` (`Conversion/Errors.hs:365-389`):
/// replace a floating conversion error from `k` by the failure of this
/// comparison, with an empty zipper.
pub fn now_conversion_checking<T>(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    l: TermId,
    r: TermId,
    a: CompareAs,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<T>,
) -> TCM<T> {
    use crate::monad::base::ConvZip;
    match k(tc) {
        Err(TCErr::TypeError(d))
            if matches!(
                &d.kind,
                TypeError::UnequalTerms { zip: ConvZip::Floating(_), .. }
                    | TypeError::UnequalTypes { zip: ConvZip::Floating(_), .. }
            ) =>
        {
            fail_conversion(tc, cmp, l, r, a)?;
            // `fail_conversion` returns `Ok` only under irrelevance, where
            // upstream's `typeError` would still have thrown; keep `k`'s
            // error rather than invent a value.
            Err(TCErr::TypeError(d))
        }
        r => r,
    }
}

/// `cutConversionErrors cont` (`Conversion/Errors.hs:391-405`): flatten a
/// floating conversion error from `k`, fixing its tag, so that it collects
/// no further context.
pub fn cut_conversion_errors<T>(
    tc: &mut Tc<'_>,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<T>,
) -> TCM<T> {
    match k(tc) {
        Err(TCErr::TypeError(mut d)) => {
            d.kind = cut_conversion_error(d.kind);
            Err(TCErr::TypeError(d))
        }
        r => r,
    }
}

/// The pure part of [`cut_conversion_errors`]: `flattenConversionError` on
/// one error, as far as its tag is concerned.
fn cut_conversion_error(kind: TypeError) -> TypeError {
    use crate::monad::base::{flatten_is_terms, ConvZip};
    match kind {
        TypeError::UnequalTerms { cmp, lhs, rhs, ty, zip: ConvZip::Floating(fs) } => {
            let here = ConvZip::seeks_to_stop(&fs);
            let binders = ConvZip::seek_binders(&fs);
            if flatten_is_terms(&fs, true) {
                TypeError::UnequalTerms { cmp, lhs, rhs, ty, zip: ConvZip::Finished { here, binders } }
            } else {
                TypeError::UnequalTypes { cmp, lhs, rhs, zip: ConvZip::Finished { here, binders } }
            }
        }
        TypeError::UnequalTypes { cmp, lhs, rhs, zip: ConvZip::Floating(fs) } => {
            let here = ConvZip::seeks_to_stop(&fs);
            let binders = ConvZip::seek_binders(&fs);
            if flatten_is_terms(&fs, false) {
                // The reified terms' types are not tracked (only the tag is);
                // the message prints without them.
                TypeError::UnequalTerms { cmp, lhs, rhs, ty: None, zip: ConvZip::Finished { here, binders } }
            } else {
                TypeError::UnequalTypes { cmp, lhs, rhs, zip: ConvZip::Finished { here, binders } }
            }
        }
        k => k,
    }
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

/// All the eliminations, if the spine is applications only.
#[must_use]
pub fn all_apply_elims(es: &[Elim]) -> Option<Vec<(crate::syntax_internal::ArgInfoId, TermId)>> {
    es.iter()
        .map(|e| match e {
            Elim::Apply(i, t) => Some((*i, *t)),
            _ => None,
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
    crate::stats::bump(crate::stats::Counter::CompareType);
    // `compareType = workOnTypes $ …` (`Conversion.hs:1291`): only its
    // `typeLevelReductions` half is modelled, the identity unless reductions
    // were restricted (the confluence checker's `onlyReduceTypes`).
    let allowed = tc.env.allowed_reductions.type_level();
    tc.scoped(
        |e| e.allowed_reductions = allowed,
        |tc| compare_as(tc, cmp, CompareAs::AsTypes, a.term, b.term),
    )
}

/// `leqType`.
pub fn leq_type(tc: &mut Tc<'_>, a: Type, b: Type) -> TCM<()> {
    compare_type(tc, Comparison::CmpLeq, a, b)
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
    // A scratch-reclamation point: a comparison returns nothing, so once it
    // has succeeded and the state it touched is promoted
    // (`TCState::promote_since`, which also promotes what the journal of an
    // enclosing speculation recorded since the mark), everything it built is
    // garbage.  Not on an error or a postponement (`Err`), whose payload may
    // carry terms.
    if tc.st.terms.scratch_index_space_low() {
        return Err(TCErr::NotImplemented(
            "the scratch term arena's index space is nearly exhausted (a refusal, not a crash)",
        ));
    }
    if !crate::promote_state::reclaim_enabled() {
        return compare_as_go(tc, cmp, a, u, v);
    }
    let mark = tc.st.terms.scratch_mark();
    let undo = tc.st.reclaim_watermark();
    let r = compare_as_go(tc, cmp, a, u, v);
    crate::promote_state::census(&tc.st.terms);
    // A postponement carries only a `Blocker` (metas and problems), so it
    // is as safe to reclaim after as a success.
    if matches!(r, Ok(()) | Err(TCErr::PatternErr(_)))
        && crate::promote_state::worth_reclaiming(&tc.st.terms, mark)
    {
        tc.st.promote_since(&undo);
        tc.st.terms.reclaim_scratch(mark);
    }
    r
}

fn compare_as_go(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    a: CompareAs,
    u: TermId,
    v: TermId,
) -> TCM<()> {
    crate::stats::bump(crate::stats::Counter::Compare);
    // `guardPointerEquality u v "pointer equality: terms" $` (`Conversion.hs
    // :165`): outside `checkSyntacticEquality`, so it does not depend on the
    // fuel.  Handle equality is this port's pointer equality.  It has to
    // stay ungated: `Succeed/Issue5305` (`--no-syntactic-equality`) is left
    // with an unsolved constraint without it.
    if syntactically_equal(u, v) {
        crate::stats::bump(crate::stats::Counter::PointerEq);
        return Ok(());
    }
    // `SynEq.checkSyntacticEquality u v (\_ _ -> return ()) $ …`: equal
    // after instantiating metas, without reducing.  See [`syn_eq`] for why
    // the handle test alone was not enough.
    // Whether `synEq` itself ran (fuel left), as opposed to the fuel-less
    // `instantiate (u, v)`: see `compare_as_unequal` on `DontCare`.
    let syn_ran = std::cell::Cell::new(false);
    syn_eq::check_syntactic_equality(
        tc,
        |tc| {
            syn_ran.set(true);
            let eq = syn_eq::syntactic_equal(tc, u, v)?;
            if eq {
                crate::stats::bump(crate::stats::Counter::CompareEqual);
            }
            Ok(eq.then_some(()))
        },
        |tc| compare_as_unequal(tc, cmp, a, u, v, syn_ran.get()),
    )
}

/// `compareAs`' failure continuation of `checkSyntacticEquality`.
fn compare_as_unequal(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    a: CompareAs,
    u: TermId,
    v: TermId,
    syn_ran: bool,
) -> TCM<()> {
    // The continuation `\u v -> …` receives the two terms as `synEq` left
    // them, and `synEq` starts with `instantiate' (v, v')`
    // (`SyntacticEquality.hs`, `instance SynEq Term`): so the heads the
    // `case (u, v)` below dispatches on are *instantiated*.  [`syn_eq`] returns
    // only the verdict, so instantiate the heads here.
    //
    // Without this an instantiated meta reached the meta/meta arm as if it
    // were open: `_a₋ i =?= _a₁₋ i` with `_a₋ := λ i → _twin i` tried
    // `_a₋` first, found it solved (`patternViolation alwaysUnblock`), and
    // fell through to solving the *older* `_a₁₋ := _twin`, the reverse of
    // upstream's `_twin := _a₁₋` ("make sure to try the newer meta first"),
    // which left `Cubical.Foundations.Equiv.Properties`'s boundary problems
    // waiting on each other.
    let u = crate::reduce::instantiate(tc, u)?;
    let v = crate::reduce::instantiate(tc, v)?;
    // `(DontCare u, DontCare u') -> ret $ DontCare <$$> synEq u u'`
    // (`SyntacticEquality.hs:172`; "considering irrelevant things to be
    // syntactically equal causes implicit arguments to go unsolved, so it is
    // better to go under the DontCare"): `synEq` goes under two `DontCare`s
    // and so instantiates the heads beneath them as well.  `compareIrrelevant`
    // (`Conversion.hs:1248-1264`) reads those heads *without* instantiating
    // and leaves an instantiated meta alone (`inst`), so a `Prop` argument
    // `.(_p Γ x)` whose meta pruning had already replaced by `_p' Γ` was
    // never mined against `.(tt)`, and `_p'` stayed open (ccl
    // `Gluing.CBPV.Pure.Additive`).  Only when `synEq` ran: without fuel
    // upstream instantiates the two heads and nothing below them.
    let (u, v) = match (tc.st.terms.view(u), tc.st.terms.view(v)) {
        (Term::DontCare(u1), Term::DontCare(v1)) if syn_ran => {
            let u2 = crate::reduce::instantiate(tc, u1)?;
            let v2 = crate::reduce::instantiate(tc, v1)?;
            let u3 = if u2 == u1 { u } else { tc.st.terms.dont_care(Tier::Scratch, u2) };
            let v3 = if v2 == v1 { v } else { tc.st.terms.dont_care(Tier::Scratch, v2) };
            (u3, v3)
        }
        _ => (u, v),
    };
    let dir = CompareDirection::from_cmp(cmp);
    let rid = dir.flip();

    // `unlessSubtyping`: at `CmpLeq` the shortcut is unsound *when the type is
    // `Size`*, because sized types have real subtyping.  Upstream tests
    // `isSizeType` for exactly that; with `--sized-types` off nothing is a size
    // type, so the test is vacuously false and the shortcut applies.  With it
    // on we are conservative and fall through, which costs completeness rather
    // than soundness.
    //
    // With the option on this is upstream's test exactly: `ifBlocked a (\ _ _
    // -> fallback) $ \ _ a -> caseMaybeM (isSizeType a) cont (\ _ ->
    // fallback)` (`Conversion.hs:180-185`).
    let subtyping = cmp != Comparison::CmpEq
        && opts(tc).sized_types
        && match a {
            CompareAs::AsTermsOf(t) => match crate::reduce::whnf(tc, t.term)? {
                crate::syntax_internal::Blocked::Blocked(..) => true,
                crate::syntax_internal::Blocked::NotBlocked(_, t2) => {
                    let t2 = tc.st.terms.force(t2);
                    matches!(tc.st.terms.view(t2), Term::MetaV(..))
                        || crate::sized_types::is_size_type_term(tc, t2).is_some()
                }
            },
            CompareAs::AsSizes => true,
            CompareAs::AsTypes => false,
        };

    let (ut, vt) = (tc.st.terms.view(u), tc.st.terms.view(v));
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
            if try_shortcut(tc, d1, x1, es1, w1, a)? {
                return Ok(());
            }
            if try_shortcut(tc, d2, x2, es2, w2, a)? {
                return Ok(());
            }
            compare_as_prime(tc, cmp, a, u, v)
        }
        (Term::MetaV(x, _), _) if !subtyping => {
            let us: Vec<Elim> = tc.st.terms.spine(u).to_vec();
            if try_shortcut(tc, dir, x, &us, v, a)? {
                return Ok(());
            }
            compare_as_prime(tc, cmp, a, u, v)
        }
        (_, Term::MetaV(y, _)) if !subtyping => {
            let vs: Vec<Elim> = tc.st.terms.spine(v).to_vec();
            if try_shortcut(tc, rid, y, &vs, u, a)? {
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
            if lossy::try_first_order(tc, cmp, u, v)? {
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
) -> TCM<bool> {
    crate::stats::bump(crate::stats::Counter::MetaShortcut);
    let ok = crate::monad::base::try_speculative(tc, |tc| shortcut_assign(tc, dir, x, es, v, a))?.is_some();
    if ok {
        crate::stats::bump(crate::stats::Counter::MetaShortcutOk);
    }
    Ok(ok)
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
    // Not upstream: see `TCState::mark_constrained`.
    tc.st.mark_constrained(x);
    // `case allApplyElims es of` (`Conversion.hs:247`).  Upstream's
    // `allApplyElims` is `mapM isApplyElim` (`Syntax/Internal/Elim.hs:62`),
    // and `isApplyElim (IApply _ _ r) = Just (defaultArg r)` (`:41`): a path
    // application *is* an argument here.  `assignMeta'` then reads the meta's
    // type with `telViewUpToPathBoundary`, so the interval argument binds the
    // path's own dimension and the solution is blocked on its endpoints
    // (`meta_vars::assign_meta`).  [`all_apply_elims`] stops at an `IApply`,
    // which left `_B Γ @ i = B @ i` (`Cubical.Foundations.Prelude`'s
    // `compPathP-filler`) parked for good.
    let args: Option<Vec<(crate::syntax_internal::ArgInfoId, TermId)>> = {
        let mut out = Vec::with_capacity(es.len());
        let mut ok = true;
        for e in es {
            match *e {
                Elim::Apply(i, t) => out.push((i, t)),
                Elim::IApply(_, _, r) => {
                    let i = tc
                        .st
                        .terms
                        .intern_arg_info(agda_syntax::common::default_arg_info());
                    out.push((i, r));
                }
                Elim::Proj(..) => {
                    ok = false;
                    break;
                }
            }
        }
        ok.then_some(out)
    };
    match args {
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

/// `runPureConversion = pureConversion (patternViolation neverUnblock)
/// patternViolation pure` (`Conversion/Pure.hs:54`).
///
/// ```haskell
/// pureConversion rigidblock flexblock nonblocked = \m ->
///   localTC (set eCompareBlocked True . set ePureConversion True) $ do
///     oldState <- getTC
///     res <- (Right <$> m) `catchError` \case
///       PatternErr block -> pure $ Left block
///       TypeError{}      -> pure $ Left neverUnblock
///     putTC oldState
///     …
/// ```
///
/// The state is always restored.  Under `ePureConversion` every meta
/// creation, assignment and constraint is a pattern violation (the
/// `ifImpureConv` gates in `meta_vars` and `constraints`).
///
/// # The belt to those braces
///
/// A success is believed only if the journal shows the run changed nothing
/// ([`crate::monad::state::TCState::changed_since`]).  A state change that
/// slipped past the gates is a success upstream would not have had (it
/// would have blocked), so it is reported as stuck instead — the safe
/// direction: a postponed comparison, never a believed one.
pub fn run_pure_conversion(
    tc: &mut Tc<'_>,
    m: impl FnOnce(&mut Tc<'_>) -> TCM<()>,
) -> TCM<()> {
    match pure_conversion(tc, m)? {
        PureResult::Equal => Ok(()),
        PureResult::Rigid => crate::monad::base::pattern_violation(Blocker::never()),
        PureResult::Flex(b) => crate::monad::base::pattern_violation(b),
    }
}

/// `pureCompareAs cmp a u v = pureConversion (pure False) patternViolation
/// (\_ -> pure True) (compareAs cmp a u v)` (`Conversion/Pure.hs:90`):
/// `Ok(true)` equal, `Ok(false)` rigidly not, a flexible block rethrown.
pub fn pure_compare_as(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    a: CompareAs,
    u: TermId,
    v: TermId,
) -> TCM<bool> {
    match pure_conversion(tc, |tc| compare_as(tc, cmp, a, u, v))? {
        PureResult::Equal => Ok(true),
        PureResult::Rigid => Ok(false),
        PureResult::Flex(b) => crate::monad::base::pattern_violation(b),
    }
}

/// What `pureConversion`'s three continuations are chosen by.
enum PureResult {
    /// `Right a`.
    Equal,
    /// `Left neverUnblock`, which is also what a `TypeError` becomes.
    Rigid,
    /// `Left block` for any other blocker.
    Flex(Blocker),
}

/// The body of `pureConversion` (`Conversion/Pure.hs:21-50`); see
/// [`run_pure_conversion`] for the safety net on a state change.
fn pure_conversion(
    tc: &mut Tc<'_>,
    m: impl FnOnce(&mut Tc<'_>) -> TCM<()>,
) -> TCM<PureResult> {
    let mark = tc.st.undo_mark();
    let r = tc.scoped(
        |e| {
            e.flags.set_compare_blocked(true);
            e.flags.set_pure_conversion(true);
        },
        m,
    );
    let impure = tc.st.changed_since(&mark);
    tc.st.rollback(mark);
    match r {
        // Upstream would have blocked on whatever it tried to change; that
        // blocker is gone with the rollback, so this is stuck for good.  A
        // never-block is rigid to `pureCompareAs` (an UnequalTerms where
        // upstream would postpone), which can only reject, never accept.
        Ok(()) if impure => Ok(PureResult::Rigid),
        Ok(()) => Ok(PureResult::Equal),
        Err(TCErr::PatternErr(b)) if b.is_never() => Ok(PureResult::Rigid),
        Err(TCErr::PatternErr(b)) => Ok(PureResult::Flex(b)),
        // "András 2024-10-21: we treat this as a rigid blocker."
        Err(TCErr::TypeError(_)) => Ok(PureResult::Rigid),
        Err(e) => Err(e),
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
        // `AsSizes -> compareSizes cmp m n` (`Conversion.hs:274`).
        CompareAs::AsSizes => crate::sized_types::compare_sizes(tc, cmp, m, n),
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
    crate::stats::bump(crate::stats::Counter::CompareTerm);
    deeper(tc, "compareTerm", |tc| {
        let ab = crate::reduce::whnf_type(tc, a.term)?;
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
    if opts(tc).prop && tc.st.terms.view_sort(s).is_prop() {
        return elims::compare_irrelevant(tc, a, m, n);
    }
    // `isSize <- isJust <$> isSizeType a'` … `_ | isSize -> ret $
    // compareSizes cmp m n` (`Conversion.hs:285`, `:300`).  Upstream tests
    // it under `blockOnError bs`, after the Prop case.
    if crate::sized_types::is_size_type(tc, a).is_some() {
        return crate::constraints::block_on_error(tc, bs, move |tc| {
            crate::sized_types::compare_sizes(tc, cmp, m, n)
        });
    }

    crate::constraints::block_on_error(tc, bs, move |tc| match tc.st.terms.view(a.term) {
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
            // structural only in the persistent tier, and `a.term`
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
                // `nowConversionChecking cmp (Level a) (Level b) (AsTermsOf a')`:
                // a floating failure inside the level comparison is replaced by
                // the failure of the whole levels, with a fresh zipper.
                return now_conversion_checking(tc, cmp, m, n, CompareAs::AsTermsOf(a), |tc| {
                    levels::equal_level(tc, &av, &bv)
                });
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
                // `else ret do pathview <- pathView a'; equalPath pathview a' m n`
                // (`Conversion.hs:441`):
                //
                //     equalPath (PathType s _ l a x y) _ m n = do
                //       interval <- el primInterval
                //       let (m', n') = raise 1 (m, n) `applyE`
                //                        [IApply (raise 1 $ unArg x) (raise 1 $ unArg y) (var 0)]
                //       addContext ("i", defaultDom interval) $ cutConversionErrors $
                //         compareTerm cmp (El (raise 1 s) $ raise 1 (unArg a) `apply` [argN $ var 0]) m' n'
                //
                // Path eta: two paths are equal when they agree at a fresh
                // interval variable.  Before this arm two paths were compared
                // as atoms, which only ever over-rejected (`λ i → zero` is
                // not an atom).
                //
                // `cutConversionErrors` only shortens the error message; the
                // verdict is the inner comparison's.
                equal_path(tc, cmp, ps, pa, x, y, m, n)
            } else {
                cmp_def(tc, cmp, a, r, m, n)
            }
        }
        _ => compare_atom(tc, cmp, CompareAs::AsTermsOf(a), m, n),
    })
}

/// `cmpDef` (`Conversion.hs:485`): the cubical types whose elements are
/// compared by an eliminator, and `compareAtom` otherwise.
///
/// ```haskell
/// cmpDef a'@(El s ty) m n = case ty of
///   Def q es | Just q == mIsOne -> return ()
///   Def q es | Just q == mGlue, Just args@(l:_:a:phi:_) <- allApplyElims es -> do
///     aty <- el' (pure $ unArg l) (pure $ unArg a)
///     unglue <- prim_unglue
///     let mkUnglue m = apply unglue $ (map (setHiding Hidden) args) ++ [argN m]
///     compareTerm cmp aty (mkUnglue m) (mkUnglue n)
///   Def q es | Just q == mHComp, Just (sl:s:args@[phi,u,u0]) <- allApplyElims es
///            , Sort (Type lvl) <- unArg s
///            , Just unglueU <- mUnglueU, Just subIn <- mSubIn -> do
///     let l = Level lvl
///     ty <- el' (pure $ l) (pure $ unArg u0)
///     let bA = subIn `apply` [sl,s,phi,u0]
///     let mkUnglue m = apply unglueU $ [argH l] ++ map (setHiding Hidden) [phi,u] ++ [argH bA,argN m]
///     compareTerm cmp ty (mkUnglue m) (mkUnglue n)
///   Def q es | Just q == mSub, Just args@(l:a:_) <- allApplyElims es -> do
///     ty <- el' (pure $ unArg l) (pure $ unArg a)
///     out <- primSubOut
///     let mkOut m = apply out $ map (setHiding Hidden) args ++ [argN m]
///     compareTerm cmp ty (mkOut m) (mkOut n)
///   Def q [] | Just q == mI -> compareInterval cmp a' m n
///   _ -> compareAtom cmp (AsTermsOf a') m n
/// ```
///
/// The interval case is taken earlier in [`compare_term_prime`].  "Eta for
/// Glue means x = glue [φ → x] (unglue x)": two elements of a Glue type are
/// equal when their ungluings are.
fn cmp_def(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    a: Type,
    r: QNameId,
    m: TermId,
    n: TermId,
) -> TCM<()> {
    use agda_syntax::builtin::{BuiltinId as B, PrimitiveId as P};
    use crate::monad::builtin::{get_builtin_name, get_primitive_name, get_primitive_term};
    let es: Vec<Elim> = tc.st.terms.spine(a.term).to_vec();
    if get_builtin_name(tc.st, B::BuiltinIsOne) == Some(r) {
        return Ok(());
    }
    let hidden = |tc: &mut Tc<'_>, e: &Elim| -> Option<(crate::syntax_internal::ArgInfoId, TermId)> {
        let Elim::Apply(i, v) = *e else { return None };
        let mut ai = tc.st.terms.arg_info(i).clone();
        ai.hiding = agda_syntax::common::Hiding::Hidden;
        Some((tc.st.terms.intern_arg_info(ai), v))
    };
    let all_apply = es.iter().all(|e| matches!(e, Elim::Apply(..)));
    let vis = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    // Glue.
    if all_apply && es.len() >= 4 && get_primitive_name(tc.st, P::PrimGlue) == Some(r) {
        if let Some(unglue) = get_primitive_term(tc, P::Prim_unglue) {
            let mut args = Vec::with_capacity(es.len() + 1);
            for e in &es {
                let Some((i, v)) = hidden(tc, e) else {
                    return crate::monad::base::impossible();
                };
                args.push(Elim::Apply(i, v));
            }
            let (l, ta) = (es[0].is_apply(), es[2].is_apply());
            let (Some(l), Some(ta)) = (l, ta) else {
                return crate::monad::base::impossible();
            };
            let aty = crate::primitive::build::Build::new(tc).el_at(l, ta);
            let mk = |tc: &mut Tc<'_>, x: TermId| {
                let mut es2 = args.clone();
                es2.push(Elim::Apply(vis, x));
                crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, unglue, &es2)
            };
            let (um, un) = (mk(tc, m), mk(tc, n));
            return compare_term(tc, cmp, aty, um, un);
        }
    }
    // hcomp in a universe (hcompU): **not ported**.  Comparing two elements
    // of an `hcomp {lsuc l} {Set l} φ u u0` type through their `unglueU`s is
    // upstream's rule, and it was ported and measured: on
    // `Cubical.Foundations.GroupoidLaws`'s `assocP` each such comparison
    // reduced both sides through the Kan operations for 7-8 s, and the module
    // ran past 300 s where it had finished in 2 s (comparing atomically).  The
    // atomic comparison is sound (it can only fail to identify), so the case
    // stays out until reduction can afford it.
    // Sub.
    if all_apply && es.len() >= 2 && get_builtin_name(tc.st, B::BuiltinSub) == Some(r) {
        if let Some(out) = get_primitive_term(tc, P::PrimSubOut) {
            let mut args = Vec::with_capacity(es.len() + 1);
            for e in &es {
                let Some((i, v)) = hidden(tc, e) else {
                    return crate::monad::base::impossible();
                };
                args.push(Elim::Apply(i, v));
            }
            let (Some(l), Some(ta)) = (es[0].is_apply(), es[1].is_apply()) else {
                return crate::monad::base::impossible();
            };
            let ty = crate::primitive::build::Build::new(tc).el_at(l, ta);
            let mk = |tc: &mut Tc<'_>, x: TermId| {
                let mut es2 = args.clone();
                es2.push(Elim::Apply(vis, x));
                crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, out, &es2)
            };
            let (um, un) = (mk(tc, m), mk(tc, n));
            return compare_term(tc, cmp, ty, um, un);
        }
    }
    compare_atom(tc, cmp, CompareAs::AsTermsOf(a), m, n)
}

/// `equalPath` for a `PathType` (`Conversion.hs:475`); see the call site.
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
    let raise1 = crate::substitute::raise_s(terms, 1);
    let [m1, n1, x1, y1, a1] =
        [m, n, x, y, a].map(|t| crate::substitute::apply_subst_term(terms, Tier::Scratch, raise1, t));
    let s1 = crate::substitute::apply_subst_sort(terms, Tier::Scratch, raise1, s);
    let v0 = terms.var(Tier::Scratch, 0, &[]);
    let e = [Elim::IApply(x1, y1, v0)];
    let m2 = crate::substitute::apply_elims(terms, Tier::Scratch, m1, &e);
    let n2 = crate::substitute::apply_elims(terms, Tier::Scratch, n1, &e);
    let info = terms.intern_arg_info(agda_syntax::common::default_arg_info());
    let ai = crate::substitute::apply_elims(terms, Tier::Scratch, a1, &[Elim::Apply(info, v0)]);
    let ty = Type { sort: s1, term: ai };
    // `defaultDom interval`.
    let dom = crate::rules::term::mk_dom(tc, &agda_syntax::common::default_arg_info(), interval);
    let entry = crate::monad::context::CxEntry {
        name: agda_utils::intern("i"),
        dom,
    };
    tc.add_context(entry, |tc| compare_term(tc, cmp, ty, m2, n2))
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
        //       Def q [Apply phi] | Just q == mp -> compareTermOnFace cmp (unArg phi) asFn m n
        //       _                                -> equalFun s (unEl asFn) m n
        // ```
        //
        // (`Conversion.hs:446`).  Two partial elements are equal when they
        // agree *on φ*; compared as plain functions they had to agree
        // everywhere, which rejected `hcomp`'s side condition for every
        // system whose clauses only reduce on their faces.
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
        let dval = crate::reduce::reduce(tc, d.value)?;
        if let Term::Def(q, _) = tc.st.terms.view(dval) {
            if Some(q) == is_one {
                if let [Elim::Apply(_, phi)] = tc.st.terms.spine(dval) {
                    let phi = *phi;
                    let as_fn = Type {
                        sort: s,
                        term: tc.st.terms.pi(Tier::Scratch, dom2, cod),
                    };
                    return cubical::compare_term_on_face(tc, cmp, phi, as_fn, m, n);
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
    let (mb, nb) = (tc.st.terms.view(m), tc.st.terms.view(n));
    // `name = suggests [ Suggestion b , Suggestion m , Suggestion n ]`
    // (`Conversion.hs:457,465`): the binder the bodies are compared under,
    // which is the name an error raised there prints the variable with.
    let lam_name = |t: Term| match t {
        Term::Lam(_, b) => Some(b.name),
        _ => None,
    };
    let name = suggests(&[Some(cod.name), lam_name(mb), lam_name(nb)]);
    let entry = crate::monad::context::CxEntry { name, dom };
    match (mb, nb) {
        (Term::Lam(_, bm), Term::Lam(_, bn)) => {
            // Both are lambdas: go under the binder directly.
            // `compareTerm cmp (absBody b) …` — `absBody`, not `unAbs`.
            let body_ty = open_abs_type(tc, cod);
            let (bm, bn) = (open_abs(tc, bm), open_abs(tc, bn));
            // `addConversionContext (ConvLam dom (void b) name) $ addContext …`.
            add_conversion_context(tc, crate::monad::base::ConvFrame::Lam, |tc| {
                tc.add_context(entry, |tc| compare_term(tc, cmp, body_ty, bm, bn))
            })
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
            add_conversion_context(tc, crate::monad::base::ConvFrame::Lam, |tc| {
                tc.add_context(entry, |tc| compare_term(tc, cmp, body_ty, m1, n1))
            })
        }
    }
}

/// `suggests` (`Syntax/Internal.hs:1279`): the first suggestion that is not
/// `_` (`instance Suggest String`), or `x`.
pub(crate) fn suggests(names: &[Option<agda_utils::Symbol>]) -> agda_utils::Symbol {
    let underscore = agda_utils::intern("_");
    names
        .iter()
        .flatten()
        .copied()
        .find(|s| *s != underscore)
        .unwrap_or_else(|| agda_utils::intern("x"))
}

/// The body of an `Abs`, with a `NoAbs` weakened so that both sides live under
/// the same binder.
pub(crate) fn open_abs(tc: &mut Tc<'_>, b: crate::syntax_internal::Abs<TermId>) -> TermId {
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
    let Some(d) = tc.st.def_id(r).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i)) else {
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
    crate::stats::bump(crate::stats::Counter::EtaRecord);
    let ps: Vec<Elim> = tc.st.terms.spine(a.term).to_vec();
    let mb = whnf_term_site(tc, true, m)?;
    let nb = whnf_term_site(tc, true, n)?;
    let (m, n) = (*mb.value(), *nb.value());
    let is_meta = |tc: &Tc<'_>, t: TermId| matches!(tc.st.terms.term(t), Term::MetaV(..));

    if is_meta(tc, m) || is_meta(tc, n) {
        return compare_atom(tc, cmp, CompareAs::AsTermsOf(a), m, n);
    }
    let m_neutral = is_neutral(tc, &mb);
    let n_neutral = is_neutral(tc, &nb);
    // `cubSkipOk` (`Conversion.hs:389-393`): a stuck `transp`/`hcomp` is
    // "neutral" but is a record value by copatterns in disguise, so two
    // neutrals are compared without eta only when both or neither are headed
    // by a cubical primitive -- the same one, when both are -- or when the
    // non-primitive side is actually *blocked* (c2).  ("This prevents us
    // from not noticing things like transport (λ i → Nat × Nat) x ≡ x.")
    //
    // ```haskell
    // cubSkipOk
    //   | mCub && nCub         = h1 == h2
    //   | mCub, Blocked{} <- n = True
    //   | Blocked{} <- m, nCub = True
    //   | otherwise            = mCub == nCub
    // ```
    //
    // The two `Blocked{}` arms used to be unreachable here, because
    // `is_neutral` called every blocked term non-neutral; it no longer does.
    let h1 = cubical_prim_head(tc, &mb);
    let h2 = cubical_prim_head(tc, &nb);
    let m_blocked = matches!(mb, crate::syntax_internal::Blocked::Blocked(..));
    let n_blocked = matches!(nb, crate::syntax_internal::Blocked::Blocked(..));
    let cub_skip_ok = match (h1, h2) {
        (Some(a), Some(b)) => a == b,
        (Some(_), None) if n_blocked => true,
        (None, Some(_)) if m_blocked => true,
        (a, b) => a.is_some() == b.is_some(),
    };
    if m_neutral && n_neutral && cub_skip_ok {
        // ```haskell
        // | mNeutral && nNeutral -> do
        //     -- Andreas 2011-03-23: (fixing issue 396)
        //     -- if we are dealing with a singleton record,
        //     -- we can succeed immediately
        //     isSing <- isSingletonRecordModuloRelevance r ps
        //     case isSing of
        //       True -> return ()
        //       -- do not eta-expand if comparing two neutrals
        //       False -> compareAtom cmp (AsTermsOf a') (ignoreBlocking m) (ignoreBlocking n)
        // ```
        //
        // The singleton short-cut was missing, so two neutral inhabitants of
        // `⊤` — `x z` and `y z` under `x y : A → ⊤` — were compared atomically
        // and reported `[UnequalTerms]`.  A singleton type has one inhabitant,
        // so this can only identify terms that are equal.
        if let Some(pargs) = all_apply_elims(&ps) {
            let pv: Vec<TermId> = pargs.iter().map(|(_, v)| *v).collect();
            if crate::meta_vars::is_singleton_record_modulo_relevance(tc, r, &pv)? {
                return Ok(());
            }
        }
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
    let d = tc.st.def_id(r).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))?;
    match &d.the_def {
        Defn::Record(rd) => Some(rd.con_head),
        _ => None,
    }
}

/// `isNeutral` (`Conversion.hs:325-339`): "do not eta-expand this side".
///
/// # A `Blocked` reduct is neutral
///
/// Upstream's first equation, `isNeutral Blocked{} = False`, is commented
/// out ("allowing neutrals to be blocked things does not seem to change
/// Agda's behavior"), so a blocked term falls through to `isNeutral _ =
/// return True`.  This port used to answer `false`, which eta-expanded a
/// blocked-vs-neutral comparison at a record type into its projections.
/// That loses the injectivity step `compareAtom` would have taken on the
/// unexpanded terms: `with-f us .fst = with-f vs .fst` is no longer an
/// application of the (injective) with-function, so a meta in `us` that
/// only `f us = f vs` can solve stays open (Cubical.Data.Fin.Properties
/// `Fin≠Fin`, via `swapFin`'s with-function; the 2.9.0 binary's
/// `-v tc.conv:30` shows it going to `compareAtom` unexpanded and solving
/// the meta by "Successful spine comparison").
///
/// The `Var` arm (`not <$> rewUsesCopatterns (RewVarHead i)`) is `True`
/// here: local rewrite rules are out of scope.
fn is_neutral(tc: &Tc<'_>, b: &crate::syntax_internal::Blocked<TermId>) -> bool {
    use crate::syntax_internal::Blocked;
    let t = *b.value();
    if matches!(b, Blocked::Blocked(..)) {
        return true;
    }
    match tc.st.terms.term(t) {
        Term::Con(..) => false,
        // A definition by copatterns can still reduce when projected.
        Term::Def(q, _) => !uses_copatterns(tc, q),
        _ => true,
    }
}

/// `isCubicalPrimHead`: an unblocked `transp` or `hcomp` application.
fn cubical_prim_head(tc: &Tc<'_>, b: &crate::syntax_internal::Blocked<TermId>) -> Option<QNameId> {
    use agda_syntax::builtin::PrimitiveId;
    use crate::syntax_internal::Blocked;
    let Blocked::NotBlocked(_, t) = b else {
        return None;
    };
    let Term::Def(q, _) = tc.st.terms.term(*t) else {
        return None;
    };
    let transp = crate::monad::builtin::get_primitive_name(tc.st, PrimitiveId::PrimTrans);
    let hcomp = crate::monad::builtin::get_primitive_name(tc.st, PrimitiveId::PrimHComp);
    (Some(q) == transp || Some(q) == hcomp).then_some(q)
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
pub fn try_conversion(tc: &mut Tc<'_>, f: impl FnOnce(&mut Tc<'_>) -> TCM<()>) -> TCM<bool> {
    Ok(try_conversion_opt(tc, f)?.is_some())
}

/// [`try_conversion`] returning the result.
pub fn try_conversion_opt<T>(
    tc: &mut Tc<'_>,
    f: impl FnOnce(&mut Tc<'_>) -> TCM<T>,
) -> TCM<Option<T>> {
    crate::monad::base::try_speculative(tc, |tc| crate::constraints::no_constraints(tc, f))
}

/// `coerce cmp v t1 t2` (`Conversion.hs:1310`): coerce `v : t1` to `t2`,
/// inserting hidden arguments when `t1` has more leading non-visible
/// domains than `t2`, and blocking the result on the comparison.
///
/// `coerceSize` is the sized-types module; with sized types off it is
/// `compareType`.
pub fn coerce(tc: &mut Tc<'_>, cmp: Comparison, v: TermId, t1: Type, t2: Type) -> TCM<TermId> {
    // A scratch-reclamation point (see `TCState::promote_since`): the
    // comparison is where most of a declaration's scratch is built — on
    // `Succeed/Issue8263`, 30.9M of 36.1M nodes — and its only result is
    // the coerced term.  So: mark, coerce, promote the result and whatever
    // state acquired since the mark, reclaim.  Not on an error (the error
    // may carry terms for its message).
    if !crate::promote_state::reclaim_enabled() {
        return coerce_go(tc, cmp, v, t1, t2);
    }
    let mark = tc.st.terms.scratch_mark();
    let undo = tc.st.reclaim_watermark();
    let r = coerce_go(tc, cmp, v, t1, t2)?;
    if !crate::promote_state::worth_reclaiming(&tc.st.terms, mark) {
        return Ok(r);
    }
    let r = tc.st.terms.promote(r).get();
    tc.st.promote_since(&undo);
    tc.st.terms.reclaim_scratch(mark);
    Ok(r)
}

fn coerce_go(tc: &mut Tc<'_>, cmp: Comparison, v: TermId, t1: Type, t2: Type) -> TCM<TermId> {
    // `coerce cmp v t1 t2 = cutConversionErrors $ blockTerm t2 $ …`.
    cut_conversion_errors(tc, |tc| coerce_go_(tc, cmp, v, t1, t2))
}

fn coerce_go_(tc: &mut Tc<'_>, cmp: Comparison, v: TermId, t1: Type, t2: Type) -> TCM<TermId> {
    // `blockTerm t2 $ do … coerceSize cmp v t1 t2` (`Conversion.hs:1311`):
    // the comparison runs as a fresh problem, and if it leaves constraints
    // behind, the *term* is blocked on that problem rather than returned as
    // is.
    //
    // # This was missing, and it was a wrong accept
    //
    // `Fail/Issue1258` (`Alpha : Bool; Beta : Foo Alpha; Beta = Alpha`):
    // `Bool ≤ Foo _α` is stuck, and upstream's `Beta` is therefore a blocked
    // meta, not `_α`.  Returning `v` unblocked made `Beta` *be* `_α`, so
    // `f (Foo Alpha) Beta == f Bool false` solved `_α := false` through
    // `Beta`, which woke and discharged the stuck `Foo _α = Bool`, and the
    // file checked clean.  It stayed hidden only because nothing woke a
    // constraint parked on a problem (`wake_if_problem_solved`).
    //
    // `cutConversionErrors` only trims the error's call stack, and
    // `coerceSize` is `compareType` with sized types off.
    let mut out = v;
    let pid = crate::constraints::new_problem(tc, |tc| {
        out = coerce_inner(tc, cmp, v, t1, t2)?;
        Ok(())
    })?;
    crate::meta_vars::block_term_on_problem(tc, t2, out, pid)
}

/// The body of `coerce`, inside `blockTerm`:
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
/// where fallback = v <$ coerceSize cmp v t1 t2
/// ```
///
/// # This was missing, and injectivity exposed it
///
/// Without the insertion, `[] : {A : Set} → List A` checked against
/// `List Nat` compared the *unapplied* constructor type with the target and
/// failed (`Pi` against `Def`).  It used to be invisible because the target
/// was usually still a blocked `El _a`, and comparing against a blocked type
/// postponed; once `useInjectivity` solves `_a`, the target is `List Nat` and
/// the missing argument is a hard `UnequalTypes` on a correct program
/// (`Succeed/Injectivity`).
fn coerce_inner(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    v: TermId,
    t1: Type,
    t2: Type,
) -> TCM<TermId> {
    let n1 = count_hidden_pis(tc, t1)?.0;
    let (n2, b2) = count_hidden_pis(tc, t2)?;
    if n1 <= n2 {
        crate::sized_types::coerce_size(tc, cmp, v, t1, t2)?;
        return Ok(v);
    }
    // `ifBlocked b2 (\ _ _ -> fallback)`.
    if matches!(crate::reduce::whnf(tc, b2)?, crate::syntax_internal::Blocked::Blocked(..)) {
        crate::sized_types::coerce_size(tc, cmp, v, t1, t2)?;
        return Ok(v);
    }
    // `implicitArgs n notVisible t1`.
    let (args, t1b) = implicit_args_n(tc, n1 - n2, t1)?;
    let v2 = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, v, &args);
    crate::sized_types::coerce_size(tc, cmp, v2, t1b, t2)?;
    Ok(v2)
}

/// `telViewUpTo' (-1) notVisible`: how many leading non-visible domains, and
/// the term under them (in the extended context; it is only tested for being
/// blocked, which does not depend on the context).
fn count_hidden_pis(tc: &mut Tc<'_>, t: Type) -> TCM<(usize, TermId)> {
    let mut n = 0;
    let mut t = t.term;
    loop {
        let r = crate::reduce::reduce(tc, t)?;
        let Term::Pi(dom, cod) = tc.st.terms.view(r) else {
            return Ok((n, r));
        };
        let info = tc.st.terms.dom(dom).info;
        if agda_syntax::common::visible(tc.st.terms.arg_info(info)) {
            return Ok((n, r));
        }
        n += 1;
        t = cod.body.term;
    }
}

/// `implicitArgs n notVisible t`: insert a meta for each of the first `n`
/// non-visible domains of `t` (an instance meta for an instance domain, as
/// `newMetaArg` does).
fn implicit_args_n(tc: &mut Tc<'_>, n: usize, t: Type) -> TCM<(Vec<Elim>, Type)> {
    let mut out = Vec::with_capacity(n);
    let mut t = t;
    while out.len() < n {
        let head = crate::reduce::reduce(tc, t.term)?;
        let Term::Pi(dom, cod) = tc.st.terms.view(head) else {
            return Ok((out, Type { sort: t.sort, term: head }));
        };
        let info = tc.st.terms.dom(dom).info;
        let h = tc.st.terms.arg_info(info).hiding;
        if agda_syntax::common::visible(&h) {
            return Ok((out, Type { sort: t.sort, term: head }));
        }
        crate::rules::application::refuse_lock_dom(tc, dom)?;
        let a = crate::rules::term::dom_type(tc, dom);
        let (_, u) = crate::rules::application::inserted_meta(tc, dom, a, cod.name)?;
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

/// [`crate::reduce::whnf`] of a term that upstream reduces *as a term*
/// (`reduceB` of a `Term`, not of a `Type`), so that the confluence
/// checker's `onlyReduceTypes` probe does not count a declined unfolding
/// here as a possible type reduction.  `site == false` is plain `whnf`.
pub(crate) fn whnf_term_site(
    tc: &mut Tc<'_>,
    site: bool,
    t: TermId,
) -> TCM<crate::syntax_internal::Blocked<TermId>> {
    if !site || !tc.env.flags.confluence_probe() {
        return crate::reduce::whnf(tc, t);
    }
    tc.scoped(|e| e.flags.set_term_site(true), |tc| crate::reduce::whnf(tc, t))
}
