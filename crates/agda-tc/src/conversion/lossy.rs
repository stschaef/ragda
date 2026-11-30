//! `--lossy-unification`: `Conversion.hs`'s *first-order approximation*.
//!
//! When `compareAs` reaches `Def f es =?= Def f es'` — the **same** head on
//! both sides — the full comparison unfolds `f` and compares the results.
//! The first-order approximation instead compares the spines pointwise,
//! *without* unfolding `f`.  That is not a conservative rewriting: `f` may
//! ignore an argument, or identify two different ones, so the approximation
//! can fail where the full comparison would succeed, and — because comparing
//! an argument can *solve a meta inside it* — it can commit to a solution the
//! full comparison would never have picked.  Upstream's own documentation for
//! the flag says it "may solve metas in a way that is not unique", which is
//! why `--lossy-unification` also switches
//! `--require-unique-meta-solutions` off.
//!
//! Upstream, `TypeChecking/Conversion.hs`, inside `compareAs`' worker:
//!
//! ```haskell
//!         (Def f es, Def f' es') | f == f' -> do
//!           def <- getConstInfo f
//!           opts <- pragmaOptions
//!           let shortcut = case theDef def of
//!                 _ | optFirstOrder opts                       -> True
//!                 d@Function{}
//!                   | not $ optRequireUniqueMetaSolutions opts -> d ^. funFirstOrder
//!                 _                                            -> False
//!           if not shortcut then fallback else unlessSubtyping $ do
//!           unglue  <- getName' builtin_unglue
//!           unglueU <- getName' builtin_unglueU
//!           let
//!             notFirstOrder = isJust (isRelevantProjection_ def)
//!                          || Just f == unglue || Just f == unglueU
//!           if notFirstOrder then fallback else do
//!           pol <- getPolarity' cmp f
//!           compareElims pol [] (defType def) (Def f []) es es' `orelse` fallback
//! ```
//!
//! # The rollback is the whole feature, not a detail of it
//!
//! `orelse` at that site is
//!
//! ```haskell
//! -- Should be ok with catchError_ but catchError is much safer since we
//! -- don't rethrow errors.
//! orelse m h = catchError m (\_ -> h)
//! ```
//!
//! and `catchError` — not `catchError_` — is `Monad/Base.hs`'s **state
//! restoring** handler.  A failed approximation must leave *no* trace: in
//! particular every meta it solved must be open again before the fallback
//! runs.  This repository has already shipped a wrong accept from exactly the
//! opposite shape; [`super::try_shortcut`]'s doc comment records it.  A plain
//! `Err(_) => fallback` let a speculative `assign` keep its solution, the
//! woken constraint's genuine `TypeError` was discarded, and the fallback then
//! re-ran on a state where the disputed meta was already decided — and said
//! yes.  A closed `boom : Empty` was accepted.
//!
//! So the attempt runs under
//! [`try_speculative`](crate::monad::base::try_speculative), which *is*
//! `catchError`: on a `TCErr` other than `PatternErr` it replays the undo
//! journal back to the mark.
//! [`TCState::set_instantiation`](crate::monad::state::TCState::set_instantiation)
//! pushes `Undo::MetaInstantiation(m, old)` — and `Undo::MetaOpen(m, was_open)`
//! when the open/solved bit flips — on **every** solve, and
//! [`TCState::rollback`](crate::monad::state::TCState::rollback) restores both,
//! so an approximation that solved `?x` and then failed leaves `?x` open.
//! Constraint additions, wake-ups, steals and re-indexings are journaled the
//! same way, so the `assign`-wakes-a-constraint path that produced the old
//! wrong accept is covered too.
//!
//! That paragraph is a claim about running code, and comment-asserted safety
//! properties in this repository have been false more than a dozen times.  So
//! it is a test, not a comment: `conversion::tests::lossy`'s
//! `a_failed_first_order_attempt_leaves_no_meta_solved` drives a real failing
//! approximation through this function and asserts the meta is open
//! afterwards, and `scripts/lossy-oracle.sh`'s `RejLossyPick` is the same
//! claim at the level of a whole file.
//!
//! The `PatternErr` asymmetry is inherited and deliberate: upstream's
//! `catchError` does not roll back a pattern violation either (Agda issue
//! **#2978**, `attemptPruning`'s committed side effects, and the +20%-on-the-
//! standard-library measurement recorded in `try_speculative`'s doc comment).
//!
//! # What this build refuses, and why every refusal is the safe direction
//!
//! * The second `shortcut` disjunct — a `Function` marked `funFirstOrder`
//!   (`FunctionFlags::FIRST_ORDER`, written by `INJECTIVE_FOR_INFERENCE` in
//!   [`crate::rules::decl`]'s pragma handler, `markFirstOrder`) under
//!   `--no-require-unique-meta-solutions` — is read in [`try_first_order`].
//! * `unlessSubtyping` is rendered exactly as [`super::compare_as`] renders
//!   it, for the reason its doc comment gives: `cmp != CmpEq` **and**
//!   `--sized-types`.  Where that disagrees with upstream it disagrees by
//!   taking the fallback, i.e. by running the full comparison.
//! * A head that is projection-like, `prim^unglue`/`prim^unglueU`, or simply
//!   not in the signature yet, takes the fallback.  So does any pair that is
//!   not two `Def`s with equal heads.
//!
//! Every refusal above costs *completeness*: a `--lossy-unification` file that
//! upstream accepts by approximation is still accepted here by the full
//! comparison, only slower.  None of them costs soundness.

use crate::conversion::opts;
use crate::monad::base::{Comparison, Tc, TCM};
use crate::monad::state::Defn;
use crate::syntax_internal::{Elim, QNameId, Term, TermId, Tier};
use agda_syntax::builtin::PrimitiveId;

/// The first-order approximation, under upstream's `orelse`.
///
/// Returns `true` when the approximation succeeded **and was committed**, so
/// the caller is done.  Returns `false` when the caller must run the full
/// comparison — either because the guards refused before anything was
/// attempted, or because the attempt failed and its effects have been rolled
/// back.
///
/// `u` and `v` are *not* reduced here, and must not be: upstream's shortcut
/// sits in `compareAs`' body, after the syntactic-equality check and before
/// any `whnf`.  Matching on the un-reduced head is what makes it a shortcut,
/// and it also keeps this function clear of the hazard of comparing
/// ids: a `TermId` compared after a
/// `reduce`/`whnf`/`normalise` is an *allocation* identity, not a term
/// identity.  The only equality this module tests is on [`QNameId`], which is
/// interned and whose equality is therefore structural unconditionally.
pub fn try_first_order(tc: &mut Tc<'_>, cmp: Comparison, u: TermId, v: TermId) -> TCM<bool> {
    // `(Def f es, Def f' es') | f == f'`.  The head test comes first because
    // upstream's does — `getConstInfo`/`pragmaOptions` are inside the guarded
    // branch — and because this is the hottest path in the conversion checker:
    // with the flag off (the default) the cost of this whole function must be
    // the two `Term` reads and one `QNameId` comparison below, not a
    // [`Options`](super::Options) projection on every `Def`-vs-`Def` pair.
    //
    // `QNameId` is interned, so `f != f2` is integer equality and is exact.
    // No `TermId` is compared here; see this function's doc comment.
    let (Term::Def(f, _), Term::Def(f2, _)) = (tc.st.terms.view(u), tc.st.terms.view(v)) else {
        return Ok(false);
    };
    if f != f2 {
        return Ok(false);
    }

    // `shortcut` (`Conversion.hs:201-206`):
    //
    // ```haskell
    // def <- getConstInfo f
    // let shortcut = case theDef def of
    //       _ | optFirstOrder opts                       -> True
    //       d@Function{}
    //         | not $ optRequireUniqueMetaSolutions opts -> d ^. funFirstOrder
    //       _                                            -> False
    // ```
    //
    // `getConstInfo` is abstract-aware, so an abstract function seen from
    // outside is an `AbstractDefn` and takes the last arm.
    if !opts(tc).first_order {
        let o = tc.st.pragma_options();
        if o.require_unique_meta_solutions {
            return Ok(false);
        }
        let first_order_fun = tc
            .st
            .def_id(f)
            .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
            .is_some_and(|d| match &d.the_def {
                Defn::Function(fd) => fd.flags.has(crate::monad::state::FunctionFlags::FIRST_ORDER),
                _ => false,
            });
        if !first_order_fun {
            return Ok(false);
        }
    }

    // `unlessSubtyping`, as `compare_as` renders it.  Erring towards the
    // fallback is erring towards the full comparison.
    if cmp != Comparison::CmpEq && opts(tc).sized_types {
        return Ok(false);
    }

    if not_first_order(tc, f) {
        return Ok(false);
    }

    let dbg = std::env::var_os("RAGDA_LOSSY_DEBUG").is_some();
    if dbg {
        // The raw printer reads through `&Terms`, so force lazy nodes first.
        tc.st.terms.force_deep(u);
        tc.st.terms.force_deep(v);
        let r = |tc: &Tc<'_>, x| agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, x));
        let line = format!("LOSSYDEBUG try (ctx {}) {}  =?=  {}", tc.env.context.len(), r(tc, u), r(tc, v));
        eprintln!("{line}");
        // `RAGDA_LOSSY_BT=<substring>`: who asked for this comparison.
        if let Some(pat) = std::env::var_os("RAGDA_LOSSY_BT") {
            if line.contains(&*pat.to_string_lossy()) {
                eprintln!("{}", std::backtrace::Backtrace::force_capture());
            }
        }
    }
    let es1: Vec<Elim> = tc.st.terms.spine(u).to_vec();
    let es2: Vec<Elim> = tc.st.terms.spine(v).to_vec();

    // `defType def`.  Upstream has already run `getConstInfo f`, which cannot
    // fail there; here a missing name is a blocked comparison, and that is the
    // caller's business rather than the shortcut's.
    let Ok(ty) = crate::conversion::atom::compute_def_head_type(tc, f) else {
        return Ok(false);
    };
    let pol = crate::conversion::atom::polarity_of(tc, cmp, f);
    let head = tc.st.terms.def(Tier::Scratch, f, &[]);

    // `compareElims pol [] (defType def) (Def f []) es es' `orelse` fallback`.
    //
    // `try_speculative` is `catchError`: success commits, any `TCErr` other
    // than `PatternErr` replays the undo journal to the mark and *unsolves
    // every meta the attempt solved*.  See the module header.
    let r = crate::monad::base::try_speculative(tc, move |tc| {
        crate::conversion::elims::compare_elims(tc, &pol, &[], ty, head, &es1, &es2)
    })
    .map(|r| r.is_some());
    if dbg {
        eprintln!("LOSSYDEBUG result {:?}", r.as_ref().map_err(|_| "refusal"));
    }
    r
}

/// `notFirstOrder`: the heads the approximation must never be applied to.
///
/// ```haskell
/// notFirstOrder = isJust (isRelevantProjection_ def)
///              || Just f == unglue || Just f == unglueU
/// ```
///
/// * A **projection-like** function is stored applied to fewer arguments than
///   it appears to take, so its spine is not the spine the approximation would
///   be comparing (Agda issue **#5809**).  Irrelevant projections are *not*
///   excluded, because they *are* applied to their parameters — which is why
///   upstream writes `isRelevantProjection_` and not `isProjection`.
/// * `prim^unglue` / `prim^unglueU` are excluded because dropping the `unglue`
///   from a `transport`/`hcomp` "may cause an infinite loop" (Agda issue
///   **#6415**).
///
/// Upstream finds the two primitives with `getName' builtin_unglue`, i.e. the
/// `QName` currently *bound* to that builtin.  Here the binding is recorded
/// the other way round — a [`Defn::Primitive`] carries the primitive's own
/// name — so the test reads it off the definition.  Same question, same
/// answer, and it does not depend on the builtin table having been populated
/// in this module's scope.
fn not_first_order(tc: &Tc<'_>, f: QNameId) -> bool {
    let Some(d) = tc.st.def_id(f).and_then(|i| tc.st.definition(i)) else {
        // Not in the signature.  The caller will block on it; refusing the
        // shortcut is the conservative answer either way.
        return true;
    };

    // `AbstractDefn` wraps the real `Defn`; the loop is `ignoreAbstractMode`'s
    // unwrapping, iterative because the nesting is user-controlled.
    let mut def = &d.the_def;
    while let Defn::AbstractDefn(inner) = def {
        def = inner;
    }

    // `isRelevantProjection_ def`.
    if !agda_syntax::common::is_irrelevant(&d.modality) {
        if let Defn::Function(fd) = def {
            if fd.projection.is_some() {
                return true;
            }
        }
    }

    // `Just f == unglue || Just f == unglueU`.
    if let Defn::Primitive(pd) = def {
        let n = pd.name.as_str();
        if n == PrimitiveId::Prim_unglue.as_str() || n == PrimitiveId::Prim_unglueU.as_str() {
            return true;
        }
    }

    false
}
