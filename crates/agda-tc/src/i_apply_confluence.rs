//! `Agda.TypeChecking.IApplyConfluence`: a clause with interval copatterns
//! must agree with the path type's endpoints.
//!
//! # Why this is a soundness check, not a nicety
//!
//! A clause `f ps i = v` at a target `PathP A x y` binds `i` with an
//! [`Pattern::IApplyP`] and checks `v : A i` — which says nothing about what
//! `v` is at `i0` and `i1`.  Meanwhile the reducer's endpoint rule
//! (`reduceIApply`, [`crate::reduce`]'s `iapply_endpoint`) makes `f ps i0`
//! reduce to `x` *before* `f` is unfolded.  So the definition has two
//! reduction paths for `f ps i0`, `x` and `v[i0/i]`, and nothing but this
//! check makes them agree.  Without it `bad : x ≡ y; bad i = x` is accepted
//! and every type is inhabited by transport along `bad`.
//!
//! Upstream runs the check from `mutualChecks` (after termination) and from
//! `checkExtendedLambda` outside a mutual block.  This port has one call
//! site, [`crate::rules::decl`]'s `mutual_checks`: an extended lambda outside
//! a mutual block is refused by [`crate::rules::def::check_extended_lambda`],
//! and inside one it is a member of the block and is visited there.
//!
//! # Deviation from the Haskell original: the user clauses, not the covering
//!
//! Upstream iterates over `funCovering` — the *covering clauses* the coverage
//! checker stored, one per split-tree leaf — and this port does not store
//! them ([`crate::coverage::coverage_check`] is pure with respect to the
//! signature).  So the user clauses (`funClauses`) are checked instead.
//!
//! Every covering clause is an instance of a user clause (its patterns are a
//! substitution instance, its body the user body under that substitution), so
//! the user clause's check, done for arbitrary values of its variables,
//! **implies** each instance's: accepting here never accepts something
//! upstream rejects.  The converse fails in two ways — a user clause the
//! split tree refines (a later clause's constructor pattern splits one of its
//! variables) is checked more generally than upstream checks it, and an
//! unreachable user clause is checked at all where upstream never sees it.
//! Either can turn upstream's acceptance into a failure here, so **a failure
//! is only reported as the user's type error for the first clause**, which
//! is always exact and reachable (the split tree only ever splits on the
//! first live clause's constructor positions, so the first clause's leaves
//! carry exactly its own patterns).  A failure on any later clause is
//! [`TCErr::NotImplemented`]: still a rejection, but an honest "could not
//! check" rather than a confident wrong answer.
//!
//! `normaliseProjP` is not run: this port's `ProjP` already carries the
//! projection's own name, so there is nothing to normalise.

use crate::monad::base::{Comparison, Tc, TCErr, TCM};
use crate::monad::state::Defn;
use agda_syntax::common::NamedArg;

use crate::syntax_internal::{Clause, Pattern, QNameId, Tier};

/// `checkIApplyConfluence_ f`: check every clause of `f`, if `--cubical` is
/// on and `f` is a function.
///
/// ```haskell
/// checkIApplyConfluence_ f = whenM (isJust <$> cubicalOption) $ do
///   inConcreteOrAbstractMode f $ \ d -> do
///   case theDef d of
///     Function{funClauses = cls', funCovering = cls} -> do
///       ...
///       traceCall (CheckFunDefCall (getRange f) f False) $
///         forM_ cls $ checkIApplyConfluence f
///     _ -> return ()
/// ```
///
/// `inConcreteOrAbstractMode` is not spelled: this port never switches the
/// abstract mode (see `rules::def::check_extended_lambda`'s note on
/// `envAbstractMode`), so the check runs in the mode everything else runs in.
pub fn check_i_apply_confluence_(tc: &mut Tc<'_>, f: QNameId) -> TCM<()> {
    if tc.st.pragma_options().cubical.is_none() {
        return Ok(());
    }
    let clauses: Vec<Clause> = match tc
        .st
        .def_id(f)
        .and_then(|d| tc.st.definition(d))
        .map(|d| &d.the_def)
    {
        Some(Defn::Function(fd)) => fd.clauses.to_vec(),
        _ => return Ok(()),
    };
    for (k, cl) in clauses.iter().enumerate() {
        match check_i_apply_confluence(tc, f, cl) {
            Ok(()) => {}
            Err(e @ TCErr::TypeError(_)) if k == 0 => return Err(e),
            Err(TCErr::TypeError(_)) => {
                return Err(TCErr::NotImplemented(
                    "a clause other than the first failed checkIApplyConfluence; upstream \
                     checks the covering clauses (funCovering), which this port does not \
                     store, and those may be finer or exclude this clause",
                ))
            }
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

/// `hasDefP`: does any pattern contain a `DefP` (a higher-inductive-type
/// `hcomp` pattern)?  Iterative.
fn has_def_p(ps: &[NamedArg<crate::syntax_internal::DeBruijnPattern>]) -> bool {
    let mut work: Vec<&crate::syntax_internal::DeBruijnPattern> =
        ps.iter().map(|p| &p.thing.thing).collect();
    while let Some(p) = work.pop() {
        match p {
            Pattern::DefP(..) => return true,
            Pattern::ConP(_, _, qs) => work.extend(qs.iter().map(|q| &q.thing.thing)),
            _ => {}
        }
    }
    false
}

/// `checkIApplyConfluence f cl`: for each interval copattern variable `i` of
/// `cl`, `f ps` and the body agree on the face `~ i ∨ i`.
///
/// ```haskell
/// checkIApplyConfluence f cl = case cl of
///   Clause {clauseBody = Nothing} -> return ()
///   Clause {clauseType = Nothing} -> __IMPOSSIBLE__
///   Clause {namedClausePats = ps} | hasDefP ps -> pure ()
///   cl@Clause { clauseTel = clTel, namedClausePats = ps
///             , clauseType = Just t, clauseBody = Just body } -> do
///       ...
///       forM_ (iApplyVars ps) $ \ i -> do
///         unview <- intervalUnview'
///         let phi = unview $ IMax (argN $ unview (INeg $ argN $ var i)) $ argN $ var i
///         let es = patternsToElims ps
///         let lhs = Def f es
///         ...
///         updateContext clSub (const clCxt) $
///           compareTermOnFace' k CmpEq phi trhs lhs body
/// ```
///
/// On the face `i = i0` the left-hand side `f ps[i0/i]` reduces by the
/// `IApply` endpoint rule to the path's left endpoint (applied to whatever
/// follows), so the comparison is exactly "the body at `i0` is the left
/// endpoint", and likewise at `i1`.
///
/// `updateContext clSub (const clCxt)` is `inTopContext $ addContext clTel`
/// here: a clause's telescope already contains the module parameters (see
/// `rules::def::build_clause`), so the check runs in exactly that context
/// and needs no `buildLHSSubstitutions`.  The continuation `k` upstream only
/// `simplify`s for error messages before `compareTerm`, so it is the plain
/// comparison.
pub fn check_i_apply_confluence(tc: &mut Tc<'_>, f: QNameId, cl: &Clause) -> TCM<()> {
    let Some(body) = cl.body else {
        return Ok(());
    };
    let Some(t) = cl.ty.as_ref() else {
        return crate::monad::base::impossible();
    };
    let ps = &cl.named_pats;
    if has_def_p(ps) {
        return Ok(());
    }
    let ivars = crate::telescope::path::i_apply_vars(ps);
    if ivars.is_empty() {
        return Ok(());
    }
    let trhs = t.thing;
    let tel = cl.tel.clone();
    tc.in_top_context(|tc| {
        tc.add_context_tele(&tel, |tc| {
            for i in ivars {
                use crate::conversion::cubical::{interval_unview, IntervalView};
                let vi = tc.st.terms.var(Tier::Scratch, i, &[]);
                // `phi = ~ i ∨ i`.
                let phi = interval_unview(tc, IntervalView::INeg(vi))
                    .and_then(|ni| interval_unview(tc, IntervalView::IMax(ni, vi)));
                let Some(phi) = phi else {
                    return Err(TCErr::NotImplemented(
                        "checkIApplyConfluence without the interval primitives bound",
                    ));
                };
                let es = crate::rules::lhs::patterns_to_elims(tc, ps)?;
                let lhs = tc.st.terms.def(Tier::Scratch, f, &es);
                // Which clause, which terms: the rejection this check makes is
                // otherwise an unexplained `[UnequalTerms]`.  Env-gated, the
                // same shape as `RAGDA_TERM_DEBUG` and `RAGDA_COVER_DEBUG`.
                if std::env::var_os("RAGDA_IAPPLY_DEBUG").is_some() {
                    let name = tc.st.terms.qname(f).name.concrete.clone();
                    eprintln!(
                        "IAPPLYDEBUG {name:?} var {i}: lhs {} body {} type {}",
                        agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, lhs)),
                        agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, body)),
                        agda_syntax::common::pretty::render(&crate::pretty::raw_type(&tc.st.terms, trhs)),
                    );
                }
                crate::conversion::cubical::compare_term_on_face(
                    tc,
                    Comparison::CmpEq,
                    phi,
                    trhs,
                    lhs,
                    body,
                )?;
            }
            Ok(())
        })
    })
}
