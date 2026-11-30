//! Mirrors `Agda.Interaction.BasicOps.giveExpr`: check an expression the
//! user typed into a hole against the hole's type, in the hole's context, and
//! make it the hole's solution.
//!
//! # Deviation from the Haskell original
//!
//! * `withMetaInfo (mvInfo mv)` re-enters the meta's closure.  This port's
//!   closures keep the context, the checkpoint and (for an interaction load)
//!   the elaborator's variable names and cold environment
//!   ([`crate::monad::state::MetaSite`]); those are what is restored.  A meta
//!   whose site was not recorded refuses.
//! * `redoChecks` (re-running the termination checker over the clause the
//!   hole is in) is the caller's: this crate does not own the post-pass
//!   audit.  See `agda-cli`'s `interaction` module.
//! * The meta's type is a [`crate::telescope::Teletype`] over the context it
//!   was created in, so `t `piApplyM` permute … ctx` is the body itself; a
//!   meta whose telescope does not line up with its context refuses.

use agda_syntax::abstract_syntax as a;
use agda_syntax::common::MetaId;

use crate::conversion::{CompareAs, CompareDirection};
use crate::monad::base::{Judgement, MetaInstantiation, TCErr, Tc, TCM};
use crate::syntax_internal::{Elim, Term, TermId, Tier, Type};
use crate::monad::Comparison;

fn ni(what: &'static str) -> TCErr {
    TCErr::NotImplemented(what)
}

/// `giveExpr force mii mi e`, up to and excluding `redoChecks`.
///
/// Returns the elaborated value.  On error the caller rolls the state back
/// (`handleCommand`'s state restore), so nothing here has to clean up.
pub fn give_expr(tc: &mut Tc<'_>, mi: MetaId, e: &a::Expr, force: bool) -> TCM<TermId> {
    let mv = tc.st.meta(mi).clone();
    let teletype = match &mv.judgement {
        Judgement::HasType { ty, .. } => ty.clone(),
        // `IsSort{} -> __IMPOSSIBLE__`.
        Judgement::IsSort { .. } => return Err(ni("giving to a sort meta (__IMPOSSIBLE__ upstream)")),
    };
    if tc
        .st
        .meta_aux(mv.aux)
        .is_some_and(|a| a.permutation.is_some())
    {
        return Err(ni("giving to a meta with a permutation"));
    }
    let site = tc
        .st
        .display
        .as_deref()
        .and_then(|d| d.meta_sites.get(&mi).cloned())
        .ok_or_else(|| ni("giving to a hole whose context was not recorded"))?;
    let scope = tc
        .st
        .display
        .as_deref()
        .and_then(|d| d.scope(mv.info.scope).cloned());
    // `withMetaInfo`: the meta's context, checkpoint, names and environment.
    let entries = tc.st.contexts.entries(mv.info.context);
    if entries.len() != teletype.tel.entries.len() {
        return Err(ni("giving to a meta whose type does not line up with its context"));
    }
    let mut cx = crate::monad::context::Context::empty();
    for en in entries.into_iter().rev() {
        cx.push(en);
    }
    let cp = mv.info.checkpoint;
    let t = teletype.ty;
    tc.scoped(
        |env| {
            env.context = cx;
            env.current_checkpoint = cp;
            env.vars = site.vars.clone();
            env.cold = site.cold.clone();
        },
        |tc| {
            if let Some(s) = &scope {
                crate::rules::term::set_scope(tc, s);
            }
            give_in_context(tc, mi, &mv.instantiation, e, t, force)
        },
    )
}

/// `redoChecks (Just ii)` (`BasicOps.hs`): after a give, re-run the
/// termination checker over the mutual block of the function whose clause
/// held the hole (`ipClause`).
///
/// Upstream turns a failure into the `TerminationIssue` *warning*, which then
/// appears in the goal buffer's "Errors" section; that section is not rendered
/// by this port, so a failure refuses instead (as does a block the checker
/// cannot decide).  A hole outside any clause (`IPNoClause`) needs nothing.
pub fn redo_checks(tc: &mut Tc<'_>, ii: u32) -> TCM<()> {
    use crate::termination::term_check::TerminationCheckMode;
    use crate::termination::{term_mutual, BlockVerdict, TerminationPolicy};
    let Some(f) = tc
        .st
        .display
        .as_deref()
        .and_then(|d| d.ip_clause.get(&ii).map(|c| c.f))
    else {
        return Ok(());
    };
    let Some(block) = tc
        .st
        .def_id(f)
        .and_then(|id| tc.st.definition(id))
        .map(|d| d.mutual)
    else {
        return Err(ni("redoChecks for a hole whose function has no definition"));
    };
    let policy = TerminationPolicy::from_options(tc.st.policy(), tc.st.pragma_options());
    let verdict = term_mutual(tc, policy, TerminationCheckMode::Check, &[], block);
    if std::env::var_os("RAGDA_GIVE_DEBUG").is_some() {
        eprintln!(
            "GIVEDEBUG redo_checks ii={ii} f={} block={block:?} names={} verdict={verdict:?}",
            tc.st.terms.qname(f),
            tc.st.mutual_block(block).len()
        );
    }
    match verdict {
        BlockVerdict::Terminates | BlockVerdict::NotChecked => Ok(()),
        BlockVerdict::TerminatesNot(_) => Err(ni(
            "a give after which the termination checker reports a TerminationIssue \
             (a warning in the goal buffer upstream, which is not rendered here)",
        )),
        BlockVerdict::CannotDecide(..) => Err(ni(
            "a give after which the termination checker cannot decide the hole's function",
        )),
    }
}

fn give_in_context(
    tc: &mut Tc<'_>,
    mi: MetaId,
    inst: &MetaInstantiation,
    e: &a::Expr,
    t: Type,
    force: bool,
) -> TCM<TermId> {
    // `traceCall (CheckExprCall CmpLeq e t')` is what `check_expr` does.
    // `locallyTC eMutualBlock (const Nothing)`.
    // With no mutual block `initOccursCheck` looks into no definition, and
    // `setMetaOccursCheck mi DontRunMetaOccursCheck` says the same for `mi`;
    // the whole give runs that way (`dont_check_def_occurrences`).
    tc.scoped(
        |env| {
            let c = std::rc::Rc::make_mut(&mut env.cold);
            c.mutual_block = None;
            c.dont_check_def_occurrences = true;
            c.giving = true;
        },
        |tc| give_checked(tc, mi, inst, e, t, force),
    )
}

fn give_checked(
    tc: &mut Tc<'_>,
    mi: MetaId,
    inst: &MetaInstantiation,
    e: &a::Expr,
    t: Type,
    force: bool,
) -> TCM<TermId> {
    let v = crate::rules::term::check_expr(tc, e, t)?;
    // `args <- getContextArgs`.
    let n = tc.env.context.len();
    let args: Vec<(crate::syntax_internal::ArgInfoId, TermId)> = (0..n)
        .map(|k| {
            let i = n - 1 - k;
            let en = tc
                .env
                .context
                .lookup(i)
                .expect("a context entry within the context's length");
            let info = tc.st.terms.dom(en.dom).info;
            (info, tc.st.terms.var(Tier::Scratch, i, &[]))
        })
        .collect();
    // Upstream reads `mvInstantiation mv` from before `checkExpr`.  The check
    // can solve `mi` itself: `coerce`'s `blockTerm` ends in
    // `solveAwakeConstraints`, which retries a postponed problem woken by
    // any solved problem (`wakeIfBlockedOnProblem` of an `alwaysUnblock`
    // `UnBlock`, `Blockers.hs:277`), and that problem may solve the hole
    // (`test/interaction/Issue2028`).  Upstream's `assign` then writes the
    // meta a second time; here a meta solved by now is compared with the
    // given term instead, as an already-instantiated one is, which agrees
    // with upstream whenever the two solutions are equal and fails the give
    // otherwise.
    let solved_meanwhile = matches!(tc.st.meta(mi).instantiation, MetaInstantiation::InstV(_));
    match inst {
        _ if solved_meanwhile => {
            if !agda_syntax::common::is_irrelevant(&tc.env.cold.modality) {
                let es: Vec<Elim> = args.iter().map(|(i, v)| Elim::Apply(*i, *v)).collect();
                let m = tc.st.terms.meta_v(Tier::Scratch, mi, &es);
                let v2 = crate::reduce::instantiate(tc, m)?;
                crate::conversion::equal_term(tc, t, v, v2)?;
            }
        }
        MetaInstantiation::InstV(_) => {
            // `unlessM ((Irrelevant ==) <$> viewTC eRelevance)`: an irrelevant
            // context does not compare.
            if !agda_syntax::common::is_irrelevant(&tc.env.cold.modality) {
                let es: Vec<Elim> = args.iter().map(|(i, v)| Elim::Apply(*i, *v)).collect();
                let m = tc.st.terms.meta_v(Tier::Scratch, mi, &es);
                let v2 = crate::reduce::instantiate(tc, m)?;
                crate::conversion::equal_term(tc, t, v, v2)?;
            }
        }
        _ => {
            // `nowSolvingConstraints $ assign DirEq mi args v (AsTermsOf t')`.
            tc.scoped(
                |env| env.flags.set_solving_constraints(true),
                |tc| {
                    crate::meta_vars::assign(
                        tc,
                        CompareDirection::DirEq,
                        mi,
                        &args,
                        v,
                        CompareAs::AsTermsOf(t),
                    )
                },
            )?;
        }
    }
    // `wakeupConstraints mi`.
    crate::constraints::wakeup_constraints(tc, mi)?;
    // `solveSizeConstraints DontDefaultSizes`: sized types are out of scope.
    // The double check, `unless (cubical || force == WithForce)`.
    let cubical = tc.st.pragma_options().cubical.is_some();
    if !(cubical || force) {
        let vfull = crate::meta_vars::instantiate_full::instantiate_full(tc, v)?;
        crate::check_internal::check_internal(tc, vfull, Comparison::CmpLeq, t)?;
    }
    // Make sure the meta really is solved now: a give that left it open
    // (an `assign` that postponed) is not a give this build can report.
    let m = tc.st.terms.meta_v(Tier::Scratch, mi, &[]);
    let after = crate::reduce::instantiate(tc, m)?;
    if matches!(tc.st.terms.view(after), Term::MetaV(x, _) if x == mi) {
        return Err(ni("a give that left its meta unsolved"));
    }
    Ok(v)
}
