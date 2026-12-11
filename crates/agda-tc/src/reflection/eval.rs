//! `Agda.TypeChecking.Unquote`'s `evalTCM`: the interpreter for reflected
//! `TC` computations, and `runUnquoteM`, `unquoteTCM`, `unquoteTactic`.
//!
//! # What is interpreted, and what is refused
//!
//! Every primitive this file runs does exactly what upstream's does, through
//! the real checker: `unify` is `inferExpr`/`checkExpr`/`equalTerm`,
//! `checkType` is `isType_`/`checkExpr`, `unquoteTC` is `checkExpr`,
//! `declareDef` is `addConstant`.  The primitives listed in [`refused`] are
//! declared (so `Agda.Builtin.Reflection` loads) but refuse when run.
//!
//! # `catchTC` and the limits of "over-rejection is safe"
//!
//! Upstream's `catchTC m h` runs `h` whenever `m` raises a `TCErr`.  In this
//! port that would turn *any* over-rejection inside `m` — a conversion this
//! build cannot yet decide, say — into a silent change of control flow: `h`
//! runs where agda would have kept `m`'s result, and whatever `h` does is then
//! checked as if agda had done it.  An over-rejection stops being safe the
//! moment something catches it.
//!
//! So `catchTC` here catches exactly the type errors this port reports under
//! a vetted upstream name (`crate::error_names::type_error_name`, the same
//! table that makes a top-level error exit 42 rather than 86): the
//! `typeError` primitive's `UserError`, a failed `unify`'s `UnequalTerms`,
//! and so on, which agda raises at the same point.  A `NotImplemented`
//! refusal, a catch-all `GenericError` and any unvetted constructor are
//! never handed to `h`; a type error of the last two kinds becomes a
//! refusal (exit 86).  The residual risk is the one the exit-42 verdict
//! already carries: a *wrong* vetted rejection would now also redirect
//! control flow.  `runSpeculative` needs no such care: it does not branch on
//! failure.
//!
//! # The `UnquoteM` state
//!
//! `Dirty` (a definition has been added, so `commitTC` is an error) and the
//! list of names declared (checked for definitions at the end, upstream's
//! `isDefined`).  The original context is kept for `inOriginalContext`.
//! `BlockedOnMeta` (from `reduceQuotedTerm` or `blockTC`) leaves through
//! `TCState::unquote_blocked`; `unquote_tactic` restores the starting state
//! and posts an `UnquoteTactic` constraint.  The commit snapshot a block
//! after `commitTC` would restore is not kept, so that case is refused.

use super::quote::QuotingKit;
use super::reflected::RTerm;
use super::to_abstract::{self, Vars};
use super::unquote::{self as u, is_def, D};
use crate::monad::base::{ReduceDefs, TCErr, Tc, TypeError, TCM};
use crate::monad::builtin::get_builtin_;
use crate::rules::{VarEntry, VarStack};
use crate::syntax_internal::{Elim, QNameId, Term, TermId, Tier, Type, Univ};
use agda_syntax::builtin::BuiltinId as B;
use agda_syntax::common;
use std::rc::Rc;

/// The `ReaderT Context` and `StateT UnquoteState` of `UnquoteM`.
pub struct UnquoteState {
    dirty: bool,
    /// `tell`: names declared by the computation.
    pub declared: Vec<QNameId>,
    /// The environment the computation started in, for `inOriginalContext`.
    original: crate::monad::base::TCEnv,
    /// A step budget: a `TC` computation can loop, and so can agda on it;
    /// this bounds the loop and refuses.
    steps: u64,
    /// A `commitTC` has run, so a `BlockedOnMeta` would restore *its* state.
    committed: bool,
    /// `envUnquoteNormalise`.
    normalise: bool,
    /// `envReconstructed`.
    reconstructed: bool,
    /// `envExpandLastBool`.
    expand_last: bool,
    /// Whether declarations are allowed: the context is exactly the current
    /// module's parameters, which `unquoteM`'s fresh section
    /// ([`in_fresh_module_if_free_params`]) guarantees.  A tactic run without
    /// one (an `@tactic` argument, a case split) under extra variables does
    /// not declare.
    pub may_declare: bool,
    /// How many times the `noConstraints` primitive has raised its
    /// `UnsolvedConstraints` (see [`tc_catch_error`]).
    no_constraints_failed: u64,
}

const STEP_LIMIT: u64 = 50_000_000;

impl UnquoteState {
    /// The environment the computation started in (`inOriginalContext`).
    pub fn original_env(&self) -> crate::monad::base::TCEnv {
        self.original.clone()
    }

    /// `setDirty`.
    pub fn set_dirty(&mut self) {
        self.dirty = true;
    }

    pub fn new(tc: &Tc<'_>, may_declare: bool) -> UnquoteState {
        UnquoteState {
            dirty: false,
            declared: Vec::new(),
            original: tc.env.clone(),
            steps: 0,
            normalise: false,
            reconstructed: false,
            expand_last: true,
            may_declare,
            committed: false,
            no_constraints_failed: 0,
        }
    }
}

fn unit(tc: &mut Tc<'_>) -> TCM<TermId> {
    get_builtin_(tc.st, B::BuiltinUnitUnit)
}

fn bool_term(tc: &mut Tc<'_>, b: bool) -> TCM<TermId> {
    get_builtin_(tc.st, if b { B::BuiltinTrue } else { B::BuiltinFalse })
}

/// `toAbstract_` on a reflected term, in the current context.
fn to_abstract(tc: &mut Tc<'_>, t: &RTerm) -> TCM<agda_syntax::abstract_syntax::Expr> {
    let mut vars = Vars::from_context(tc)?;
    to_abstract::leaked_show_all(to_abstract::term(tc, &mut vars, t, 0))
}

fn reduce_all_defs<R>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> R) -> R {
    tc.scoped(
        |e| Rc::make_mut(&mut e.cold).reduce_defs = ReduceDefs::Everything,
        k,
    )
}

/// `process v`: `normalise` under `withNormalisation true`, else
/// `instantiateFull`, including the `etaOnce` its `Term` instance ends in
/// (`Reduce.hs:1629`): the contraction is observable in the quoted result.
fn process(tc: &mut Tc<'_>, st: &UnquoteState, v: TermId) -> TCM<TermId> {
    if st.normalise {
        crate::reduce::normalise(tc, v)
    } else {
        crate::meta_vars::instantiate_full::instantiate_full_eta(tc, v)
    }
}

fn process_ty(tc: &mut Tc<'_>, st: &UnquoteState, t: Type) -> TCM<Type> {
    if st.normalise {
        Ok(Type {
            sort: t.sort,
            term: crate::reduce::normalise(tc, t.term)?,
        })
    } else {
        crate::meta_vars::instantiate_full::instantiate_full_eta_type(tc, t)
    }
}

/// `quotingKit`, reading `isReconstructed` (`Quote.hs:266,294`): under
/// `withReconstructed true` the quoted `con`/`def` arguments are the term's
/// own (reconstructed) ones, with no `unknown` placeholders.
fn kit(tc: &mut Tc<'_>, st: &UnquoteState) -> TCM<QuotingKit> {
    let mut k = QuotingKit::new(tc)?;
    k.reconstructed = st.reconstructed;
    Ok(k)
}

/// `locallyReduceAllDefs $ reconstructParameters a v`.
fn recons(tc: &mut Tc<'_>, a: Type, v: TermId) -> TCM<TermId> {
    reduce_all_defs(tc, |tc| crate::reconstruct_parameters::reconstruct_parameters(tc, a, v))
}

/// `locallyReduceAllDefs $ reconstructParametersInType a`.
fn recons_ty(tc: &mut Tc<'_>, a: Type) -> TCM<Type> {
    reduce_all_defs(tc, |tc| crate::reconstruct_parameters::reconstruct_parameters_in_type(tc, a))
}

/// `mkT l a = El (Type (atomicLevel l)) a`.
fn mk_t(tc: &mut Tc<'_>, l: TermId, a: TermId) -> Type {
    let lv = tc.st.terms.max_level(
        Tier::Scratch,
        0,
        &[crate::syntax_internal::PlusLevel { n: 0, atom: l }],
    );
    let sort = tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, lv);
    Type { sort, term: a }
}

/// `runUnquoteM`'s problem (`Unquote.hs:112-114`):
///
/// ```haskell
/// pid <- fresh  -- Create a fresh problem for the unquote call. Used in tcSolveInstances.
/// z   <- localTC (set eUnquoteProblem (Just pid)) $
///          solvingProblem pid $ unpackUnquoteM m cxt (Clean, s)
/// ```
///
/// Every constraint the run adds belongs to `pid` (as well as to the
/// problems already active), which is how [`tc_solve_instances`] tells the
/// run's own instance constraints from the ones around it.  The tail is
/// `solvingProblem`'s (`Monad/Constraints.hs:28-32`).
pub(super) fn in_unquote_problem<R>(
    tc: &mut Tc<'_>,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let pid = crate::constraints::fresh_problem(tc);
    let mut ps: Vec<common::ProblemId> = match &tc.env.active_problems {
        Some(v) => v.to_vec(),
        None => Vec::new(),
    };
    ps.push(pid);
    let ps: Rc<Box<[common::ProblemId]>> = Rc::new(ps.into_boxed_slice());
    let r = tc.scoped(
        |e| {
            e.active_problems = Some(ps);
            Rc::make_mut(&mut e.cold).unquote_problem = Some(pid);
        },
        k,
    )?;
    crate::constraints::wake_if_problem_solved(tc, pid);
    Ok(r)
}

/// `tcSolveInstances` (`Unquote.hs:1148-1164`):
///
/// ```haskell
/// tcSolveInstances = liftTCM $ do
///   locallyTCState stPostponeInstanceSearch (const False) $ do
///     -- Steal instance constraints (TODO: not all!)
///     current <- viewTC eActiveProblems
///     topPid  <- fromMaybe __IMPOSSIBLE__ <$> viewTC eUnquoteProblem
///     let steal pc@(PConstr pids u c)
///           | isInstance pc
///           , Set.member topPid pids = PConstr (Set.union current pids) u c
///           | otherwise              = pc
///         isInstance c | FindInstance{} <- clValue (theConstraint c) = True
///                      | otherwise                                   = False
///     modifyAwakeConstraints    $ map steal
///     modifySleepingConstraints $ map steal
///     wakeConstraints (wakeUpWhen_ isInstance)
///     solveSomeAwakeConstraints isInstance True  -- Force solving them now!
///   primUnitUnit
/// ```
///
/// The stolen constraints join the active problems, so an enclosing
/// `noConstraints` sees the ones left unsolved; the instance constraints of
/// other problems are woken and tried too, but belong to no one new.
fn tc_solve_instances(tc: &mut Tc<'_>) -> TCM<TermId> {
    use crate::monad::state::{Constraint, StateFlag};
    let Some(top) = tc.env.cold.unquote_problem else {
        return crate::monad::base::impossible();
    };
    let current: Vec<common::ProblemId> = match &tc.env.active_problems {
        Some(v) => v.to_vec(),
        None => Vec::new(),
    };
    let is_instance = |c: &Constraint| matches!(c, Constraint::FindInstance { .. });
    let old = tc.st.flag(StateFlag::PostponeInstanceSearch);
    tc.st.set_flag(StateFlag::PostponeInstanceSearch, false);
    tc.st.steal_constraints_where(top, &current, is_instance);
    tc.st.wake_constraints_where(is_instance);
    let r = crate::constraints::solve_some_awake_constraints(tc, is_instance, true);
    tc.st.set_flag(StateFlag::PostponeInstanceSearch, old);
    r?;
    unit(tc)
}

/// The names of the primitives that are declared and refuse when run.
fn refused(tc: &Tc<'_>, f: QNameId) -> Option<&'static str> {
    const ROWS: &[(agda_syntax::builtin::BuiltinId, &str)] = &[
        (B::BuiltinAgdaTCMPragmaForeign, "pragmaForeign"),
        (B::BuiltinAgdaTCMPragmaCompile, "pragmaCompile"),
        (B::BuiltinAgdaTCMWithExpandLast, "withExpandLast"),
        (B::BuiltinAgdaTCMAskExpandLast, "askExpandLast"),
        (B::BuiltinAgdaTCMAskReduceDefs, "askReduceDefs (its list order is NameId order)"),
    ];
    ROWS.iter().find(|(b, _)| is_def(tc, f, *b)).map(|(_, s)| *s)
}

/// `evalTCM`.  `bindTC` chains are run iteratively; the other combinators
/// recurse, under the depth budget.
pub fn eval_tcm(tc: &mut Tc<'_>, st: &mut UnquoteState, v: TermId, d: u32) -> TCM<TermId> {
    super::depth_check(tc, d, "evalTCM")?;
    let mut conts: Vec<TermId> = Vec::new();
    let mut cur = v;
    loop {
        st.steps += 1;
        if st.steps > STEP_LIMIT {
            return Err(TCErr::NotImplemented(
                "a TC computation that ran past this port's step budget",
            ));
        }
        let w = u::reduce_quoted(tc, cur)?;
        let (f, es) = match tc.st.terms.view(w) {
            Term::Def(f, _) => (f, tc.st.terms.spine(w).to_vec()),
            // `failEval = throwError $ NonCanonical "type checking computation" v`
            // (`Unquote.hs:602`).
            _ => return Err(u::throw(tc, crate::monad::base::UnquoteError::NonCanonical)),
        };
        if es.iter().any(|e| matches!(e, Elim::Proj(..))) {
            return Err(u::throw(tc, crate::monad::base::UnquoteError::NonCanonical));
        }
        // `I.Def f [_, _, _, _, m, k] | f isDef bindTC -> tcBind m k`.
        if es.len() == 6 && is_def(tc, f, B::BuiltinAgdaTCMBind) {
            conts.push(u::elim_arg(es[5])?);
            cur = u::elim_arg(es[4])?;
            continue;
        }
        let r = step(tc, st, f, &es, d)?;
        match conts.pop() {
            Some(k) => cur = u::apply1(tc, k, r),
            None => return Ok(r),
        }
    }
}

/// One non-`bindTC` primitive.
fn step(
    tc: &mut Tc<'_>,
    st: &mut UnquoteState,
    f: QNameId,
    es: &[Elim],
    d: u32,
) -> TCM<TermId> {
    if let Some(what) = refused(tc, f) {
        return Err(TCErr::NotImplemented(what));
    }
    let arg = |i: usize| u::elim_arg(es[i]);
    let n = es.len();
    let isd = |tc: &Tc<'_>, b| is_def(tc, f, b);
    let dd = D(d);
    match n {
        0 => {
            if isd(tc, B::BuiltinAgdaTCMGetContext) {
                return tc_get_context(tc, st);
            }
            if isd(tc, B::BuiltinAgdaTCMSolveInstances) {
                return tc_solve_instances(tc);
            }
            if isd(tc, B::BuiltinAgdaTCMCommit) {
                // `when (dirty == Dirty) $ throwError CommitAfterDef`.
                if st.dirty {
                    return Err(u::throw(tc, crate::monad::base::UnquoteError::CommitAfterDef));
                }
                // `modify (second $ const s)`: the restore point moves here.
                st.committed = true;
                return unit(tc);
            }
            if isd(tc, B::BuiltinAgdaTCMAskNormalisation) {
                return bool_term(tc, st.normalise);
            }
            if isd(tc, B::BuiltinAgdaTCMAskReconstructed) {
                return bool_term(tc, st.reconstructed);
            }
        }
        1 => {
            let x = arg(0)?;
            if isd(tc, B::BuiltinAgdaTCMGetInstances) {
                // ```haskell
                // tcGetInstances m = liftTCM (getInstanceCandidates m) >>= \case
                //   Left unblock -> do s <- gets snd; throwError (BlockedOnMeta s unblock)
                //   Right cands -> liftTCM $ buildList <*> mapM (quoteTerm . candidateTerm) cands
                // ```
                // (`Unquote.hs:1140`), the meta unquoted first (`uqFun1`).
                let m = u::un_meta(tc, x)?;
                return match crate::instance_arguments::get_instance_candidates(tc, m)? {
                    Err(b) => {
                        tc.st.unquote_blocked = Some(b);
                        Err(TCErr::NotImplemented(u::UNQUOTE_BLOCKED))
                    }
                    Ok(cands) => {
                        let k = kit(tc, st)?;
                        let mut items = Vec::with_capacity(cands.len());
                        for c in cands {
                            items.push(k.quote_term(tc, c.term)?);
                        }
                        Ok(k.list(tc, items))
                    }
                };
            }
            if isd(tc, B::BuiltinAgdaTCMInferType) {
                // `tcInferType` (`Unquote.hs:783`).
                let v = u::un_term(tc, x, dd)?;
                let e = to_abstract(tc, &v)?;
                let (_, a) = crate::rules::term::infer_expr(tc, &e)?;
                let a = process_ty(tc, st, a)?;
                let a = if st.reconstructed { recons_ty(tc, a)? } else { a };
                return kit(tc, st)?.quote_type(tc, a);
            }
            if isd(tc, B::BuiltinAgdaTCMNormalise) {
                // `tcNormalise` (`Unquote.hs:840`).
                let v = u::un_term(tc, x, dd)?;
                let e = to_abstract(tc, &v)?;
                let (v, t) = reduce_all_defs(tc, |tc| crate::rules::term::infer_expr(tc, &e))?;
                let v = crate::reduce::normalise(tc, v)?;
                let v = if st.reconstructed {
                    let t = Type { sort: t.sort, term: crate::reduce::normalise(tc, t.term)? };
                    recons(tc, t, v)?
                } else {
                    v
                };
                return kit(tc, st)?.quote_term(tc, v);
            }
            if isd(tc, B::BuiltinAgdaTCMReduce) {
                // `tcReduce` (`Unquote.hs:853`).
                let v = u::un_term(tc, x, dd)?;
                let e = to_abstract(tc, &v)?;
                let (v, t) = reduce_all_defs(tc, |tc| crate::rules::term::infer_expr(tc, &e))?;
                let v = crate::meta_vars::instantiate_full::instantiate_full_eta(tc, v)?;
                let v = crate::reduce::reduce(tc, v)?;
                let v = if st.reconstructed {
                    let t = crate::meta_vars::instantiate_full::instantiate_full_eta_type(tc, t)?;
                    let t = Type { sort: t.sort, term: crate::reduce::reduce(tc, t.term)? };
                    recons(tc, t, v)?
                } else {
                    v
                };
                return kit(tc, st)?.quote_term(tc, v);
            }
            if isd(tc, B::BuiltinAgdaTCMGetType) {
                // `tcGetType` (`Unquote.hs:927`).
                let q = u::un_qname(tc, x)?;
                let qn = tc.st.terms.qname(q).clone();
                let Some((_, ty, _, _)) = crate::rules::term::const_info(tc, &qn)? else {
                    // `constInfo x = either err return =<< getConstInfo' x
                    //   where err _ = unquoteError $ UnboundName x` (`Unquote.hs:923-925`).
                    return crate::rules::type_error(
                        tc,
                        crate::monad::base::TypeError::UnquoteFailed(
                            crate::monad::base::UnquoteError::UnboundName(q),
                        ),
                    );
                };
                let ty = if st.reconstructed { recons_ty(tc, ty)? } else { ty };
                return kit(tc, st)?.quote_type(tc, ty);
            }
            if isd(tc, B::BuiltinAgdaTCMGetDefinition) {
                let q = u::un_qname(tc, x)?;
                return super::defn::quote_definition(tc, q, st.reconstructed);
            }
            if isd(tc, B::BuiltinAgdaTCMIsMacro) {
                let q = u::un_qname(tc, x)?;
                // `isMacro . theDef <$> constInfo x`, mode-sensitive.
                let def = super::quote::const_info_visible(tc, q)?;
                let is = match &def.the_def {
                    crate::monad::state::Defn::Function(fd) => {
                        fd.flags.0 & crate::monad::state::FunctionFlags::MACRO != 0
                    }
                    _ => false,
                };
                return bool_term(tc, is);
            }
            if isd(tc, B::BuiltinAgdaTCMFreshName) {
                let s = u::un_string(tc, x)?;
                return tc_fresh_name(tc, &s);
            }
            if isd(tc, B::BuiltinAgdaTCMFormatErrorParts) {
                // `tcFormatErrorParts msg = quoteString . prettyShow <$> renderErrorParts msg`
                // (`Unquote.hs:766-767`).
                let parts = u::un_list(tc, x, dd, u::un_error_part_full)?;
                let s = render_error_parts(tc, parts)?;
                // The rendering prints binder names, and the program gets it
                // as a string.
                u::refuse_unknown_picked_name(&s)?;
                return Ok(super::quote::QuotingKit::quote_string_pub(tc, &s));
            }
        }
        2 => {
            let (x, y) = (arg(0)?, arg(1)?);
            if isd(tc, B::BuiltinAgdaTCMUnify) {
                let a = u::un_term(tc, x, dd)?;
                let b = u::un_term(tc, y, dd)?;
                return tc_unify(tc, &a, &b);
            }
            if isd(tc, B::BuiltinAgdaTCMCheckType) {
                // `tcCheckType` (`Unquote.hs:796`).
                let v = u::un_term(tc, x, dd)?;
                let a = u::un_term(tc, y, dd)?;
                let ae = to_abstract(tc, &a)?;
                let a = crate::rules::modality::work_on_types(tc, |tc| {
                    reduce_all_defs(tc, |tc| crate::rules::term::is_type_(tc, &ae))
                })?;
                let e = to_abstract(tc, &v)?;
                let v = crate::rules::term::check_expr(tc, &e, a)?;
                let v = process(tc, st, v)?;
                let v = if st.reconstructed { recons(tc, a, v)? } else { v };
                return kit(tc, st)?.quote_term(tc, v);
            }
            if isd(tc, B::BuiltinAgdaTCMCheckFromString) {
                // ```haskell
                // tcCheckFromString str a = do
                //   (C.ExprWhere c wh , _) <- runPM $ parsePosString exprWhereParser (startPos Nothing) (T.unpack str)
                //   r <- isReconstructed
                //   e <- concreteToAbstract_ c
                //   a <- workOnTypes $ locallyReduceAllDefs $ isType_ =<< toAbstract_ a
                //   v <- checkExpr e a
                //   if r then … else quoteTerm =<< process v
                // ```
                // (`Unquote.hs:810-823`).
                let s = u::un_string(tc, x)?;
                let a = u::un_term(tc, y, dd)?;
                let e = scope_check_string(tc, &s)?;
                let ae = to_abstract(tc, &a)?;
                let a = crate::rules::modality::work_on_types(tc, |tc| {
                    reduce_all_defs(tc, |tc| crate::rules::term::is_type_(tc, &ae))
                })?;
                let v = crate::rules::term::check_expr(tc, &e, a)?;
                let v = process(tc, st, v)?;
                let v = if st.reconstructed { recons(tc, a, v)? } else { v };
                return kit(tc, st)?.quote_term(tc, v);
            }
            if isd(tc, B::BuiltinAgdaTCMDeclareDef) {
                return tc_declare_def_(tc, st, x, y, dd, agda_syntax::abstract_syntax::name::KindOfName::FunName);
            }
            if isd(tc, B::BuiltinAgdaTCMDeclarePostulate) {
                return tc_declare_def_(tc, st, x, y, dd, agda_syntax::abstract_syntax::name::KindOfName::AxiomName);
            }
            if isd(tc, B::BuiltinAgdaTCMDefineFun) {
                return super::decls::tc_define_fun(tc, st, x, y, dd);
            }
            if isd(tc, B::BuiltinAgdaTCMDefineData) {
                return super::decls::tc_define_data(tc, st, x, y, dd);
            }
            if isd(tc, B::BuiltinAgdaTCMQuoteOmegaTerm) {
                // `tcQuoteTerm (sort $ Inf UType 0) (unElim v)`.  Under
                // `withReconstructed true` upstream checks `v` against `Setω`
                // itself rather than against `v`'s type; what that does on a
                // non-type is not reproduced, so it is refused.
                if st.reconstructed {
                    return Err(TCErr::NotImplemented(
                        "quoteωTC under withReconstructed true (tcQuoteTerm at sort Setω)",
                    ));
                }
                let v = process(tc, st, y)?;
                return kit(tc, st)?.quote_term(tc, v);
            }
        }
        3 => {
            let (l, a, x) = (arg(0)?, arg(1)?, arg(2)?);
            if isd(tc, B::BuiltinAgdaTCMReturn) {
                return Ok(x);
            }
            if isd(tc, B::BuiltinAgdaTCMBlock) {
                // `tcBlock x = do s <- gets snd; throwError (BlockedOnMeta s x)`
                // (`Unquote.hs:752`), the argument unquoted first (`uqFun1`).
                // The blocker leaves through `TCState::unquote_blocked`, the
                // same channel `reduceQuotedTerm`'s `BlockedOnMeta` uses, and
                // `unquote_tactic` postpones the tactic on it.  Like every
                // `UnquoteError`, it is not a `TCErr` that `catchTC` sees.
                let b = u::un_blocker(tc, x)?;
                tc.st.unquote_blocked = Some(b);
                return Err(TCErr::NotImplemented(u::UNQUOTE_BLOCKED));
            }
            if isd(tc, B::BuiltinAgdaTCMTypeError) {
                let parts = u::un_list(tc, x, dd, u::un_error_part)?;
                let msg: String = parts
                    .into_iter()
                    .map(|p| p.unwrap_or_else(|| "<term>".to_owned()))
                    .collect();
                return crate::rules::type_error(tc, TypeError::UserError(msg.into_boxed_str()));
            }
            if isd(tc, B::BuiltinAgdaTCMQuoteTerm) {
                // `tcQuoteTerm (mkT l a) v` (`Unquote.hs:826`).
                let v = process(tc, st, x)?;
                let v = if st.reconstructed {
                    let ty = mk_t(tc, l, a);
                    recons(tc, ty, v)?
                } else {
                    v
                };
                return kit(tc, st)?.quote_term(tc, v);
            }
            if isd(tc, B::BuiltinAgdaTCMUnquoteTerm) {
                // `tcUnquoteTerm (mkT l a) v = checkExpr (toAbstract_ v) (mkT l a)`.
                let ty = mk_t(tc, l, a);
                let v = u::un_term(tc, x, dd)?;
                let e = to_abstract(tc, &v)?;
                return crate::rules::term::check_expr(tc, &e, ty);
            }
            if isd(tc, B::BuiltinAgdaTCMDebugPrint) {
                // `tcFun3 tcDebugPrint l a u`: all three are decoded.
                let _ = u::un_string(tc, l)?;
                let _ = u::un_nat(tc, a)?;
                let _ = u::un_list(tc, x, dd, u::un_error_part)?;
                return unit(tc);
            }
            if isd(tc, B::BuiltinAgdaTCMNoConstraints) {
                // `tcNoConstraints m = liftU1 reallyNoConstraints (evalTCM m)`
                // (`Unquote.hs:777`): the computation runs as a problem of
                // its own, and a constraint of that problem left unsolved,
                // blocking or not, is `UnsolvedConstraints`.  A constraint
                // the computation added and solved, or one that belongs to
                // no problem (added while a woken constraint was re-solved),
                // is not an error.
                let r = crate::constraints::really_no_constraints(tc, |tc| {
                    eval_tcm(tc, st, x, d + 1)
                });
                if matches!(&r, Err(TCErr::TypeError(e)) if matches!(e.kind, TypeError::UnsolvedConstraints(_))) {
                    st.no_constraints_failed += 1;
                }
                return r;
            }
            if isd(tc, B::BuiltinAgdaTCMDeclareData) {
                // `uqFun3 tcDeclareData l a u` (`Unquote.hs:647`).
                return super::decls::tc_declare_data(tc, st, l, a, x, dd);
            }
            if isd(tc, B::BuiltinAgdaTCMExec) {
                // `tcFun3 tcExec l a u` (`Unquote.hs:649`): the three
                // arguments are unquoted, then
                //
                // ```haskell
                // tcExec exe args stdIn = do
                //   requireAllowExec
                // requireAllowExec = unlessM (optAllowExec <$> pragmaOptions) $ typeError NeedOptionAllowExec
                // ```
                // (`Unquote.hs:1185-1201`).  Running an executable is not
                // ported: with `--allow-exec` this refuses.
                let _ = u::un_string(tc, l)?;
                let _ = u::un_list(tc, a, dd, |tc, t, _| u::un_string(tc, t))?;
                let _ = u::un_string(tc, x)?;
                if !tc.st.pragma_options().allow_exec {
                    return crate::rules::type_error(tc, TypeError::NeedOptionAllowExec);
                }
                return Err(TCErr::NotImplemented("execTC under --allow-exec"));
            }
            if isd(tc, B::BuiltinAgdaTCMRunSpeculative) {
                return tc_run_speculative(tc, st, x, d);
            }
            if isd(tc, B::BuiltinAgdaTCMWorkOnTypes) {
                return crate::rules::modality::work_on_types(tc, |tc| eval_tcm(tc, st, x, d + 1));
            }
        }
        4 => {
            let (m, h) = (arg(2)?, arg(3)?);
            if isd(tc, B::BuiltinAgdaTCMCatchError) {
                return tc_catch_error(tc, st, m, h, d);
            }
            if isd(tc, B::BuiltinAgdaTCMWithNormalisation) {
                let b = u::un_bool(tc, m)?;
                let old = std::mem::replace(&mut st.normalise, b);
                let r = eval_tcm(tc, st, h, d + 1);
                st.normalise = old;
                return r;
            }
            if isd(tc, B::BuiltinAgdaTCMWithReconstructed) {
                let b = u::un_bool(tc, m)?;
                let old = std::mem::replace(&mut st.reconstructed, b);
                let r = eval_tcm(tc, st, h, d + 1);
                st.reconstructed = old;
                return r;
            }
            if isd(tc, B::BuiltinAgdaTCMWithReduceDefs) {
                let (b, xs) = u::un_pair(tc, m)?;
                let only = u::un_bool(tc, b)?;
                let xs = u::un_list(tc, xs, D(d), |tc, t, _| u::un_qname(tc, t))?;
                let set: rustc_hash::FxHashSet<QNameId> = xs.into_iter().collect();
                let rd = if only {
                    ReduceDefs::OnlyReduceDefs(Rc::new(set))
                } else {
                    ReduceDefs::DontReduceDefs(Rc::new(set))
                };
                return tc.scoped(
                    |e| Rc::make_mut(&mut e.cold).reduce_defs = rd,
                    |tc| eval_tcm(tc, st, h, d + 1),
                );
            }
            if isd(tc, B::BuiltinAgdaTCMInContext) {
                return tc_in_context(tc, st, m, h, d);
            }
        }
        5 => {
            if isd(tc, B::BuiltinAgdaTCMExtendContext) {
                let (s, a, m) = (arg(2)?, arg(3)?, arg(4)?);
                return tc_extend_context(tc, st, s, a, m, d);
            }
        }
        _ => {}
    }
    let _ = st.expand_last;
    // `failEval` again.  Named as upstream's error only for a head that is a
    // postulate (`Fail/PostulateMacro`): for any other head, falling through
    // every arm above may be this port's gap and not the program's.
    let is_axiom = tc
        .st
        .def_id(f)
        .and_then(|i| tc.st.definition(i))
        .is_some_and(|def| matches!(def.the_def, crate::monad::state::Defn::Axiom { .. }));
    if is_axiom {
        return Err(u::throw(tc, crate::monad::base::UnquoteError::NonCanonical));
    }
    Err(u::unquote_error(
        "evalTCM: a type checking computation that is not canonical",
    ))
}

/// `tcUnify`.
fn tc_unify(tc: &mut Tc<'_>, a: &RTerm, b: &RTerm) -> TCM<TermId> {
    let ea = to_abstract(tc, a)?;
    let (u, ty) = reduce_all_defs(tc, |tc| crate::rules::term::infer_expr(tc, &ea))?;
    let eb = to_abstract(tc, b)?;
    let v = reduce_all_defs(tc, |tc| crate::rules::term::check_expr(tc, &eb, ty))?;
    crate::conversion::equal_term(tc, ty, u, v)?;
    unit(tc)
}

/// `prettyShow <$> renderErrorParts msg` (`Unquote.hs:329-344`, `:767`):
///
/// ```haskell
/// renderErrorParts = vcat . map (hcat . map prettyTCM) . splitLines
/// ```
///
/// # What is rendered, and why that is exact
///
/// The string is a *value* the macro can inspect, so it has to be agda's
/// string to the character.  Only parts whose `prettyTCM` is a single `text`
/// are rendered: a `strErr`, a `nameErr`, and a `termErr` that
/// `toAbstractWithoutImplicit` turns into a bare name (`def f []`,
/// `con c []`: `A.Def`/`A.Macro`/`A.Proj`/`A.Con`, which `toConcrete` prints
/// as `C.Ident` of `lookupQName AmbiguousConProjs`, `AbstractToConcrete.hs:758`,
/// with a leading `.` for a system projection).  An `hcat` of `text`s never
/// breaks a line, and `splitLines` gives every line at least one part, so the
/// `Doc` renders as the lines' texts joined by `\n` whatever the page width.
///
/// Everything else is refused: a term with arguments or binders (its layout
/// depends on `sep`/`fsep` and the 100-column, 1.5-ribbon page), a
/// pattern, a name with no concrete name in scope (its out-of-scope spelling),
/// one every in-scope spelling of which a local shadows, and a constructor a
/// nullary pattern synonym could fold (`tryToRecoverPatternSyn`).
fn render_error_parts(tc: &mut Tc<'_>, parts: Vec<u::ErrorPart>) -> TCM<String> {
    use agda_syntax::abstract_syntax as a;
    use agda_syntax::common::pretty::Pretty;
    use agda_syntax::scope::base::AllowAmbiguousNames;
    // The metaprogram runs after its expression was checked, so under
    // `localScope` the scope is the declaration's again: a slim annotation in
    // a batch run, had whole on demand.
    let Some(scope) = tc.st.whole_scope() else {
        return Err(TCErr::NotImplemented(
            "formatErrorParts with no scope installed (prettyTCM needs getScope)",
        ));
    };
    // `prettyTCM` of a name, `C.Ident <$> lookupQName AmbiguousConProjs x`:
    // the first inverse-scope spelling a local does not shadow.
    let print_name = |tc: &mut Tc<'_>, q: QNameId| -> TCM<String> {
        let x = tc.st.terms.qname(q).clone();
        let ys = scope.inverse_scope_lookup_name_(AllowAmbiguousNames::AmbiguousConProjs, &x);
        // Only the first spelling is looked at: every arm returns.
        if let Some(y) = ys.into_iter().next() {
            match &y {
                agda_syntax::concrete::QName::Qual(..) => {
                    return Ok(agda_syntax::common::pretty::render(&y.pretty()))
                }
                agda_syntax::concrete::QName::QName(c) => {
                    // `lookupNameInScope y` against the locals of `getScope`.
                    // Which scope is current when the metaprogram runs is not
                    // reproduced exactly: `scripts/format-error-parts-oracle`'s
                    // `RejFmtShadowed` has agda print a name bare that a
                    // `let` of the unquote expression shadows.  So a spelling
                    // any local shares is refused, either way.
                    if scope.locals.iter().any(|(l, _)| l == c) {
                        return Err(TCErr::NotImplemented(
                            "formatErrorParts of a name a local variable may shadow \
                             (which scope getScope returns at evaluation is not reproduced)",
                        ));
                    }
                    return Ok(agda_syntax::common::pretty::render(&y.pretty()));
                }
            }
        }
        Err(TCErr::NotImplemented(
            "formatErrorParts of a name with no concrete name in scope \
             (lookupQName's out-of-scope spelling)",
        ))
    };
    // `splitLines`, then each line's texts.
    let mut lines: Vec<String> = Vec::new();
    let mut cur: Option<String> = None;
    for p in parts {
        let piece = match p {
            u::ErrorPart::Str(s) => {
                // `break (== '\n') s`: every newline ends a line.
                let mut segs = s.split('\n');
                let first = segs.next().unwrap_or("");
                cur.get_or_insert_with(String::new).push_str(first);
                for seg in segs {
                    lines.push(cur.take().unwrap_or_default());
                    cur = Some(seg.to_owned());
                }
                continue;
            }
            u::ErrorPart::Name(q) => print_name(tc, q)?,
            u::ErrorPart::Patt => {
                return Err(TCErr::NotImplemented("formatErrorParts of a pattern (prettyTCM A.Pattern)"))
            }
            u::ErrorPart::Term(t) => {
                let q = match &t {
                    RTerm::Def(q, es) | RTerm::Con(q, es) if es.is_empty() => *q,
                    _ => {
                        return Err(TCErr::NotImplemented(
                            "formatErrorParts of a term that is not a bare name \
                             (prettyTCM's layout depends on the page width)",
                        ))
                    }
                };
                if crate::opacity::visible_defn(tc.st, &tc.env, q).is_none() {
                    return Err(TCErr::NotImplemented(
                        "formatErrorParts of a name not in the signature (mkDef's getConstInfo)",
                    ));
                }
                let e = to_abstract(tc, &t)?;
                let dot = match &e {
                    a::Expr::Def_(_) | a::Expr::Macro(_) => false,
                    a::Expr::Proj(p) => p.origin != common::ProjOrigin::ProjPrefix,
                    a::Expr::Con(_) => {
                        // `tryToRecoverPatternSyn`: a nullary pattern synonym
                        // whose right-hand side is this constructor would be
                        // printed instead.
                        let foldable = tc.st.pattern_syns.values().any(|d| match &d.pattern {
                            a::Pattern::ConP(cp) => {
                                cp.args.is_empty()
                                    && cp.name.get_ambiguous().iter().any(|c| *c == *tc.st.terms.qname(q))
                            }
                            _ => false,
                        });
                        if foldable {
                            return Err(TCErr::NotImplemented(
                                "formatErrorParts of a constructor a pattern synonym could fold \
                                 (tryToRecoverPatternSyn)",
                            ));
                        }
                        false
                    }
                    _ => {
                        return Err(TCErr::NotImplemented(
                            "formatErrorParts of a term that is not a bare name",
                        ))
                    }
                };
                let s = print_name(tc, q)?;
                if dot {
                    format!(".{s}")
                } else {
                    s
                }
            }
        };
        cur.get_or_insert_with(String::new).push_str(&piece);
    }
    if let Some(c) = cur {
        lines.push(c);
    }
    Ok(lines.join("\n"))
}

/// `tcFreshName`: `quoteName . qualify m <$> freshName_ s`.
fn tc_fresh_name(tc: &mut Tc<'_>, s: &str) -> TCM<TermId> {
    use agda_syntax::abstract_syntax::name::{MkName, QName};
    // `whenM (viewTC eCurrentlyElaborating) $ typeError $ NotSupported
    // "declaring new names from an edit-time macro"`: refused, as that
    // error is not rendered here.
    if tc.env.flags.currently_elaborating() {
        return Err(TCErr::NotImplemented(
            "freshName from an edit-time macro (upstream's NotSupported error is not rendered)",
        ));
    }
    let Some(m) = tc.env.cold.current_module else {
        return Err(TCErr::NotImplemented("freshName outside a module"));
    };
    let mname = tc.st.side.module(m).clone();
    let n = s.mk_name(
        agda_syntax::position::Range::None,
        agda_syntax::common::NameId::EMPTY,
    );
    let n = tc.st.fresh_name_like(&n);
    let q = QName::new(mname, n);
    let qid = tc.st.terms.intern_qname(q);
    Ok(QuotingKit::quote_name(tc, qid))
}

/// `tcGetContext` (`Unquote.hs:866`).
fn tc_get_context(tc: &mut Tc<'_>, st: &UnquoteState) -> TCM<TermId> {
    let kit = kit(tc, st)?;
    let sigma = crate::primitive::build::get_sigma_kit(tc)?
        .ok_or_else(|| u::unquote_error("getContext with no SIGMA bound"))?;
    let entries = tc.env.context.entries_inner_first();
    // `as <- etaContract =<< process as`.
    let mut processed: Vec<(agda_utils::Symbol, crate::syntax_internal::DomId)> =
        Vec::with_capacity(entries.len());
    for e in entries {
        let dm = *tc.st.terms.dom(e.dom);
        let value = process(tc, st, dm.value)?;
        let value = super::eta::eta_contract(tc, value)?;
        let dom = tc.st.terms.alloc_dom(
            Tier::Scratch,
            crate::syntax_internal::Dom { value, ..dm },
        );
        processed.push((e.name, dom));
    }
    if st.reconstructed {
        // `as <- recons (reverse as)` (`Unquote.hs:872`): outermost first,
        // each type reconstructed under the *reconstructed* entries before
        // it, added on top of the current context (an entry only mentions
        // the ones before it, so the re-added copies are exactly what its
        // indices point at).  The result stays outermost first: under
        // `withReconstructed true` agda's `getContext` list is in the
        // opposite order to the plain one.
        processed.reverse();
        let mut done = crate::syntax_internal::Tele::empty();
        for (name, dom) in processed.iter_mut() {
            let dm = *tc.st.terms.dom(*dom);
            let Some(sort) = dm.sort else {
                return Err(TCErr::NotImplemented(
                    "getContext under withReconstructed: a context entry with no sort",
                ));
            };
            let t = Type { sort, term: dm.value };
            let t = tc.add_context_tele(&done, |tc| recons_ty(tc, t))?;
            *dom = tc.st.terms.alloc_dom(
                Tier::Scratch,
                crate::syntax_internal::Dom { value: t.term, ..dm },
            );
            done.extend(*name, *dom);
        }
    }
    let mut items = Vec::with_capacity(processed.len());
    for (ename, dom) in processed {
        let name = QuotingKit::quote_binder_name(tc, ename)?;
        let qd = kit.quote_dom(tc, dom)?;
        // `apply2 (Con (sigmaCon sigKit) ConOSystem []) name dom`.
        let con = tc.st.terms.con(
            Tier::Scratch,
            sigma.con,
            common::ConOrigin::ConOSystem,
            &[],
        );
        let info = tc.st.terms.intern_arg_info(common::default_arg_info());
        let pair = crate::substitute::apply_elims(
            &mut tc.st.terms,
            Tier::Scratch,
            con,
            &[Elim::Apply(info, name), Elim::Apply(info, qd)],
        );
        items.push(pair);
    }
    Ok(kit.list(tc, items))
}

/// `parsePosString exprWhereParser` and `concreteToAbstract_`
/// (`Unquote.hs:812-814`): parse `s` as an expression and scope check it in
/// the current scope, `getScope`.
///
/// The current scope is the one the last `ScopedExpr`/`ScopedDecl` the
/// checker entered installed.  A batch run records slim annotations, so the
/// whole scope is had on demand (`TCState::whole_scope`: the driver scope
/// checks the module once more, the first time anything asks), and a run
/// that checks no string pays nothing.  `extendContext`/`inContext` add
/// their names to its locals (`TCState::macro_locals`, [`extend_cxt`]).
/// Refused where the scope cannot be had whole: an imported module's
/// annotation.
///
/// # Deviations from the Haskell original
///
/// * A parse error and a scope error are refusals here; upstream raises them
///   as type errors, which a `catchTC` around the call can see.
/// * The scope checker's state beyond the scope itself is fresh: no pattern
///   synonyms and no `sort_names`, and an `import` in the string resolves
///   nothing.  A string that needs one of them fails to scope check, and is
///   refused.
/// * The names the scope check binds are minted in the type checker's name
///   space with even counters (`TCState::string_scope_supply`), disjoint
///   from the module's own scope-checker names and from the type checker's
///   odd ones.
fn scope_check_string(tc: &mut Tc<'_>, s: &str) -> TCM<agda_syntax::abstract_syntax::Expr> {
    // The driver's instance of the parser: see
    // `agda_syntax::parser::grammar::parse_string_expr_where`.
    let ew = match agda_syntax::parser::grammar::parse_string_expr_where(s) {
        Some(Some(ew)) => ew,
        Some(None) => {
            return Err(TCErr::NotImplemented(
                "checkFromStringTC of a string that does not parse (the parse error is not rendered)",
            ))
        }
        None => {
            return Err(TCErr::NotImplemented(
                "checkFromStringTC with no expression parser installed by the driver",
            ))
        }
    };
    let Some(scope) = tc.st.whole_scope() else {
        return Err(TCErr::NotImplemented(
            "checkFromStringTC where the current scope cannot be had whole (an imported \
             module's annotation; concreteToAbstract_ needs getScope)",
        ));
    };
    let mut scope = (*scope).clone();
    // `extendCxt`'s `locallyScope scopeLocals (… :)`, innermost first.
    for l in tc.st.macro_locals.iter() {
        scope.locals.insert(0, l.clone());
    }
    let space = tc.st.tc_name_space;
    let supply = match tc.st.string_scope_supply.take() {
        Some(sup) if sup.module_hash() == space => sup,
        _ => agda_syntax::abstract_syntax::name::NameIdSupply::new(space),
    };
    let mut no_imports = agda_syntax::scope::monad::NoImports;
    let mut sm = agda_syntax::scope::monad::ScopeM::new(&mut no_imports);
    sm.scope = scope;
    sm.supply = supply;
    let o = tc.st.pragma_options();
    sm.options.rewriting = o.rewriting;
    sm.options.safe_mode = o.safe;
    let r = agda_syntax::translation::concrete_to_abstract::to_abstract_expr(&mut sm, ew.expr);
    let clean = sm.warnings.is_empty() && sm.interaction_points.is_empty();
    tc.st.string_scope_supply = Some(sm.supply.clone());
    match r {
        Ok(e) if clean => Ok(e),
        Ok(_) => Err(TCErr::NotImplemented(
            "checkFromStringTC of a string whose scope check warned or made an interaction point",
        )),
        Err(_) => Err(TCErr::NotImplemented(
            "checkFromStringTC of a string that does not scope check (the scope error is not rendered)",
        )),
    }
}

/// `extendCxt s a m`: decode, check the type, bind a fresh name, run.
fn extend_cxt<R>(
    tc: &mut Tc<'_>,
    s: &str,
    a: &super::reflected::RArg<RTerm>,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    use agda_syntax::abstract_syntax::name::MkName;
    let ae = to_abstract(tc, &a.x)?;
    let ty = crate::rules::modality::work_on_types(tc, |tc| {
        reduce_all_defs(tc, |tc| crate::rules::term::is_type_(tc, &ae))
    })?;
    // `withFreshName noRange s`.
    let n = s.mk_name(
        agda_syntax::position::Range::None,
        agda_syntax::common::NameId::EMPTY,
    );
    let n = tc.st.fresh_name_like(&n);
    let info = tc.st.terms.intern_arg_info(a.info.clone());
    let dom = tc.st.terms.alloc_dom(
        Tier::Scratch,
        crate::syntax_internal::Dom {
            info,
            name: crate::syntax_internal::NamedNameId::NONE,
            is_finite: false,
            tactic: None,
            sort: Some(ty.sort),
            value: ty.term,
        },
    );
    let entry = crate::monad::context::CxEntry {
        name: agda_utils::intern(s),
        dom,
    };
    let modality = a.info.modality.clone();
    let pos = tc.env.context.len() as u32;
    let vars = Some(VarStack::push_at(
        &tc.env.vars,
        VarEntry::Bound {
            name: Some(n.id),
            modality,
        },
        pos,
    ));
    // `locallyScope scopeLocals ((simpleName (T.unpack s') , LocalVar s
    // MacroBound []) :)` (`Unquote.hs:896`): the name is in scope for a
    // string `checkFromStringTC` scope checks inside.  Kept beside the scope
    // (`TCState::macro_locals`) and added to it when a string is checked,
    // so that binding a name costs nothing where none is.
    let depth = tc.st.macro_locals.len();
    tc.st.macro_locals.push((
        agda_syntax::concrete::name::simple_name(s),
        agda_syntax::scope::base::LocalVar::new(
            n.clone(),
            agda_syntax::scope::base::BindingSource::MacroBound,
        ),
    ));
    let r = tc.add_context(entry, |tc| tc.scoped(|e| e.vars = vars, k));
    tc.st.macro_locals.truncate(depth);
    r
}

/// `tcExtendContext`.
fn tc_extend_context(
    tc: &mut Tc<'_>,
    st: &mut UnquoteState,
    s: TermId,
    a: TermId,
    m: TermId,
    d: u32,
) -> TCM<TermId> {
    let s = u::un_string(tc, s)?;
    let a = u::un_arg(tc, a, D(d), u::un_term)?;
    let v = extend_cxt(tc, &s, &a, |tc| {
        let m1 = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, m);
        let v = eval_tcm(tc, st, m1, d + 1)?;
        // 2024-04-20: free variable analysis only on normal forms (#7227).
        let v = crate::reduce::normalise(tc, v)?;
        if crate::free::free_in(&mut tc.st.terms, 0, &v) {
            // `throwError . EscapingVariable =<< buildClosure v` (`Unquote.hs:911`).
            return Err(u::throw(tc, crate::monad::base::UnquoteError::EscapingVariable));
        }
        Ok(v)
    })?;
    // `fmap (strengthen impossible)`.
    let rho = crate::substitute::strengthen_s(&mut tc.st.terms, 1, crate::substitute::id_s());
    Ok(crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, v))
}

/// `inOriginalContext`.
fn in_original_context<R>(
    tc: &mut Tc<'_>,
    o: crate::monad::base::TCEnv,
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    tc.scoped(
        |e| {
            e.context = o.context;
            e.vars = o.vars;
            e.current_checkpoint = o.current_checkpoint;
            e.let_bindings = o.let_bindings;
        },
        k,
    )
}

/// `tcInContext`.
fn tc_in_context(
    tc: &mut Tc<'_>,
    st: &mut UnquoteState,
    c: TermId,
    m: TermId,
    d: u32,
) -> TCM<TermId> {
    // `c <- unquote c :: [(Text, Arg R.Type)]`, innermost first.
    let tel = u::un_list(tc, c, D(d), |tc, t, d| {
        let (s, a) = u::un_pair(tc, t)?;
        let s = u::un_string(tc, s)?;
        let a = u::un_arg(tc, a, d, u::un_term)?;
        Ok((s, a))
    })?;
    // Outermost first, for the nesting `go` builds.
    let outer_first: Vec<_> = tel.into_iter().rev().collect();
    let o = st.original.clone();
    tc.scoped(
        |e| {
            e.context = o.context;
            e.vars = o.vars;
            e.current_checkpoint = o.current_checkpoint;
            e.let_bindings = o.let_bindings;
        },
        |tc| go_in_context(tc, st, &outer_first, m, d),
    )
}

fn go_in_context(
    tc: &mut Tc<'_>,
    st: &mut UnquoteState,
    tel: &[(String, super::reflected::RArg<RTerm>)],
    m: TermId,
    d: u32,
) -> TCM<TermId> {
    match tel.split_first() {
        None => eval_tcm(tc, st, m, d + 1),
        Some(((s, a), rest)) => {
            super::depth_check(tc, d, "inContext")?;
            extend_cxt(tc, s, a, |tc| go_in_context(tc, st, rest, m, d + 1))
        }
    }
}

/// `tcCatchError`; see the module header for which errors are caught.
fn tc_catch_error(
    tc: &mut Tc<'_>,
    st: &mut UnquoteState,
    m: TermId,
    h: TermId,
    d: u32,
) -> TCM<TermId> {
    let mark = tc.st.undo_mark();
    let saved = (st.dirty, st.declared.len());
    let nc_failed = st.no_constraints_failed;
    match eval_tcm(tc, st, m, d + 1) {
        Ok(v) => {
            tc.st.commit(mark);
            Ok(v)
        }
        // `m1 `catchError` \ _ -> m2` (`Unquote.hs:687`), with TCM's
        // `catchError` resetting the state.  Caught: a type error agda raises
        // too, i.e. one whose constructor `crate::error_names` vets (the same
        // table that decides exit 42 at the top level).  Not caught: this
        // port's catch-all `GenericError`s and every unvetted constructor,
        // and every non-`TypeError` (a `NotImplemented` refusal above all):
        // handing one of those to `h` would turn an over-rejection into a
        // change of control flow.
        //
        // Also caught: the `UnsolvedConstraints` of the `noConstraints`
        // primitive (upstream's `NonFatalErrors` from `noConstraints'`,
        // `Constraints.hs:182`), when one was raised inside `m`.  The same
        // constructor from anywhere else is this port's per-declaration
        // report, which agda does not raise there.
        Err(TCErr::TypeError(e))
            if crate::error_names::type_error_name(&e.kind).is_some()
                || (matches!(e.kind, TypeError::UnsolvedConstraints(_))
                    && st.no_constraints_failed > nc_failed) =>
        {
            tc.st.rollback(mark);
            st.dirty = saved.0;
            st.declared.truncate(saved.1);
            eval_tcm(tc, st, h, d + 1)
        }
        Err(TCErr::TypeError(_)) => {
            tc.st.rollback_keeping_error_warnings(mark);
            Err(TCErr::NotImplemented(
                "a type error inside catchTC that agda-tc reports under no vetted upstream \
                 name (catching it would turn an over-rejection into a change of control flow)",
            ))
        }
        Err(e) => {
            tc.st.rollback_keeping_error_warnings(mark);
            Err(e)
        }
    }
}

/// `tcRunSpeculative`.
fn tc_run_speculative(
    tc: &mut Tc<'_>,
    st: &mut UnquoteState,
    mu: TermId,
    d: u32,
) -> TCM<TermId> {
    let mark = tc.st.undo_mark();
    let saved = (st.dirty, st.declared.len());
    let r = (|| -> TCM<(TermId, bool)> {
        let v = eval_tcm(tc, st, mu, d + 1)?;
        let v = crate::reduce::reduce(tc, v)?;
        // `Con _ _ [Apply x, Apply b]`.
        let parts = match tc.st.terms.view(v) {
            Term::Con(..) => {
                let es = tc.st.terms.spine(v).to_vec();
                match es.as_slice() {
                    [Elim::Apply(_, x), Elim::Apply(_, b)] => Some((*x, *b)),
                    _ => None,
                }
            }
            _ => None,
        };
        let Some((x, b)) = parts else {
            // ```haskell
            // _ -> liftTCM $ typeError . UserError =<< "Should be a pair: " <+> prettyTCM u
            // ```
            // (`Unquote.hs:1137`).  Named only for a result no further
            // reduction could turn into a pair: a constructor of another
            // arity, a variable, a binder or a literal.  A stuck definition
            // or meta may be this port's reduction stopping short, and stays
            // a refusal.
            let definite = matches!(
                tc.st.terms.view(v),
                Term::Con(..) | Term::Var(..) | Term::Lam(..) | Term::Lit(..) | Term::Pi(..)
            );
            if definite {
                return crate::rules::type_error(
                    tc,
                    TypeError::UserError("Should be a pair: <term>".into()),
                );
            }
            return Err(TCErr::NotImplemented(
                "runSpeculative on a result that is not a pair and is headed by a \
                 definition or a meta (upstream's UserError)",
            ));
        };
        let keep = u::un_bool(tc, b)?;
        Ok((x, keep))
    })();
    match r {
        Ok((x, true)) => {
            tc.st.commit(mark);
            Ok(x)
        }
        Ok((x, false)) => {
            tc.st.rollback(mark);
            st.dirty = saved.0;
            st.declared.truncate(saved.1);
            Ok(x)
        }
        Err(e) => {
            tc.st.rollback_keeping_error_warnings(mark);
            Err(e)
        }
    }
}

/// `tcDeclareDef_ (Arg i x) a doc defn` (`Unquote.hs:994-1010`), for
///
/// ```haskell
/// tcDeclareDef arg a = tcDeclareDef_ arg a "" =<< emptyFunction
/// tcDeclarePostulate arg@(Arg i x) a = do
///   clo <- commandLineOptions
///   when (Lens.getSafeMode clo) $ liftTCM $ warning $ SafeFlagPostulate x
///   tcDeclareDef_ arg a "Postulate" defaultAxiom
/// ```
///
/// `kind` is `FunName` (`emptyFunction`) or `AxiomName` (`defaultAxiom`).
fn tc_declare_def_(
    tc: &mut Tc<'_>,
    st: &mut UnquoteState,
    x: TermId,
    a: TermId,
    d: D,
    kind: agda_syntax::abstract_syntax::name::KindOfName,
) -> TCM<TermId> {
    if !st.may_declare {
        return Err(TCErr::NotImplemented(
            "declareDef from a tactic under variables past the module parameters and outside unquoteM's fresh section (inFreshModuleIfFreeParams)",
        ));
    }
    let arg = u::un_arg(tc, x, d, |tc, t, _| u::un_qname(tc, t))?;
    let a = u::un_term(tc, a, d)?;
    // `when (Lens.getSafeMode clo) $ liftTCM $ warning $ SafeFlagPostulate x`
    // (`Unquote.hs:1018`).  The warning is recorded and the postulate is
    // declared; the driver rejects the module for it
    // (`monad::state::NON_FATAL_ERROR_WARNINGS`).  It is not a type error:
    // a `catchTC` around the `declarePostulate` does not see it.
    if kind == agda_syntax::abstract_syntax::name::KindOfName::AxiomName
        && tc.st.pragma_options().safe
    {
        let range = tc.closure_range();
        let message = format!(
            "Cannot postulate {} with safe flag",
            tc.st.terms.qname(arg.x).name
        );
        tc.st.warn(crate::monad::state::TCWarning {
            context: None,
            name: "SafeFlagPostulate",
            deferred: false,
            range,
            message: message.into(),
            terms: crate::monad::state::PrintedTerms::No,
        });
    }
    let o = st.original.clone();
    in_original_context(tc, o, |tc| {
        // `setDirty`.
        st.dirty = true;
        // `when (hidden i) $ unquoteError $ CannotDeclareHiddenFunction x`.
        if common::not_visible(&arg.info.hiding)
            && matches!(arg.info.hiding, common::Hiding::Hidden)
        {
            // `unquoteError` is `typeError . UnquoteFailed`: a `TypeError`,
            // which a `catchTC` around the `declareDef` catches.
            return crate::rules::type_error(
                tc,
                crate::monad::base::TypeError::UnquoteFailed(
                    crate::monad::base::UnquoteError::CannotDeclareHiddenFunction,
                ),
            );
        }
        st.declared.push(arg.x);
        let ae = to_abstract(tc, &a)?;
        let ty = reduce_all_defs(tc, |tc| crate::rules::term::is_type_(tc, &ae))?;
        // ```haskell
        // getConstInfo' x >>= \case
        //   Left _    -> pure ()
        //   Right def -> typeError $ ClashingDefinition (qnameToConcrete x) (ClashingQName $ defName def) Nothing
        // ```
        // (`Unquote.hs:1005-1007`).  A `TypeError`, so a `catchTC` around the
        // `declare` catches it.  A definition `getConstInfo'` answers `Left`
        // for (`SigAbstract`: abstract, seen from outside) is the arm where
        // upstream goes on to `addConstant'` over it; that is refused rather
        // than guessed.
        if let Some(i) = tc.st.def_id(arg.x) {
            if crate::opacity::visible_def(tc.st, &tc.env, i).is_none() {
                return Err(TCErr::NotImplemented(
                    "declareDef of a name already defined but not visible here \
                     (getConstInfo' answers Left SigAbstract, Unquote.hs:1006)",
                ));
            }
            return crate::rules::type_error(tc, crate::monad::base::TypeError::ClashingDefinition(arg.x));
        }
        let q = tc.st.terms.qname(arg.x).clone();
        crate::rules::decl::add_constant(
            tc,
            &q,
            ty,
            arg.info.modality.clone(),
            kind,
            0,
            // `emptyFunction`: `ConcreteDef`, `TransparentDef`.
            crate::rules::decl::DefAbstraction::CONCRETE,
        )?;
        // `when (isInstance i) $ addTypedInstance empty x a` (`Unquote.hs:1009`).
        if matches!(arg.info.hiding, common::Hiding::Instance(_)) {
            let Some(di) = tc.st.def_id(arg.x) else {
                return crate::monad::base::impossible();
            };
            let range = tc.st.side.intern_range(agda_syntax::position::HasRange::range(&q));
            crate::instance_arguments::add_typed_instance(
                tc,
                arg.x,
                di,
                ty,
                &common::Access::PublicAccess,
                range,
            )?;
        }
        unit(tc)
    })
}

/// `inFreshModuleIfFreeParams` (`Monad/Signature.hs:1480`), the branch this
/// port takes:
///
/// ```haskell
/// inFreshModuleIfFreeParams k = do
///   msub <- getModuleParameterSub =<< currentModule
///   if isNothing msub || msub == Just IdS then k else do
///     m' <- qualifyM m . mnameFromList1 . singleton <$> freshName_ "_"
///     addSection m'
///     withCurrentModule m' k
/// ```
///
/// `true` when the context is exactly the current module's parameters, so a
/// macro or tactic runs in the current module (`k`) and its `declareDef` /
/// `defineFun` go where an `unquoteDecl`'s do.  Otherwise `unquoteM` runs
/// it in a fresh section ([`in_fresh_module_if_free_params`]); the other
/// entry points have none, and `false` keeps `declareDef` / `defineFun`
/// refused there, since declaring into the current module would leave the
/// extra variables dangling in the new definition.
///
/// Checked two ways, both required: the substitution from the module's
/// checkpoint to here is `IdS` (`getModuleParameterSub`), and the context
/// is exactly as long as the section telescope.  Without a section
/// (upstream's `Nothing`) the context must be empty.
fn module_parameter_sub_is_id(tc: &mut Tc<'_>) -> bool {
    let Some(m) = tc.env.cold.current_module else {
        return false;
    };
    let n = tc.env.context.len() as usize;
    let Some(cp) = tc.st.get_section(m).map(|s| s.checkpoint) else {
        return n == 0;
    };
    if n != tc.st.section_size(m) {
        return false;
    }
    if cp == tc.env.current_checkpoint {
        return true;
    }
    match tc.checkpoint_substitution_opt(cp) {
        Some(sub) => matches!(tc.st.terms.subst(sub), crate::syntax_internal::Subst::IdS),
        None => false,
    }
}

/// `runUnquoteM`'s final `mapM_ isDefined decls`.
pub fn check_defined(tc: &mut Tc<'_>, xs: &[QNameId]) -> TCM<()> {
    for &x in xs {
        let empty = match tc.st.def_id(x).and_then(|d| tc.st.definition(d)).map(|d| &d.the_def) {
            Some(crate::monad::state::Defn::Function(fd)) => Some(fd.clauses.is_empty()),
            Some(_) => Some(false),
            None => None,
        };
        match empty {
            // `when (null cl) $ unquoteError $ MissingDefinition x`
            // (`Unquote.hs:122-123`).
            Some(true) => {
                return crate::rules::type_error(
                    tc,
                    TypeError::UnquoteFailed(crate::monad::base::UnquoteError::MissingDefinition(x)),
                );
            }
            Some(false) => {}
            // `getConstInfo x` on a name with no definition: not reachable
            // upstream (`tcDeclareDef_` added it).
            None => {
                return Err(u::unquote_error(
                    "a declared name with no definition in the signature (runUnquoteM isDefined)",
                ));
            }
        }
    }
    Ok(())
}

/// `unquoteTCM m hole = do qhole <- quoteTerm hole; evalTCM (m `apply` [defaultArg qhole])`,
/// run as `runUnquoteM`.
///
/// `unquoteTactic tac hole goal` (`Rules/Term.hs:1707`):
///
/// ```haskell
/// ok <- runUnquoteM $ unquoteTCM tac hole
/// case ok of
///   Left (BlockedOnMeta oldState blocker) -> do
///     putTC oldState
///     let stripFreshMeta x = maybe neverUnblock (const $ unblockOnMeta x) <$> lookupLocalMeta' x
///     blocker' <- onBlockingMetasM stripFreshMeta blocker
///     ...
///     addConstraint blocker' (UnquoteTactic tac hole goal)
///   Left err -> typeError $ UnquoteFailed err
///   Right _ -> return ()
/// ```
///
/// `oldState` is the state `runUnquoteM` started in, moved forward by every
/// `commitTC`. A block after a `commitTC` is refused, so the state to restore
/// is always the starting one, an undo mark here. `stripFreshMeta` turns a
/// blocking meta the computation itself created (gone after `putTC`) into
/// `neverUnblock`; such a blocker is refused rather than rebuilt.
pub fn unquote_tactic(tc: &mut Tc<'_>, tac: TermId, hole: TermId, goal: Type) -> TCM<()> {
    // `ifM (useTC stConsideringInstance) (addConstraint neverUnblock
    // (UnquoteTactic tac hole goal))` (`Rules/Term.hs:1709`).  Every entry
    // point goes through here, including a woken `UnquoteTactic` constraint
    // (`solveConstraint_`), so a tactic is never run inside an instance
    // candidate check whose state may be rolled back.  The parked constraint
    // is woken only by `wakeupInstanceConstraints` (`is_instance_constraint`)
    // once the search has committed to a candidate; a losing candidate's
    // rollback discards it with the rest of its state.
    if tc.st.flag(crate::monad::state::StateFlag::ConsideringInstance) {
        let c = crate::monad::state::Constraint::UnquoteTactic {
            tac: tc.st.terms.promote(tac),
            hole: tc.st.terms.promote(hole),
            goal: tc.st.terms.promote_ty(goal),
            vars: crate::monad::state::SavedVars(tc.env.vars.clone()),
            scope: tc.st.saved_scope(),
            cold: crate::monad::state::SavedCold(tc.env.cold.clone()),
        };
        return crate::constraints::add_constraint(
            tc,
            crate::syntax_internal::Blocker::never(),
            c,
        );
    }
    let mark = tc.st.undo_mark();
    let metas_before = tc.st.meta_count();
    tc.st.unquote_blocked = None;
    tc.st.unquote_failed = None;
    let may_declare = module_parameter_sub_is_id(tc);
    let mut st = UnquoteState::new(tc, may_declare);
    let r = (|| -> TCM<()> {
        let qhole = super::quote::quote_term(tc, hole)?;
        let m = u::apply1(tc, tac, qhole);
        in_unquote_problem(tc, |tc| eval_tcm(tc, &mut st, m, 0))?;
        check_defined(tc, &st.declared)
    })();
    let blocked = match &r {
        Err(TCErr::NotImplemented(msg)) if *msg == u::UNQUOTE_BLOCKED => tc.st.unquote_blocked.take(),
        _ => None,
    };
    tc.st.unquote_blocked = None;
    let Some(blocker) = blocked else {
        match r {
            Ok(()) => tc.st.commit(mark),
            Err(_) => tc.st.rollback_keeping_error_warnings(mark),
        }
        // `Left err -> typeError $ UnquoteFailed err`.
        return u::at_run_boundary(tc, r);
    };
    // `putTC oldState`.
    tc.st.rollback(mark);
    if st.committed {
        return Err(TCErr::NotImplemented(
            "a tactic that blocked on a meta after commitTC (upstream restores the \
             committed state, which this port does not snapshot)",
        ));
    }
    // `blocker' <- onBlockingMetasM stripFreshMeta blocker`: a meta the
    // computation created is gone after `putTC oldState`
    // (`lookupLocalMeta'` is `Nothing`), so it can never unblock.
    let blocker = blocker.on_blocking_metas(&mut |m| {
        if (m.id as usize) >= metas_before {
            crate::syntax_internal::Blocker::never()
        } else {
            crate::syntax_internal::Blocker::UnblockOnMeta(m)
        }
    });
    // ```haskell
    // r <- case Set.toList $ allBlockingMetas blocker' of
    //       x : _ -> getRange <$> lookupLocalMeta' x
    //       []    -> return noRange
    // setCurrentRange r $ addConstraint blocker' (UnquoteTactic tac hole goal)
    // ```
    // The constraint, and an error its rerun raises, is at the range of the
    // (least) meta it waits for.
    let mut ms = Vec::new();
    blocker.blocking_metas(&mut ms);
    let r = match ms.into_iter().min_by_key(|m| m.id) {
        Some(x) => tc.call_range_of(tc.st.meta(x).info.range),
        None => crate::monad::base::CallRange::Inherit,
    };
    let c = crate::monad::state::Constraint::UnquoteTactic {
        tac: tc.st.terms.promote(tac),
        hole: tc.st.terms.promote(hole),
        goal: tc.st.terms.promote_ty(goal),
        vars: crate::monad::state::SavedVars(tc.env.vars.clone()),
        scope: tc.st.saved_scope(),
        cold: crate::monad::state::SavedCold(tc.env.cold.clone()),
    };
    tc.trace_range(r, |tc| crate::constraints::add_constraint(tc, blocker, c))
}

/// `unquoteM tacA hole holeType`.
pub fn unquote_m(
    tc: &mut Tc<'_>,
    tac_a: &agda_syntax::abstract_syntax::Expr,
    hole: TermId,
    hole_type: Type,
) -> TCM<()> {
    // `el primAgdaTerm --> el (primAgdaTCM <#> primLevelZero <@> primUnit)`.
    let ty = term_to_tc_unit(tc)?;
    let tac = crate::rules::modality::apply_quantity_to_judgement(
        tc,
        &common::Quantity::Quantity0(common::Q0Origin::Q0Inferred),
        |tc| crate::rules::term::check_expr(tc, tac_a, ty),
    )?;
    in_fresh_module_if_free_params(tc, |tc| unquote_tactic(tc, tac, hole, hole_type))
}

/// `inFreshModuleIfFreeParams` (`Monad/Signature.hs:1480`):
///
/// ```haskell
/// inFreshModuleIfFreeParams k = do
///   msub <- getModuleParameterSub =<< currentModule
///   if isNothing msub || msub == Just IdS then k else do
///     m  <- currentModule
///     m' <- qualifyM m . mnameFromList1 . singleton <$> freshName_ ("_" :: String)
///     addSection m'
///     withCurrentModule m' k
/// ```
///
/// `addSection m'` makes the *whole* current context the parameters of `m'`,
/// so a name declared there (`freshName` qualifies by the current module) is
/// abstracted over that context by `addConstant`, and every use of it inside
/// the context re-applies it through `freeVarsToApply`.  A woken
/// `UnquoteTactic` re-runs in `m'`: its saved environment carries it.
pub(crate) fn in_fresh_module_if_free_params<R>(
    tc: &mut Tc<'_>,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let Some(m) = tc.env.cold.current_module else {
        return k(tc);
    };
    // `isNothing msub`: no section for the current module.
    if tc.st.get_section(m).is_none() || module_parameter_sub_is_id(tc) {
        return k(tc);
    }
    use agda_syntax::abstract_syntax::name::{MkName, ModuleName};
    let n = "_".mk_name(agda_syntax::position::Range::None, common::NameId::EMPTY);
    let n = tc.st.fresh_name_like(&n);
    let m2 = tc
        .st
        .side
        .module(m)
        .clone()
        .qualify_m(ModuleName::from_list(vec![n]));
    let m2 = tc.st.side.intern_module(m2);
    crate::rules::decl::add_section_id(tc, m2)?;
    tc.scoped(|e| Rc::make_mut(&mut e.cold).current_module = Some(m2), k)
}

/// `Term → TC ⊤`.
pub(crate) fn term_to_tc_unit(tc: &mut Tc<'_>) -> TCM<Type> {
    let set0 = {
        let l0 = tc.st.terms.closed_level(Tier::Scratch, 0);
        tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, l0)
    };
    let term_t = get_builtin_(tc.st, B::BuiltinAgdaTerm)?;
    let tcm = get_builtin_(tc.st, B::BuiltinAgdaTCM)?;
    let lzero = get_builtin_(tc.st, B::BuiltinLevelZero)?;
    let unit_t = get_builtin_(tc.st, B::BuiltinUnit)?;
    let mut hinfo = common::default_arg_info();
    hinfo.hiding = common::Hiding::Hidden;
    let hinfo = tc.st.terms.intern_arg_info(hinfo);
    let vinfo = tc.st.terms.intern_arg_info(common::default_arg_info());
    let tc_unit = crate::substitute::apply_elims(
        &mut tc.st.terms,
        Tier::Scratch,
        tcm,
        &[Elim::Apply(hinfo, lzero), Elim::Apply(vinfo, unit_t)],
    );
    let dom = tc.st.terms.alloc_dom(
        Tier::Scratch,
        crate::syntax_internal::Dom {
            info: vinfo,
            name: crate::syntax_internal::NamedNameId::NONE,
            is_finite: false,
            tactic: None,
            sort: Some(set0),
            value: term_t,
        },
    );
    let s = crate::conversion::sorts::fun_sort_of(tc, Tier::Scratch, set0, set0)
        .unwrap_or_else(|_| tc.st.terms.fun_sort(Tier::Scratch, set0, set0));
    let term = tc.st.terms.pi(
        Tier::Scratch,
        dom,
        crate::syntax_internal::Abs::no_abs(
            agda_utils::intern("_"),
            Type {
                sort: set0,
                term: tc_unit,
            },
        ),
    );
    Ok(Type { sort: s, term })
}
