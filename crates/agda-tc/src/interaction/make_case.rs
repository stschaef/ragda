//! Mirrors `Agda.Interaction.MakeCase`: `Cmd_make_case`, splitting the
//! clause an interaction point is in on the variables the user names, and
//! printing the resulting clauses (`InteractionTop`'s `Cmd_make_case` arm:
//! `prettyAUnqualify` in the module's context and the hole's scope).
//!
//! # What is ported
//!
//! `makeCase` for a clause of an ordinary function, splitting on pattern
//! variables (`SplitOnVariable`) and making hidden ones visible
//! (`RevealHiddenVariable`): the re-check of the clause's left-hand side
//! under `eMakeCase` (`recheckAbstractClause`), `parseVariables`,
//! `splitClauseWithAbsurd`, `filterOutExistingClauses` (via `isCovered`),
//! the trivially-empty clause filter, `makeAbsurdClause` /
//! `makeAbstractClause`, and `reify (QNamed f cl)` with `reifyPatterns` and
//! `stripImplicits`.
//!
//! # What refuses
//!
//! Every error path (upstream reports a `CaseSplitError` or `SplitError`,
//! whose rendering is not ported); splitting on the result (`""`),
//! expanding an ellipsis (`"."`), `RevealDotPattern`; a with-function or an
//! extended lambda; display forms, record and pattern-synonym patterns; and
//! anything the coverage checker cannot decide.

use agda_syntax::abstract_syntax as a;
use agda_syntax::common::{
    Arg, ConOrigin, Hiding, InteractionId, MetaId, NamedArg, Origin,
};
use agda_syntax::scope::base::{BindingSource, ScopeInfo};
use rustc_hash::{FxHashMap, FxHashSet};

use super::abs_to_con::AbsToCon;
use super::goals::{a2c_builtins_of, interaction_metas, PrintState};
use super::reify::{PrintOptions, Reifier};
use crate::coverage::split::{insert_trailing_args, split_clause_with_absurd};
use crate::coverage::split_clause::SplitClause;
use crate::coverage::split_pattern::{from_split_patterns, SplitPattern};
use crate::monad::base::{TCErr, Tc, TCM};
use crate::monad::state::{Defn, IPClause, TCState};
use crate::syntax_internal::{Clause, DomId, PatOrigin, Pattern, Term, Tier, Type};

fn ni(what: &'static str) -> TCErr {
    TCErr::NotImplemented(what)
}

/// The bound on the recursive pattern walks below.
const MAX_DEPTH: u32 = 256;

/// `SplitAction`, minus `RevealDotPattern`, which refuses.
#[derive(Clone, Copy, Debug)]
enum SplitAction {
    RevealHiddenVariable(u32),
    SplitOnVariable(u32),
}

/// What `Resp_MakeCase` carries: `makeCaseVariant casectxt` and the clauses,
/// printed (`pcs'`).
pub struct MakeCaseOut {
    /// `casectxt` is `Just`: the clause is an extended lambda's.
    pub ext_lam: bool,
    pub clauses: Vec<String>,
}

/// `makeCase hole rng s`, printed: the clauses `Resp_MakeCase` carries.
pub fn make_case(
    st: &mut TCState,
    ii: InteractionId,
    mi: MetaId,
    s: &str,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> Result<MakeCaseOut, MakeCaseError> {
    let ext = make_case_raw(st, ii, mi, s, opts, ps)?;
    let (ext_lam, clauses) = ext;
    // `extlam_dropName unicode casectxt . decorate`: "very dirty hack, string
    // manipulation by dropping the function name and replacing the last
    // " = " with " -> "".
    let clauses = if ext_lam {
        clauses
            .into_iter()
            .map(|x| {
                let mut ws: Vec<&str> = x.split_whitespace().skip(1).collect();
                if let Some(k) = ws.iter().rposition(|w| *w == "=") {
                    ws[k] = if opts.unicode { "→" } else { "->" };
                }
                ws.join(" ")
            })
            .collect()
    } else {
        clauses
    };
    Ok(MakeCaseOut { ext_lam, clauses })
}

/// Why `makeCase` failed: a refusal or other checker error, or upstream's
/// `interactionError $ CaseSplitError msg`, which the caller renders.
pub enum MakeCaseError {
    Tc(TCErr),
    CaseSplitError(String),
    /// A `CaseSplitError` raised by `parseVariables` inside `enterClosure
    /// mi` (`MakeCase.hs:94`): under the meta's closure, whose environment
    /// is the one the hole was checked in, so located at the hole's range
    /// as the load recorded it (`updateMetaVarRange` sets the closure's
    /// value, not its environment), where the other errors take the range
    /// `withInteractionId` entered.
    ParseVariablesError(String),
    /// `typeError $ SplitError err`, raised under `withInteractionId`: the
    /// error's name (`SplitError.…`) and `prettyTCM err`.
    SplitError { name: &'static str, msg: agda_syntax::common::pretty::Doc },
}

impl std::fmt::Debug for MakeCaseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            MakeCaseError::Tc(e) => f.debug_tuple("Tc").field(e).finish(),
            MakeCaseError::CaseSplitError(s) => f.debug_tuple("CaseSplitError").field(s).finish(),
            MakeCaseError::ParseVariablesError(s) => f.debug_tuple("ParseVariablesError").field(s).finish(),
            MakeCaseError::SplitError { name, msg } => f
                .debug_struct("SplitError")
                .field("name", name)
                .field("msg", &agda_syntax::common::pretty::render(msg))
                .finish(),
        }
    }
}

impl From<TCErr> for MakeCaseError {
    fn from(e: TCErr) -> MakeCaseError {
        MakeCaseError::Tc(e)
    }
}

fn case_split_error<T>(msg: impl Into<String>) -> Result<T, MakeCaseError> {
    Err(MakeCaseError::CaseSplitError(msg.into()))
}

fn make_case_raw(
    st: &mut TCState,
    ii: InteractionId,
    mi: MetaId,
    s: &str,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> Result<(bool, Vec<String>), MakeCaseError> {
    let Ok(iiu) = u32::try_from(ii.0) else {
        return Err(ni("Cmd_make_case on a negative interaction point").into());
    };
    // `InteractionPoint { ipClause = ipCl }`; `IPNoClause -> CaseSplitError
    // "Cannot split here, as we are not in a function definition"`.
    // `Rules/Def.hs`'s clause loop is the one writer of `envClause`, and it
    // records every clause of an interaction load.
    let Some(ipc) = st
        .display
        .as_deref()
        .and_then(|d| d.ip_clause.get(&iiu).cloned())
    else {
        return case_split_error("Cannot split here, as we are not in a function definition");
    };
    let ipc: std::rc::Rc<IPClause> = ipc;
    // `clWithSub`, and the with-function's display form for printing: both
    // from `withDisplayForm`'s record (see `check_with_function`).
    let wf: Option<std::rc::Rc<super::display_form::WithDisplay>> = if ipc.with_function {
        match st.display.as_deref().and_then(|d| d.with_forms.get(&ipc.f).cloned()) {
            Some(w) if w.npars == 0 => Some(w),
            _ => {
                return Err(ni(
                    "Cmd_make_case in a with-function this port made no display form for \
                     (one in a parameterised module, or with a parent pattern it does not hold)",
                )
                .into())
            }
        }
    } else {
        None
    };
    // `checkClauseIsClean ipCl`: "Cannot split as clause rhs has been
    // refined.  Please reload".
    let refined = st.interaction_points().any(|(j, ip)| {
        ip.solved
            && st
                .display
                .as_deref()
                .and_then(|d| d.ip_clause.get(&j.0))
                .is_some_and(|c| **c == *ipc)
    });
    if refined {
        return case_split_error("Cannot split as clause rhs has been refined.  Please reload");
    }
    let f = ipc.f;
    // `getClauseZipperForIP f clauseNo`.
    let def = st
        .def_id(f)
        .and_then(|d| st.definition(d))
        .cloned()
        .ok_or_else(|| ni("Cmd_make_case: the clause's function has no definition"))?;
    let Defn::Function(fd) = &def.the_def else {
        return Err(ni("Cmd_make_case: the clause's function is not a function (__IMPOSSIBLE__)").into());
    };
    let is_ext_lam = st
        .terms
        .qname(f)
        .name
        .concrete
        .to_string()
        .starts_with(".extendedlambda");
    let ext_lam = fd.ext_lam.is_some() || is_ext_lam;
    if !def.display.is_empty() {
        return Err(ni("Cmd_make_case on a function with a display form (reifyDisplayFormP)").into());
    }
    if fd.clauses.len() <= ipc.clause_no {
        return Err(ni("Cmd_make_case: the clause is not in the signature (__IMPOSSIBLE__)").into());
    }
    let prev: Vec<Clause> = fd.clauses[..ipc.clause_no].to_vec();
    let foll: Vec<Clause> = fd.clauses[ipc.clause_no + 1..].to_vec();
    let rhs = ipc.clause.rhs.clone();

    let vars: Vec<String> = s.split_whitespace().map(str::to_owned).collect();
    let abs_cl = ipc.clause.clone();
    let ell = abs_cl.lhs.info.ellipsis.clone();

    // The hole's scope and the printed names of its context, for
    // `parseVariables`.
    let scope = {
        let mv = st.meta(mi);
        st.display
            .as_deref()
            .and_then(|d| d.scope(mv.info.scope).cloned())
            .ok_or_else(|| ni("Cmd_make_case: the hole's scope was not recorded"))?
    };
    if let Some(d) = st.display.as_deref_mut() {
        d.lhs_scope = Some(scope.clone());
    }
    let iis = interaction_metas(st);
    // `withInteractionId hole`: the hole's context, whose names a closure
    // made under `addContext tel` must not shadow (`makeEnv`'s
    // `takenVarNames`).
    let hole_taken: Vec<a::Name> = super::goals::meta_env(st, mi, ps, &iis)?.taken_names();
    let printed_vars: Vec<(String, a::Name)> = {
        let env = super::goals::meta_env(st, mi, ps, &iis)?;
        let mut a2c = AbsToCon::make_env(
            env.scope.clone(),
            env.taken_names(),
            a2c_builtins_of(st),
            opts.unicode,
            &mut ps.concrete_names,
        );
        // `forM (downFrom n) $ \ i -> (,) <$> (P.render <$> prettyTCM (var i))
        // <*> nameOfBV i`: outermost first.
        env.ctx
            .iter()
            .map(|x| (a2c.to_concrete_name(x).to_string(), x.clone()))
            .collect()
    };

    let mut tc = Tc::new(st);
    tc.scoped(
        |e| {
            // `locallyTC eMakeCase (const True)`.
            e.flags.set_make_case(true);
        },
        |tc| -> Result<(bool, Vec<String>), MakeCaseError> {
            // `recheckAbstractClause clTy clWithSub absCl` in the clause's
            // closure.
            let rc = recheck_clause(tc, &ipc, wf.as_deref())?;
            // "If the user just entered ".", do nothing.  This will expand an
            // ellipsis, if present."
            if vars.concat() == "." {
                let no_ell = agda_syntax::common::ExpandedEllipsis::NoEllipsis;
                check_faithful_enough(tc, f, &abs_cl, &no_ell, &[])?;
                let target = clause_target(tc, &rc.clause);
                let sc = SplitClause::of_clause(&rc.clause, target);
                let (h, lhs) = make_absurd_clause(tc, f, &scope, &iis, opts, ps, rc.n_params, &sc)?;
                let printed = print_clause(tc, h, &scope, opts, ps, &rc.cxt, &lhs, Some(&rhs), &no_ell)?;
                return Ok((ext_lam, vec![printed]));
            }
            if vars.is_empty() {
                // "If we have no split variables, split on result."
                check_faithful_enough(tc, f, &abs_cl, &ell, &[])?;
                let target = clause_target(tc, &rc.clause);
                let sc0 = SplitClause::of_clause(&rc.clause, target);
                let pr = Printing { scope: &scope, iis: &iis, ps: &mut *ps, hole_taken: &hole_taken };
                let ambient_params = rc.n_params > 0 && rc.param_vars.is_none();
                let scs = split_on_result(tc, f, opts, pr, ambient_params, &rc.clause, sc0)?;
                if scs.is_empty() {
                    return Err(ni("Cmd_make_case: a result split with no clauses (makeRHSEmptyRecord)").into());
                }
                let scs = scs.into_iter().map(|sc| (sc, false)).collect();
                let scs = filter_out_existing_clauses(tc, f, &rc.clause, &prev, &foll, scs)?;
                let mut printed = Vec::with_capacity(scs.len());
                for (sc, _) in &scs {
                    let (h, lhs) = make_absurd_clause(tc, f, &scope, &iis, opts, ps, rc.n_params, sc)?;
                    printed.push(print_clause(tc, h, &scope, opts, ps, &rc.cxt, &lhs, Some(&rhs), &ell)?);
                }
                return Ok((ext_lam, printed));
            }
            // `parseVariables`.
            let mut actions = Vec::with_capacity(vars.len());
            for w in &vars {
                actions.push(parse_variable(tc, f, &scope, &printed_vars, &rc, w).map_err(|e| match e {
                    MakeCaseError::CaseSplitError(m) => MakeCaseError::ParseVariablesError(m),
                    e => e,
                })?);
            }
            let to_show: Vec<u32> = actions
                .iter()
                .filter_map(|a| match a {
                    SplitAction::RevealHiddenVariable(i) => Some(*i),
                    _ => None,
                })
                .collect();
            let to_split: Vec<u32> = actions
                .iter()
                .filter_map(|a| match a {
                    SplitAction::SplitOnVariable(i) => Some(*i),
                    _ => None,
                })
                .collect();
            let target = clause_target(tc, &rc.clause);
            let sc0 = SplitClause::of_clause(&rc.clause, target);
            let sc = make_pattern_vars_visible(tc, &to_show, sc0)?;
            // Upstream splits with the module parameters in the clause's
            // context, where the unifier cannot solve them, and a pattern
            // variable refined to one splits the parameter (#2183).  Here
            // they lead the split clause's telescope, flexible like the
            // rest: a split on one, or one that instantiates one
            // (`test/interaction/Issue3964`: `.z` for `.x`), would print a
            // different clause.
            let is_param = |i: u32| match &rc.param_vars {
                Some(vs) => vs.contains(&i),
                None => (i as usize) < rc.names.len() && (i as usize) >= rc.names.len() - rc.n_params,
            };
            if to_split.iter().any(|&i| is_param(i)) {
                return Err(ni("Cmd_make_case on a variable refined to a module parameter (#2183)").into());
            }
            // The split variable's telescope name is what its recursive
            // constructor arguments are named after (`computeNeighbourhood`'s
            // `preserve`).  Upstream's clause telescope carries the user's
            // names (`updateLHSState`'s `useNamesFromProblemEqs`), this
            // port's the binders' (the user's are kept beside it, in the
            // clause's context names), so the two can differ: a variable
            // the user bound under a named hidden argument (`c {g = m}`) is
            // `g` here and `m` upstream.  Refuse when they differ.
            let ntel = rc.clause.tel.len();
            for &i in &to_split {
                let Some(e) = (i as usize).checked_add(1).and_then(|k| ntel.checked_sub(k)).and_then(|k| rc.clause.tel.entries.get(k)) else {
                    return Err(ni("Cmd_make_case: a split variable outside the clause telescope").into());
                };
                let tel_name = agda_utils::resolve(e.name);
                let user = rc.concrete.get(i as usize).cloned().flatten().map(|n| n.to_string());
                if user.as_deref() != Some(&*tel_name) {
                    return Err(ni(
                        "Cmd_make_case on a variable whose telescope name is not its context name \
                         (useNamesFromProblemEqs is not ported)",
                    )
                    .into());
                }
            }
            let scs = split_vars(tc, &to_split, sc)?;
            // Solving a parameter by a term is upstream's too
            // (`test/interaction/Issue1653`: `A := Set`), and so is solving
            // one parameter by another (Issue436's lifted lambda
            // parameters).  What differs is a parameter solved by one of the
            // clause's own variables, which upstream solves the other way.
            if rc.param_vars.is_none() {
                for (sc, _) in &scs {
                    // The parameters still variables lead the telescope; the
                    // rest of it is the clause's own.
                    let n = sc.tel.len();
                    let left = sc
                        .pats
                        .iter()
                        .take(rc.n_params)
                        .filter(|p| matches!(p.thing.thing, crate::syntax_internal::Pattern::VarP(..)))
                        .count();
                    let own = n.saturating_sub(left);
                    for p in sc.pats.iter().take(rc.n_params) {
                        if let crate::syntax_internal::Pattern::DotP(_, t) = &p.thing.thing {
                            if let Term::Var(j, es) = tc.st.terms.view(*t) {
                                if es.len == 0 && (j as usize) < own {
                                    return Err(ni(
                                        "Cmd_make_case: a split that solves a module parameter \
                                         by a pattern variable",
                                    )
                                    .into());
                                }
                            }
                        }
                    }
                }
            }
            // `filterOutExistingClauses`.
            let scs = filter_out_existing_clauses(tc, f, &rc.clause, &prev, &foll, scs)?;
            // "2. filter out trivially impossible clauses not asked for by the
            // user".
            // `ifM (optInferAbsurdClauses <$> pragmaOptions) `and2M` isEmptyTel
            // (scTel sc))` (`MakeCase.hs:472`): under
            // `--no-infer-absurd-clauses` nothing is dropped
            // (`test/interaction/Issue6434`).
            let infer_absurd = tc.st.pragma_options().infer_absurd_clauses;
            let mut out: Vec<(SplitClause, bool)> = Vec::new();
            for (sc, absurd) in &scs {
                if *absurd {
                    out.push((sc.clone(), true));
                } else if !(infer_absurd && is_empty_tel(tc, sc)?) {
                    out.push((sc.clone(), false));
                }
            }
            // "3. If the cleanup removed everything ... insert all the clauses
            // (garbage in, garbage out!)".
            if out.is_empty() {
                out = scs.iter().map(|(sc, _)| (sc.clone(), false)).collect();
            }
            // "If any of the split variables is hidden by the ellipsis, we
            // should force the expansion of the ellipsis."
            let split_names: Vec<a::name::NameId> = to_split
                .iter()
                .filter_map(|&i| rc.names.get(i as usize).copied().flatten())
                .collect();
            let expand = !to_show.is_empty() || any_ellipsis_var(tc, f, &abs_cl, &split_names)?;
            let ell2 = if expand { agda_syntax::common::ExpandedEllipsis::NoEllipsis } else { ell.clone() };
            check_faithful_enough(tc, f, &abs_cl, &ell2, &split_names)?;
            let mut printed = Vec::with_capacity(out.len());
            for (sc, absurd) in &out {
                let (h, lhs) = make_absurd_clause(tc, f, &scope, &iis, opts, ps, rc.n_params, sc)?;
                let rhs = if *absurd { None } else { Some(&rhs) };
                printed.push(print_clause(tc, h, &scope, opts, ps, &rc.cxt, &lhs, rhs, &ell2)?);
            }
            Ok((ext_lam, printed))
        },
    )
}

/// What `recheckAbstractClause` returns, with the clause's context names.
struct Rechecked {
    /// The clause, module parameters included (`build_clause`).
    clause: Clause,
    /// `contextNames' cxt` for the clause's whole context, innermost first:
    /// the pattern variables, then the module parameters.
    names: Vec<Option<a::name::NameId>>,
    /// The names' concrete spellings, for `parseVariables`' case 2.
    concrete: Vec<Option<agda_syntax::concrete::name::Name>>,
    /// `lhsAsBindings`: name and value.
    as_bindings: Vec<(a::name::NameId, crate::syntax_internal::TermId)>,
    /// How many module parameters the clause's function has (`nfv`).
    n_params: usize,
    /// For a definition checked flattened: the clause variables the module
    /// parameters' patterns are (`isParam`).  `None`: Γ is ambient, and the
    /// parameters are the last `n_params` of `names`.
    param_vars: Option<Vec<u32>>,
    /// The context the clause was checked in (`lookupSection` of its
    /// module).
    cxt: crate::syntax_internal::Telescope,
}

/// `enterClosure clClos $ \ _ -> locallyTC eMakeCase (const True) $
/// recheckAbstractClause clTy clWithSub absCl`.
fn recheck_clause(
    tc: &mut Tc<'_>,
    ipc: &IPClause,
    wf: Option<&super::display_form::WithDisplay>,
) -> TCM<Rechecked> {
    // `clWithSub`: `withSub = liftS (size delta2) (wkS (countWithArgs as)
    // idS) `composeS` renaming impossible (reverseP perm')`, rebuilt from
    // the with-function's form (the one `checkWithFunction` made lived in
    // that declaration's scratch tier).
    let with_sub = wf.map(|w| {
        let wk = crate::substitute::wk_s(&mut tc.st.terms, w.nwith, crate::substitute::id_s());
        let lifted = crate::substitute::lift_s(&mut tc.st.terms, w.n_delta2, wk);
        let ren = crate::telescope::renaming(&mut tc.st.terms, &w.perm_split.reverse());
        crate::substitute::compose_subst(&mut tc.st.terms, Tier::Scratch, lifted, ren)
    });
    let entries = tc.st.contexts.entries(ipc.closure.context);
    let mut cx = crate::monad::context::Context::empty();
    for en in entries.into_iter().rev() {
        cx.push(en);
    }
    let closure = ipc.closure.clone();
    let closure_flat: Option<usize> = closure.cold.flattened_names.as_ref().map(|ns| ns.len());
    let ty = ipc.ty.get();
    let f = ipc.f;
    let clause = ipc.clause.clone();
    // The closure's `ColdEnv::with_parent` carries the `withSub` of the
    // check, a handle into that declaration's scratch tier: the recheck's
    // `paramSub` (`checkLeftHandSide` under `clWithSub`) uses the one rebuilt
    // above, from the same parent checkpoint and arity.
    let with_parent = match (closure.cold.with_parent, with_sub) {
        (Some((cp, _, arity)), Some(sub)) => Some((cp, sub, arity)),
        (None, _) => None,
        (Some(_), None) => {
            return Err(ni(
                "Cmd_make_case in a clause checked under a with-function's parent context \
                 whose withSub was not recorded",
            ))
        }
    };
    tc.scoped(
        |e| {
            e.context = cx;
            e.current_checkpoint = closure.checkpoint;
            e.vars = closure.vars.clone();
            e.cold = closure.cold.clone();
            if e.cold.with_parent.is_some() {
                std::rc::Rc::make_mut(&mut e.cold).with_parent = with_parent;
            }
        },
        |tc| {
            let cxt = tc.env.context.to_telescope();
            // The module parameters' names, innermost first.
            let mut param_names: Vec<Option<a::name::NameId>> = Vec::new();
            let mut cur = tc.env.vars.clone();
            while let Some(n) = cur {
                if let crate::rules::VarEntry::Bound { name, .. } = &n.entry {
                    param_names.push(*name);
                }
                cur = n.parent.clone();
            }
            if param_names.len() != cxt.len() {
                return Err(ni("Cmd_make_case: the clause's context names do not line up"));
            }
            let aps: Vec<NamedArg<a::Pattern>> = clause.lhs.pats.to_vec();
            let (aps, trailing) = a::pattern::split_off_trailing_with_patterns(aps);
            if !trailing.is_empty() {
                return Err(ni("Cmd_make_case on a clause with with-patterns"));
            }
            let aps = crate::rules::expand_pattern_synonyms(tc, aps)?;
            let stripped: &[a::ProblemEq] = &clause.stripped_pats;
            let with = match with_sub {
                Some(rho) => Some((rho, stripped)),
                None if stripped.is_empty() => None,
                None => return crate::monad::base::impossible(),
            };
            // `clauseEllipsis = lhsEllipsis $ A.spLhsInfo $ A.clauseLHS acl`.
            let ell = clause.lhs.info.ellipsis.clone();
            let lhs_range = crate::monad::base::CallRange::of(clause.lhs.info.range.clone());
            crate::rules::lhs::check_left_hand_side(tc, lhs_range, f, &aps, ty, with, |tc, r| {
                let cl = crate::rules::def::build_clause(
                    tc,
                    &cxt,
                    r,
                    None,
                    agda_syntax::position::Range::None,
                    agda_syntax::position::Range::None,
                    ell,
                    Default::default(),
                )?;
                let mut names: Vec<Option<a::name::NameId>> =
                    r.var_names.iter().rev().map(|n| n.as_ref().map(|n| n.id)).collect();
                // `nameConcrete` of each context name: the user's, else the
                // telescope's (`computeLHSContext` names an unnamed variable
                // after its binder).
                let mut concrete: Vec<Option<agda_syntax::concrete::name::Name>> = r
                    .var_names
                    .iter()
                    .zip(r.tel.entries.iter())
                    .rev()
                    .map(|(n, e)| {
                        Some(match n {
                            Some(n) => n.concrete.clone(),
                            None => agda_syntax::concrete::name::simple_name(agda_utils::resolve(e.name)),
                        })
                    })
                    .collect();
                names.extend(param_names.iter().copied());
                concrete.extend(cxt.entries.iter().rev().map(|e| {
                    Some(agda_syntax::concrete::name::simple_name(agda_utils::resolve(e.name)))
                }));
                let as_bindings = r.as_bindings.iter().map(|b| (b.name.id, b.term)).collect();
                // A definition checked flattened (`rules::def`'s
                // `check_fun_def_flattened`, upstream's only path) has Γ in
                // its patterns, not ambient: `nfv = size <$> lookupSection`
                // is Γ's length, and `isParam i` (`moduleParamsToApply` under
                // `paramSub`) holds of the variables Γ's patterns still are.
                let (n_params, param_vars) = match &closure_flat {
                    Some(k) if cxt.is_empty() => {
                        if cl.named_pats.len() < *k {
                            return Err(ni("Cmd_make_case: fewer patterns than module parameters (__IMPOSSIBLE__)"));
                        }
                        let vs = cl.named_pats[..*k]
                            .iter()
                            .filter_map(|p| match &p.thing.thing {
                                crate::syntax_internal::Pattern::VarP(_, x) => Some(x.index),
                                _ => None,
                            })
                            .collect();
                        (*k, Some(vs))
                    }
                    _ => (cxt.len(), None),
                };
                Ok(Rechecked {
                    clause: cl,
                    names,
                    concrete,
                    as_bindings,
                    n_params,
                    param_vars,
                    cxt: cxt.clone(),
                })
            })
        },
    )
}

/// `parseVariables`, for one word.
fn parse_variable(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::QNameId,
    scope: &ScopeInfo,
    printed: &[(String, a::Name)],
    rc: &Rechecked,
    s: &str,
) -> Result<SplitAction, MakeCaseError> {
    // `mkValidName False r s`.
    let valid = !s.is_empty()
        && !s.chars().any(|c| {
            c.is_whitespace() || matches!(c, '.' | '(' | ')' | '{' | '}' | ';' | '"' | '@' | '\'')
        })
        && s != "_";
    let valid = valid || (s.contains('\'') && !s.starts_with('\''));
    if !valid {
        return Err(ni("Cmd_make_case on a word that is not a name (the parse error is not rendered)").into());
    }
    let cname = agda_syntax::concrete::name::simple_name(s);
    // `resolveName' (exceptKindsOfNames [GeneralizeName]) Nothing cname`.
    let local = scope.locals.iter().find(|(c, _)| *c == cname).map(|(_, lv)| lv.clone());
    let (name, bound): (a::Name, Option<BindingSource>) = match local {
        Some(lv) => {
            if !lv.shadowed_by.is_empty() {
                return Err(ni("Cmd_make_case on a variable shadowed by an import").into());
            }
            (lv.var, Some(lv.binding_source))
        }
        None => {
            let found: Vec<a::name::AbstractName> =
                scope.scope_lookup(&agda_syntax::concrete::name::QName::QName(cname.clone()));
            let found: Vec<_> = found
                .into_iter()
                .filter(|n| n.kind != a::name::KindOfName::GeneralizeName)
                .collect();
            if !found.is_empty() {
                return case_split_error(format!("Not a variable: {s}"));
            }
            // `UnknownName -> case lookup s xs`.
            match printed.iter().find(|(p, _)| p == s) {
                Some((_, x)) => (x.clone(), None),
                None => return case_split_error(format!("Unbound variable {s}")),
            }
        }
    };
    // Step 2: the clause's variables, innermost first, then the
    // as-bindings.
    let var_of = |t: crate::syntax_internal::TermId, tc: &Tc<'_>| -> Option<u32> {
        match tc.st.terms.term(t) {
            Term::Var(i, es) if es.len == 0 => Some(i),
            _ => None,
        }
    };
    // `isParam i`: one of `moduleParamsToApply (qnameModule f)`.
    let is_param = |i: u32| match &rc.param_vars {
        Some(vs) => vs.contains(&i),
        None => (i as usize) < rc.names.len() && (i as usize) >= rc.names.len() - rc.n_params,
    };
    let _ = f;
    match bound {
        Some(src) => {
            let hit: Option<Option<u32>> = rc
                .names
                .iter()
                .position(|n| *n == Some(name.id))
                .map(|i| Some(i as u32))
                .or_else(|| {
                    rc.as_bindings
                        .iter()
                        .find(|(n, _)| *n == name.id)
                        .map(|(_, v)| var_of(*v, tc))
                });
            match (hit, src) {
                (Some(Some(i)), BindingSource::PatternBound(_)) => Ok(SplitAction::SplitOnVariable(i)),
                (Some(None), BindingSource::PatternBound(_)) => {
                    Err(ni("Cmd_make_case on a variable that has been refined (RevealDotPattern)").into())
                }
                // Here the module parameters are rigid in the left-hand side
                // (see `rules::lhs`), so a pattern variable upstream would
                // keep, having refined a parameter instead (#2183), may be
                // missing: that is not upstream's "let" case.
                (None, BindingSource::PatternBound(_)) if rc.n_params > 0 => Err(ni(
                    "Cmd_make_case on a pattern variable unified with a module parameter",
                )
                .into()),
                (None, BindingSource::PatternBound(_)) => case_split_error(format!(
                    "Cannot split on variable {s}, because let-declarations may not be defined by pattern-matching"
                )),
                (Some(Some(_)), BindingSource::LambdaBound) => {
                    case_split_error(format!("Cannot split on module parameter {s}"))
                }
                (_, BindingSource::LambdaBound) => {
                    case_split_error(format!("Cannot split on local variable {s}"))
                }
                (_, BindingSource::LetBound) => {
                    case_split_error(format!("Cannot split on let-bound variable {s}"))
                }
                (_, BindingSource::WithBound) => case_split_error(format!(
                    "Cannot split on variable {s}, because it is an equality proof bound by a with-abstraction"
                )),
                (_, BindingSource::MacroBound) => {
                    Err(ni("Cmd_make_case on a macro-bound variable (__IMPOSSIBLE__)").into())
                }
            }
        }
        None => {
            let hit = rc
                .concrete
                .iter()
                .position(|c| c.as_ref().is_some_and(|c| *c == name.concrete));
            match hit {
                Some(i) if is_param(i as u32) => {
                    case_split_error(format!("Cannot make hidden module parameter {s} visible"))
                }
                Some(i) => Ok(SplitAction::RevealHiddenVariable(i as u32)),
                None => case_split_error(format!("Cannot make hidden lambda-bound variable {s} visible")),
            }
        }
    }
}

/// `makeCase`'s `null vars` arm: introduce the trailing arguments, or split
/// on the result (`splitResult`), or make the trailing hidden variables
/// visible (#2871).
fn split_on_result(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::QNameId,
    opts: PrintOptions,
    mut pr: Printing<'_>,
    ambient_params: bool,
    clause: &Clause,
    sc0: SplitClause,
) -> Result<Vec<SplitClause>, MakeCaseError> {
    // `(piTel, sc) <- insertTrailingArgs False $ clauseToSplitClause clause`.
    let (pi_tel, sc) = insert_trailing_args(tc, &sc0)?;
    // "If we introduced new function arguments do not split on result", unless
    // they are all hidden and so would not be shown (#1516).
    let new_pats = !pi_tel.entries.is_empty()
        && (opts.show_implicit
            || pi_tel.entries.iter().any(|e| {
                let info = tc.st.terms.dom(e.dom).info;
                agda_syntax::common::visible(&tc.st.terms.arg_info(info).hiding)
            }));
    if new_pats {
        return Ok(vec![sc]);
    }
    // `splitResult f sc`.
    let res: Option<Vec<SplitClause>> = match crate::coverage::split::split_result_path(tc, &sc)? {
        Some(sc2) => Some(vec![sc2]),
        None => crate::coverage::split::split_result_record(tc, f, &sc)?
            .map(|cov| cov.clauses.into_iter().map(|(_, c)| c).collect()),
    };
    match res {
        // `Right cov -> ifNotM (optCopatterns <$> pragmaOptions) failNoCop`:
        // upstream's `splitResult` is `Right` for the path split as well as
        // the record one, so both are refused without `--copatterns`.
        Some(_) if !tc.st.pragma_options().copatterns => {
            case_split_error("OPTION --copatterns needed to split on result here")
        }
        Some(cs) => Ok(cs),
        None => {
            // "If there is nothing to split, introduce trailing hidden
            // arguments": the trailing variable patterns.
            let mut xs: Vec<u32> = Vec::new();
            let mut all_user = true;
            let mut reached_start = true;
            for p in clause.named_pats.iter().rev() {
                match &p.thing.thing {
                    Pattern::VarP(_, x) => {
                        if p.info.origin != Origin::UserWritten {
                            all_user = false;
                        }
                        xs.push(x.index);
                    }
                    _ => {
                        reached_start = false;
                        break;
                    }
                }
            }
            // Upstream's patterns start with the module parameters, as
            // variables the user did not write; here, with the parameters
            // ambient, they are not among the clause's patterns.  When every
            // pattern of the clause's own is a variable, upstream's
            // `takeWhileJust isVarP` goes on into them, so not all are
            // `UserWritten` and it makes them visible instead of failing
            // (they are then dropped from the printed clause).
            if reached_start && ambient_params {
                all_user = false;
            }
            // `when (all ((UserWritten ==) . getOrigin) trailingPatVars) $
            // typeError $ SplitError err`, `err` being `splitResultRecord`'s:
            // `CosplitNoTarget`, or `CosplitNoRecordType` of the target in
            // the clause's telescope (`addContext tel $ buildClosure (unDom
            // t)`).
            if all_user {
                use agda_syntax::common::pretty::{fsep, pwords};
                return Err(match sc.target {
                    // `fsep $ pwords "Cannot split into projections because
                    // target type is unknown"`.
                    None => MakeCaseError::SplitError {
                        name: "SplitError.CosplitNoTarget",
                        msg: fsep(pwords("Cannot split into projections because target type is unknown")),
                    },
                    Some(t) => {
                        let t = crate::rules::term::dom_type(tc, t);
                        let pt = print_type_in_tel(tc, f, &mut pr, opts, &sc.tel, t)?;
                        // `fsep $ pwords "Cannot split into projections because
                        // the target type " ++ [prettyTCM t] ++ pwords " is not a
                        // record type"`.
                        let mut ws = pwords("Cannot split into projections because the target type ");
                        ws.push(pt);
                        ws.extend(pwords(" is not a record type"));
                        MakeCaseError::SplitError { name: "SplitError.CosplitNoRecordType", msg: fsep(ws) }
                    }
                });
            }
            Ok(vec![make_pattern_vars_visible(tc, &xs, sc)?])
        }
    }
}

/// `realName s = if isNoName s then "x" else argNameToString s`: the name a
/// telescope entry gets in the context (`addContext` of a telescope goes
/// through `underAbstraction`).
fn real_name(s: agda_utils::Symbol) -> String {
    let s = agda_utils::resolve(s);
    if s.is_empty() || s == "_" {
        "x".to_owned()
    } else {
        s.to_string()
    }
}

/// `scTarget = domFromArg <$> clauseType cl`.
fn clause_target(tc: &mut Tc<'_>, cl: &Clause) -> Option<DomId> {
    cl.ty
        .as_ref()
        .map(|a| crate::rules::term::mk_dom(tc, &a.info, a.thing))
}

/// `makePatternVarsVisible [] is sc`.
fn make_pattern_vars_visible(tc: &mut Tc<'_>, is: &[u32], mut sc: SplitClause) -> TCM<SplitClause> {
    if is.is_empty() {
        return Ok(sc);
    }
    let split_info = tc.st.terms.intern_pattern_info(crate::syntax_internal::PatternInfo {
        origin: PatOrigin::PatOSplit,
        as_names: Vec::new(),
    });
    fn go(
        is: &[u32],
        split_info: crate::syntax_internal::PatternInfoId,
        ps: &mut [NamedArg<SplitPattern>],
        depth: u32,
    ) -> TCM<()> {
        if depth > MAX_DEPTH {
            return Err(ni("makePatternVarsVisible on a pattern nested too deeply"));
        }
        for p in ps.iter_mut() {
            match &mut p.thing.thing {
                Pattern::VarP(i, x) if is.contains(&x.index) => {
                    p.info.origin = Origin::CaseSplit;
                    *i = split_info;
                }
                Pattern::ConP(_, _, qs) => go(is, split_info, qs, depth + 1)?,
                Pattern::DefP(_, _, qs) => go(is, split_info, qs, depth + 1)?,
                _ => {}
            }
        }
        Ok(())
    }
    go(is, split_info, &mut sc.pats, 0)?;
    Ok(sc)
}

/// `split f vars clause`: split on each variable in turn, following it
/// through the substitutions; `true` marks an absurd clause.
fn split_vars(tc: &mut Tc<'_>, vars: &[u32], sc: SplitClause) -> TCM<Vec<(SplitClause, bool)>> {
    let mut out = Vec::new();
    let mut work: Vec<(Vec<u32>, SplitClause)> = vec![(vars.to_vec(), sc)];
    while let Some((vs, sc)) = work.pop() {
        let Some((&x, rest)) = vs.split_first() else {
            out.push((sc, false));
            continue;
        };
        // `dontAssignMetas $ splitClauseWithAbsurd clause var`.
        let z = tc.scoped(
            |e| e.flags.set_assign_metas(false),
            |tc| split_clause_with_absurd(tc, &sc, x),
        )?;
        match z {
            Err(cl) => out.push((cl, true)),
            Ok(cov) => {
                let mut kids = Vec::with_capacity(cov.clauses.len());
                for (_, cl) in cov.clauses {
                    // `newVar c x`.
                    let mut ys = Vec::with_capacity(rest.len());
                    for &y in rest {
                        let p = cl.subst.lookup(&mut tc.st.terms, y)?;
                        let v = match &p {
                            Pattern::VarP(_, z) => Some(z.index),
                            Pattern::DotP(_, t) => match tc.st.terms.view(*t) {
                                Term::Var(j, es) if es.len == 0 => Some(j),
                                _ => None,
                            },
                            _ => None,
                        };
                        if let Some(v) = v {
                            ys.push(v);
                        }
                    }
                    kids.push((ys, cl));
                }
                // Depth first, in constructor order.
                kids.reverse();
                work.extend(kids);
            }
        }
    }
    Ok(out)
}

/// `isCovered f cs sc`.
fn is_covered(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::QNameId,
    cs: &[Clause],
    sc: &SplitClause,
) -> TCM<bool> {
    // "introduce trailing arguments (see #3828)".
    let r = (|| -> TCM<bool> {
        let (_, sc2) = insert_trailing_args(tc, sc)?;
        match crate::coverage::cover(tc, f, cs, sc2)? {
            crate::coverage::Coverage::Covered(_) => Ok(true),
            crate::coverage::Coverage::Incomplete(_) => Ok(false),
            crate::coverage::Coverage::CannotDecide(_) => {
                Err(ni("Cmd_make_case: the coverage checker cannot decide whether a clause is already covered"))
            }
        }
    })();
    match r {
        Ok(b) => Ok(b),
        Err(e @ TCErr::NotImplemented(_)) => Err(e),
        // "If there is an error (e.g. unification error), don't report it to
        // the user.  Rather, assume the clause is not already covered."
        Err(_) => Ok(false),
    }
}

/// `filterOutExistingClauses`.
fn filter_out_existing_clauses(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::QNameId,
    clause: &Clause,
    prev: &[Clause],
    foll: &[Clause],
    scs: Vec<(SplitClause, bool)>,
) -> TCM<Vec<(SplitClause, bool)>> {
    if prev.is_empty() && foll.is_empty() {
        return Ok(scs);
    }
    let target = clause_target(tc, clause);
    let sclause = SplitClause::of_clause(clause, target);
    let mut fcs: Vec<Clause> = Vec::new();
    for cl in foll {
        let t = clause_target(tc, cl);
        let scl = SplitClause::of_clause(cl, t);
        if is_covered(tc, f, std::slice::from_ref(clause), &scl)?
            && !is_covered(tc, f, std::slice::from_ref(cl), &sclause)?
        {
            fcs.push(cl.clone());
        }
    }
    let mut cs: Vec<Clause> = prev.to_vec();
    cs.extend(fcs);
    let mut out = Vec::with_capacity(scs.len());
    for (sc, b) in scs {
        if !is_covered(tc, f, &cs, &sc)? {
            out.push((sc, b));
        }
    }
    Ok(out)
}

/// `isEmptyTel (scTel sc)`, in the top context.
fn is_empty_tel(tc: &mut Tc<'_>, sc: &SplitClause) -> TCM<bool> {
    let tel = sc.tel.clone();
    let r = tc.in_top_context(|tc| crate::empty::check_empty_tel(tc, &tel))?;
    Ok(r.is_ok())
}

/// `makeAbsurdClause f ell sc`, up to the left-hand side: `reify $ QNamed f
/// cl` in the top context, inside `f`'s module.
fn make_absurd_clause(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::QNameId,
    scope: &std::rc::Rc<ScopeInfo>,
    iis: &FxHashMap<MetaId, InteractionId>,
    opts: PrintOptions,
    ps: &mut PrintState,
    n_params: usize,
    sc: &SplitClause,
) -> TCM<(crate::syntax_internal::QNameId, Vec<NamedArg<a::Pattern>>)> {
    // `ps' = applyWhen showImp filterOutGeneralizedVarPatterns ps`
    // (`MakeCase.hs:553`).
    let pats = from_split_patterns(&sc.pats);
    let pats = if opts.show_implicit { filter_out_generalized_var_patterns(pats) } else { pats };
    reify_bodiless_clause(tc, f, scope, iis, opts, ps, n_params, &sc.tel, &pats)
}

/// What printing in the clause's scope needs, for an error raised mid-split.
struct Printing<'a> {
    scope: &'a std::rc::Rc<ScopeInfo>,
    iis: &'a FxHashMap<MetaId, InteractionId>,
    ps: &'a mut PrintState,
    /// The hole's context names (`withInteractionId`), taken.
    hole_taken: &'a [a::Name],
}

/// `addContext tel $ prettyTCM t`, from the top context the split runs in
/// (`enterClosure` of a closure built under `addContext tel`): the
/// telescope's names fresh and not in scope, as for the split clause's own
/// patterns ([`reify_bodiless_clause`]).
#[allow(clippy::too_many_arguments)]
fn print_type_in_tel(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::QNameId,
    pr: &mut Printing<'_>,
    opts: PrintOptions,
    tel: &crate::syntax_internal::Telescope,
    t: Type,
) -> TCM<agda_syntax::common::pretty::Doc> {
    use agda_syntax::common::pretty::Pretty;
    let (scope, iis, ps) = (pr.scope, pr.iis, &mut *pr.ps);
    let fq = tc.st.terms.qname(f).clone();
    let module = Some(tc.st.side.intern_module(fq.module_name.clone()));
    let mut supply = std::mem::replace(
        &mut ps.supply,
        agda_syntax::abstract_syntax::name::NameIdSupply::new(
            agda_syntax::top_level_module_name::ModuleNameHash(u64::MAX - 1),
        ),
    );
    let ctx: Vec<a::Name> = tel
        .entries
        .iter()
        .map(|e| {
            let s = real_name(e.name);
            let mut x = supply.fresh_name(agda_syntax::position::Range::None, &s);
            x.map_concrete(agda_syntax::concrete::name::LensInScope::set_not_in_scope);
            x
        })
        .collect();
    let (e, supply) = tc.in_top_context(|tc| {
        let mut r = Reifier {
            tc,
            ctx: ctx.clone(),
            opts,
            supply,
            scope: scope.clone(),
            interaction_of: iis.clone(),
            module_free_vars: Box::new(move |tc: &mut Tc<'_>, x| {
                let mname = tc.st.terms.qname(x).module_name.clone();
                let mid = tc.st.side.intern_module(mname);
                tc.scoped(
                    |e| std::rc::Rc::make_mut(&mut e.cold).current_module = module,
                    |tc| crate::rules::decl::get_module_free_vars(tc, mid),
                )
            }),
            base_ctx_len: ctx.len(),
            base_checkpoint: crate::monad::context::CheckpointId::ROOT,
            display_origins: Vec::new(),
            let_folds: Vec::new(),
            metas_bare: true,
            register_bare_metas: false,
            printing_pattern_lambdas: Vec::new(),
            domain_free_pi: false,
            underscore_binders: 0,
        };
        let e = r.reify_type(t, 0);
        let supply = std::mem::replace(
            &mut r.supply,
            agda_syntax::abstract_syntax::name::NameIdSupply::new(
                agda_syntax::top_level_module_name::ModuleNameHash::NONE,
            ),
        );
        (e, supply)
    });
    ps.supply = supply;
    let e = e?;
    let builtins = a2c_builtins_of(tc.st);
    // `takenVarNames`: the hole's context, then the telescope added on it.
    let mut taken = pr.hole_taken.to_vec();
    taken.extend(ctx);
    let mut a2c = AbsToCon::make_env(scope.clone(), taken, builtins, opts.unicode, &mut ps.concrete_names);
    if opts.print_pattern_synonyms {
        a2c.set_pattern_syns(&tc.st.pattern_syns);
    }
    a2c.hidden_argument_puns = opts.hidden_argument_puns;
    Ok(a2c.expr_top(&e)?.pretty())
}

/// `reify (NamedClause f True cl)` (`InternalToAbstract.hs:1465`) for a
/// clause with no body, `empty { clauseTel = tel, namedClausePats = pats }`,
/// in the top context: the head and the left-hand side's patterns, the
/// module's `n_params` parameters dropped (`splitParams nfv`), the implicit
/// ones stripped (`stripImps` with no right-hand side names to keep).
#[allow(clippy::too_many_arguments)]
fn reify_bodiless_clause(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::QNameId,
    scope: &std::rc::Rc<ScopeInfo>,
    iis: &FxHashMap<MetaId, InteractionId>,
    opts: PrintOptions,
    ps: &mut PrintState,
    n_params: usize,
    tel: &crate::syntax_internal::Telescope,
    pats: &[NamedArg<crate::syntax_internal::DeBruijnPattern>],
) -> TCM<(crate::syntax_internal::QNameId, Vec<NamedArg<a::Pattern>>)> {
    let fq = tc.st.terms.qname(f).clone();
    let module = tc.st.side.intern_module(fq.module_name.clone());
    // `addContext (clauseTel cl)`: fresh, not-in-scope names.
    let mut supply = std::mem::replace(
        &mut ps.supply,
        agda_syntax::abstract_syntax::name::NameIdSupply::new(
            agda_syntax::top_level_module_name::ModuleNameHash(u64::MAX - 1),
        ),
    );
    let ctx: Vec<a::Name> = tel
        .entries
        .iter()
        .map(|e| {
            // `underAbstraction`'s `realName s = if isNoName s then "x" else …`.
            let s = real_name(e.name);
            let mut x = supply.fresh_name(agda_syntax::position::Range::None, &s);
            x.map_concrete(agda_syntax::concrete::name::LensInScope::set_not_in_scope);
            x
        })
        .collect();
    let r = tc.in_top_context(|tc| {
        let mut r = Reifier {
            tc,
            ctx: ctx.clone(),
            opts,
            supply,
            scope: scope.clone(),
            interaction_of: iis.clone(),
            module_free_vars: Box::new(move |tc: &mut Tc<'_>, x| {
                let mname = tc.st.terms.qname(x).module_name.clone();
                let mid = tc.st.side.intern_module(mname);
                tc.scoped(
                    |e| std::rc::Rc::make_mut(&mut e.cold).current_module = Some(module),
                    |tc| crate::rules::decl::get_module_free_vars(tc, mid),
                )
            }),
            base_ctx_len: ctx.len(),
            base_checkpoint: crate::monad::context::CheckpointId::ROOT,
            display_origins: Vec::new(),
            let_folds: Vec::new(),
            metas_bare: true,
            register_bare_metas: false,
            printing_pattern_lambdas: Vec::new(),
            domain_free_pi: false,
            underscore_binders: 0,
        };
        let ps_ = r.reify_patterns(&pats, 0);
        let supply = std::mem::replace(
            &mut r.supply,
            agda_syntax::abstract_syntax::name::NameIdSupply::new(
                agda_syntax::top_level_module_name::ModuleNameHash::NONE,
            ),
        );
        (ps_, supply)
    });
    let (aps, supply) = r;
    ps.supply = supply;
    let aps = aps?;
    // `lhs <- uncurry (SpineLHS …) <$> reifyDisplayFormP f ps []`: a
    // with-function's clause becomes its parent's, with with-patterns.
    let (head, aps) = reify_display_form_p(tc, f, aps, Vec::new(), 0)?;
    // `splitParams nfv`: the module's parameters are dropped from the
    // patterns, and kept for `blankDots`.  `nfv` is `size <$> lookupSection
    // (getDefModule f)`, which is the context the clause was checked in:
    // the module's parameters, or for an extended lambda its `extLamModule`'s
    // (the lambda-lifted context).
    let nfv = n_params;
    if aps.len() < nfv {
        return Err(ni("Cmd_make_case: fewer patterns than module parameters (__IMPOSSIBLE__)"));
    }
    let (params, aps) = aps.split_at(nfv);
    // `stripImplicits rhsUsedNames params ps` with no body, so nothing to keep.
    // `stripImplicits`: under --show-implicit only the names that are not
    // user-written go (`InternalToAbstract.hs:1054`).
    if opts.show_implicit {
        return Ok((head, aps.iter().cloned().map(remove_name_unless_user_written).collect()));
    }
    Ok((head, strip_implicits(&FxHashSet::default(), params, aps)?))
}

/// `stripImplicits toKeep params ps` (`InternalToAbstract.hs:1049`), with
/// `--show-implicit` off.
pub(crate) fn strip_implicits(
    to_keep: &FxHashSet<a::name::NameId>,
    params: &[NamedArg<a::Pattern>],
    ps: &[NamedArg<a::Pattern>],
) -> TCM<Vec<NamedArg<a::Pattern>>> {
    let stripped = strip_args(to_keep, true, ps, 0)?;
    // `blankDots ps = blank (varsBoundIn $ params ++ ps) ps`.
    let mut bound: FxHashSet<a::name::NameId> = FxHashSet::default();
    for p in params.iter().chain(stripped.iter()) {
        vars_bound_in(&p.thing.thing, &mut bound, 0)?;
    }
    let mut out = stripped;
    for p in out.iter_mut() {
        blank_pattern(&bound, &mut p.thing.thing, 0)?;
    }
    Ok(out)
}

/// `filterOutGeneralizedVarPatterns` (`MakeCase.hs:587-600`): "Drop hidden
/// patterns introduced by generalization with an unparsable name" (one with
/// a `.` in it); "if we drop one, we need to make the next non-dropped hidden
/// pattern named" (`makeNamedArgUserWritten`).
fn filter_out_generalized_var_patterns(
    ps: Vec<NamedArg<crate::syntax_internal::DeBruijnPattern>>,
) -> Vec<NamedArg<crate::syntax_internal::DeBruijnPattern>> {
    let mut out = Vec::with_capacity(ps.len());
    let mut dropped = false;
    for mut p in ps {
        let generalized = p
            .thing
            .name
            .as_ref()
            .is_some_and(|n| agda_utils::resolve(n.thing.thing).contains('.'));
        if generalized {
            dropped = true;
            continue;
        }
        if dropped && p.info.hiding == agda_syntax::common::Hiding::Hidden {
            if let Some(n) = p.thing.name.as_mut() {
                n.origin = Origin::UserWritten;
            }
        }
        dropped = false;
        out.push(p);
    }
    out
}

/// `removeNameUnlessUserWritten`.
pub(crate) fn remove_name_unless_user_written(mut a: NamedArg<a::Pattern>) -> NamedArg<a::Pattern> {
    if a.thing.name.as_ref().map(|n| n.origin) != Some(Origin::UserWritten) {
        a.thing.name = None;
    }
    a
}

fn strip_args(
    to_keep: &FxHashSet<a::name::NameId>,
    fixed_pos: bool,
    ps: &[NamedArg<a::Pattern>],
    depth: u32,
) -> TCM<Vec<NamedArg<a::Pattern>>> {
    if depth > MAX_DEPTH {
        return Err(ni("stripImplicits on a pattern nested too deeply"));
    }
    let mut out = Vec::with_capacity(ps.len());
    let mut fixed_pos = fixed_pos;
    let mut i = 0;
    while i < ps.len() {
        let a = &ps[i];
        let rest = &ps[i + 1..];
        let strip_name = |fp: bool, a: NamedArg<a::Pattern>| if fp { remove_name_unless_user_written(a) } else { a };
        if can_strip(to_keep, a) {
            if rest
                .iter()
                .take_while(|x| is_unnamed_hidden(x))
                .all(|x| can_strip(to_keep, x))
            {
                // `stripArgs False as`.
                fixed_pos = false;
                i += 1;
                continue;
            }
            // `goWild`.
            let mut w = a.clone();
            w.thing.thing = a::Pattern::WildP(Box::new(agda_syntax::info::PatInfo(
                agda_syntax::position::HasRange::range(&a.thing.thing),
            )));
            out.push(strip_name(fixed_pos, w));
        } else {
            let mut a2 = a.clone();
            a2.thing.thing = strip_pat(to_keep, &a.thing.thing, depth + 1)?;
            out.push(strip_name(fixed_pos, a2));
        }
        fixed_pos = true;
        i += 1;
    }
    Ok(out)
}

/// `canStrip a`.
fn can_strip(to_keep: &FxHashSet<a::name::NameId>, a: &NamedArg<a::Pattern>) -> bool {
    agda_syntax::common::not_visible(&a.info.hiding)
        && !matches!(a.info.origin, Origin::UserWritten | Origin::CaseSplit)
        && a.thing.name.as_ref().map(|n| n.origin) != Some(Origin::UserWritten)
        && var_or_dot(&a.thing.thing)
        && !match &a.thing.thing {
            a::Pattern::VarP(x) => to_keep.contains(&x.0.id),
            _ => false,
        }
}

/// `isUnnamedHidden x`.
fn is_unnamed_hidden(x: &NamedArg<a::Pattern>) -> bool {
    agda_syntax::common::not_visible(&x.info.hiding)
        && x.thing.name.is_none()
        && !matches!(x.thing.thing, a::Pattern::ProjP(_))
}

/// `varOrDot`.
fn var_or_dot(p: &a::Pattern) -> bool {
    match p {
        a::Pattern::VarP(_) | a::Pattern::WildP(_) | a::Pattern::DotP(_) => true,
        a::Pattern::ConP(cp) if cp.info.origin == ConOrigin::ConOSystem => {
            cp.info.lazy == agda_syntax::info::ConPatLazy::ConPatLazy
                || cp.args.iter().all(|a| var_or_dot(&a.thing.thing))
        }
        _ => false,
    }
}

/// `stripPat`.
fn strip_pat(to_keep: &FxHashSet<a::name::NameId>, p: &a::Pattern, depth: u32) -> TCM<a::Pattern> {
    if depth > MAX_DEPTH {
        return Err(ni("stripImplicits on a pattern nested too deeply"));
    }
    Ok(match p {
        a::Pattern::ConP(cp) => {
            let mut cp2 = (**cp).clone();
            cp2.args = strip_args(to_keep, true, &cp.args, depth + 1)?.into_boxed_slice();
            a::Pattern::ConP(Box::new(cp2))
        }
        a::Pattern::AsP(ap) => {
            let mut ap2 = (**ap).clone();
            ap2.pattern = strip_pat(to_keep, &ap.pattern, depth + 1)?;
            a::Pattern::AsP(Box::new(ap2))
        }
        a::Pattern::PatternSynP(_) => return Err(ni("stripImplicits on a pattern synonym (__IMPOSSIBLE__)")),
        // `A.WithP i p -> A.WithP i $ stripPat p`.
        a::Pattern::WithP(w) => {
            let mut w2 = (**w).clone();
            w2.pattern = strip_pat(to_keep, &w.pattern, depth + 1)?;
            a::Pattern::WithP(Box::new(w2))
        }
        // `A.RecP kwr i fs -> A.RecP kwr i $ map' (fmap stripPat) fs`.
        a::Pattern::RecP(rp) => {
            let mut rp2 = (**rp).clone();
            for fa in rp2.fields.iter_mut() {
                fa.expr = strip_pat(to_keep, &fa.expr, depth + 1)?;
            }
            a::Pattern::RecP(Box::new(rp2))
        }
        p => p.clone(),
    })
}

/// `varsBoundIn`: the variables a pattern binds.
fn vars_bound_in(p: &a::Pattern, out: &mut FxHashSet<a::name::NameId>, depth: u32) -> TCM<()> {
    if depth > MAX_DEPTH {
        return Err(ni("varsBoundIn on a pattern nested too deeply"));
    }
    match p {
        a::Pattern::VarP(x) => {
            out.insert(x.0.id);
        }
        a::Pattern::AsP(ap) => {
            out.insert(ap.name.0.id);
            vars_bound_in(&ap.pattern, out, depth + 1)?;
        }
        a::Pattern::ConP(cp) => {
            for a in cp.args.iter() {
                vars_bound_in(&a.thing.thing, out, depth + 1)?;
            }
        }
        a::Pattern::DefP(dp) => {
            for a in dp.args.iter() {
                vars_bound_in(&a.thing.thing, out, depth + 1)?;
            }
        }
        a::Pattern::WithP(w) => vars_bound_in(&w.pattern, out, depth + 1)?,
        // `foldAPattern` goes into a record pattern's fields.
        a::Pattern::RecP(rp) => {
            for fa in rp.fields.iter() {
                vars_bound_in(&fa.expr, out, depth + 1)?;
            }
        }
        _ => {}
    }
    Ok(())
}

/// `blank bound p`: in each dot pattern, a variable the patterns do not
/// bind becomes `_`.
fn blank_pattern(bound: &FxHashSet<a::name::NameId>, p: &mut a::Pattern, depth: u32) -> TCM<()> {
    if depth > MAX_DEPTH {
        return Err(ni("blankDots on a pattern nested too deeply"));
    }
    match p {
        a::Pattern::DotP(dp) => {
            let e = std::mem::replace(&mut dp.expr, a::Expr::Underscore(Box::new(agda_syntax::info::MetaInfo::empty())));
            dp.expr = blank_expr(bound, e)?;
        }
        a::Pattern::ConP(cp) => {
            for a in cp.args.iter_mut() {
                blank_pattern(bound, &mut a.thing.thing, depth + 1)?;
            }
        }
        a::Pattern::DefP(dp) => {
            for a in dp.args.iter_mut() {
                blank_pattern(bound, &mut a.thing.thing, depth + 1)?;
            }
        }
        a::Pattern::AsP(ap) => blank_pattern(bound, &mut ap.pattern, depth + 1)?,
        a::Pattern::WithP(w) => blank_pattern(bound, &mut w.pattern, depth + 1)?,
        // `A.RecP kwr i fs -> A.RecP kwr i $ blank bound fs`.
        a::Pattern::RecP(rp) => {
            for fa in rp.fields.iter_mut() {
                blank_pattern(bound, &mut fa.expr, depth + 1)?;
            }
        }
        _ => {}
    }
    Ok(())
}

/// `blank bound e` (`BlankVars Expr`): a variable not in `bound` (extended
/// under each binder of `e`) becomes `_`.
pub(crate) fn blank_expr(bound: &FxHashSet<a::name::NameId>, e: a::Expr) -> TCM<a::Expr> {
    {
        {
            // `BlankVars Expr` extends `bound` under each binder.  Names are
            // unique, so adding every binder of the expression up front is
            // the same as adding each under its own scope.
            let mut unsupported = false;
            let mut inner: Vec<a::name::NameId> = Vec::new();
            agda_syntax::abstract_syntax::views::ExprLike::fold_expr(&e, &mut |e: &a::Expr| {
                match e {
                    a::Expr::Lam(l) => match &l.binding {
                        a::LamBinding::DomainFree(df) => inner.push(df.binder.thing.thing.name.0.id),
                        a::LamBinding::DomainFull(tb) => match &**tb {
                            a::TypedBinding::TBind(t) => {
                                inner.extend(t.names.iter().map(|b| b.thing.thing.name.0.id))
                            }
                            a::TypedBinding::TLet(_) => unsupported = true,
                        },
                    },
                    a::Expr::Pi(p) => {
                        for tb in p.telescope.iter() {
                            match tb {
                                a::TypedBinding::TBind(t) => {
                                    inner.extend(t.names.iter().map(|b| b.thing.thing.name.0.id))
                                }
                                a::TypedBinding::TLet(_) => unsupported = true,
                            }
                        }
                    }
                    a::Expr::Let(_) | a::Expr::ExtendedLam(_) | a::Expr::Generalized(_) => {
                        unsupported = true
                    }
                    _ => {}
                }
            });
            if unsupported {
                return Err(ni("blanking variables under a let, extended lambda or generalisation"));
            }
            let mut bound = bound.clone();
            bound.extend(inner);
            let bound = &bound;
            Ok(agda_syntax::abstract_syntax::views::ExprLike::map_expr(e, &mut |s| match s {
                a::Expr::Var(x) if !bound.contains(&x.id) => {
                    a::Expr::Underscore(Box::new(agda_syntax::info::MetaInfo::empty()))
                }
                s => s,
            }))
        }
    }
}

/// `inTopContext $ addContext tel $ prettyAUnqualify cl`, `decorate`d, with
/// `tel = lookupSection (qnameModule f)` and the hole's scope.
fn print_clause(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::QNameId,
    scope: &std::rc::Rc<ScopeInfo>,
    opts: PrintOptions,
    ps: &mut PrintState,
    tel: &crate::syntax_internal::Telescope,
    lhs: &[NamedArg<a::Pattern>],
    rhs: Option<&a::RHS>,
    ell: &agda_syntax::common::ExpandedEllipsis,
) -> TCM<String> {
    use agda_syntax::common::pretty::{render_style, sep, text, Pretty, Style};
    let fq = tc.st.terms.qname(f).clone();
    // "don't shadow the names in this telescope": the module parameters'
    // names, fresh and not in scope (`addContext` of a telescope).
    let ctx: Vec<a::Name> = tel
        .entries
        .iter()
        .map(|e| {
            let s = real_name(e.name);
            let mut x = ps.supply.fresh_name(agda_syntax::position::Range::None, &s);
            x.map_concrete(agda_syntax::concrete::name::LensInScope::set_not_in_scope);
            x
        })
        .collect();
    let builtins = a2c_builtins_of(tc.st);
    let mut a2c = AbsToCon::make_env(scope.clone(), ctx, builtins, opts.unicode, &mut ps.concrete_names);
    if opts.print_pattern_synonyms {
        a2c.set_pattern_syns(&tc.st.pattern_syns);
    }
    a2c.hidden_argument_puns = opts.hidden_argument_puns;
    a2c.set_unqualify_out_of_scope(true);
    // `C.LHS (reintroduceEllipsis (lhsEllipsis i) lhs) [] []`.
    let clhs = reintroduce_ellipsis(ell, a2c.lhs(&fq, lhs)?)?;
    let lhs_doc = clhs.pretty();
    let doc = match rhs {
        None => lhs_doc,
        Some(a::RHS::RHS(r)) => {
            let ce = match &r.concrete {
                Some(c) => (**c).clone(),
                None => a2c.expr_top(&r.expr)?,
            };
            sep([lhs_doc, text("=").beside_sp(ce.pretty())])
        }
        Some(a::RHS::AbsurdRHS) => lhs_doc,
        Some(_) => return Err(ni("Cmd_make_case on a clause with a with or rewrite right-hand side")),
    };
    Ok(render_style(Style::one_line(), &doc))
}

/// `prettyTCM $ NamedClause f True $ empty { clauseTel = tel,
/// namedClausePats = ps }` (`Pretty/Warning.hs:166`, `CoverageIssue`'s
/// `display`), in the top context the coverage checker runs in
/// (`unsafeInTopContext`, `Coverage.hs:124`): `prettyA <=< reify`
/// (`Pretty.hs:280`).  The clause has no body, so its right-hand side is
/// `AbsurdRHS`, which prints nothing.  `n_params` is `nfv`, the parameters of
/// `f`'s module that lead the patterns.
#[allow(clippy::too_many_arguments)]
pub(crate) fn pretty_missing_clause(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::QNameId,
    scope: &std::rc::Rc<ScopeInfo>,
    opts: PrintOptions,
    ps: &mut PrintState,
    n_params: usize,
    tel: &crate::syntax_internal::Telescope,
    pats: &[NamedArg<crate::syntax_internal::DeBruijnPattern>],
) -> TCM<agda_syntax::common::pretty::Doc> {
    use agda_syntax::common::pretty::Pretty;
    let (h, lhs) = reify_bodiless_clause(tc, f, scope, &FxHashMap::default(), opts, ps, n_params, tel, pats)?;
    let hq = tc.st.terms.qname(h).clone();
    let builtins = a2c_builtins_of(tc.st);
    let mut a2c = AbsToCon::make_env(scope.clone(), Vec::new(), builtins, opts.unicode, &mut ps.concrete_names);
    if opts.print_pattern_synonyms {
        a2c.set_pattern_syns(&tc.st.pattern_syns);
    }
    a2c.hidden_argument_puns = opts.hidden_argument_puns;
    a2c.refuse_metas = true;
    Ok(a2c.lhs(&hq, &lhs)?.pretty())
}

#[allow(dead_code)]
fn _unused(_: Arg<()>, _: Hiding, _: Tier, _: Type) {}

/* ---------------------------------------------------------------------- */
/* reifyDisplayFormP, for with-functions                                  */
/* ---------------------------------------------------------------------- */

/// Is `f` a with-function (`with-N`)?
fn is_with_function_name(tc: &Tc<'_>, f: crate::syntax_internal::QNameId) -> bool {
    tc.st.terms.qname(f).name.concrete.to_string().starts_with("with-")
}

/// `reifyDisplayFormP f ps wps` (`InternalToAbstract.hs`), where the only
/// display forms a left-hand side can meet are the with-functions' own
/// (`withDisplayForm`): `f`'s form is matched against `f 0 1 … |ps|-1`,
/// `displayLHS` turns the instantiated display term back into patterns,
/// and the parent is tried in turn.  A name with any other display form
/// refuses, since upstream would try that form too.
fn reify_display_form_p(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::QNameId,
    ps: Vec<NamedArg<a::Pattern>>,
    wps: Vec<NamedArg<a::Pattern>>,
    depth: u32,
) -> TCM<(crate::syntax_internal::QNameId, Vec<NamedArg<a::Pattern>>)> {
    use super::display_form::DElim;
    if depth > MAX_DEPTH {
        return Err(ni("reifyDisplayFormP through too many with-functions"));
    }
    // `displayForm` keeps a match only if it is `wellScoped`: "all names in
    // d should be in scope" (DisplayForm.hs:104).  The form of a module
    // application whose copy is not in the hole's scope is therefore never
    // the answer, whether or not it matches; any other is not tried here.
    let wf = tc.st.display.as_deref().and_then(|d| d.with_forms.get(&f).cloned());
    let lhs_scope = tc.st.display.as_deref().and_then(|d| d.lhs_scope.clone());
    let other = tc.st.pragma_display.forms.get(&f).is_some_and(|v| {
        v.iter().any(|df| {
            if !df.app {
                return true;
            }
            let head = match tc.st.terms.term(df.form.rhs()) {
                crate::syntax_internal::Term::Def(q, _) => q,
                crate::syntax_internal::Term::Con(c, _, _) => tc.st.terms.con_head(c).name,
                _ => return true,
            };
            let qn = tc.st.terms.qname(head);
            !lhs_scope.as_deref().is_some_and(|s| {
                s.inverse_scope_lookup_name_(
                    agda_syntax::scope::base::AllowAmbiguousNames::AmbiguousConProjs,
                    qn,
                )
                .is_empty()
            })
        })
    });
    if other {
        return Err(ni("reifyDisplayFormP on a name with a display form"));
    }
    let Some(wf) = wf else {
        if is_with_function_name(tc, f) {
            return Err(ni("reifyDisplayFormP on a with-function whose display form was not made"));
        }
        // `fallback = return (f, ps ++ wps)`.
        let mut out = ps;
        out.extend(wps);
        return Ok((f, out));
    };
    let arity = wf.arity as usize;
    // `matchDisplayForm`: the form's left-hand side is `arity` distinct
    // variables, so it matches iff there are that many eliminations; the
    // rest are appended (`applyE`) to the `DWithApp`.
    if ps.len() < arity {
        return Err(ni("reifyDisplayFormP: a with-function applied to fewer patterns than its display form"));
    }
    // `okDisplayForm (DWithApp d ds es)`: `okToDropE` of the appended
    // eliminations (`notVisible`, and each is a variable), and `okDElim`
    // of the parent's.
    let extra: Vec<NamedArg<a::Pattern>> = ps[arity..].to_vec();
    if extra.iter().any(|p| agda_syntax::common::visible(&p.info.hiding)) {
        return Err(ni("reifyDisplayFormP: a with display form that is not a valid left-hand side"));
    }
    if !wf.tqs.iter().all(|e| match e {
        DElim::Proj(..) => true,
        DElim::Apply(_, t) => ok_display_term(t),
    }) {
        return Err(ni("reifyDisplayFormP: a with display form that is not a valid left-hand side"));
    }
    // `displayLHS ps d`, with `flattenWith`.
    let mut ps2: Vec<NamedArg<a::Pattern>> = Vec::with_capacity(wf.tqs.len());
    for e in &wf.tqs {
        ps2.push(match e {
            DElim::Proj(o, d) => {
                let q = tc.st.terms.qname(*d).clone();
                agda_syntax::common::default_named_arg(a::Pattern::ProjP(Box::new(a::pat::ProjP {
                    info: agda_syntax::info::pat_no_range(),
                    origin: *o,
                    name: a::AmbiguousQName::unambiguous(q),
                })))
            }
            DElim::Apply(info, t) => {
                let named = term_to_pat(tc, &wf, &ps, t, 0)?;
                Arg::new(subst_origin(info, t, &ps, wf.arity), named)
            }
        });
    }
    // `wps <- mapM (updateNamedArg (A.WithP empty) <.> elimToPat) es`, `es =
    // map (Apply . defaultArg) withArgs ++ appended`.
    let with_p = |mut np: NamedArg<a::Pattern>| {
        let p = std::mem::replace(
            &mut np.thing.thing,
            a::Pattern::WildP(Box::new(agda_syntax::info::pat_no_range())),
        );
        np.thing.thing = a::Pattern::WithP(Box::new(a::pat::WithP {
            info: agda_syntax::info::pat_no_range(),
            pattern: p,
        }));
        np
    };
    let mut wps2: Vec<NamedArg<a::Pattern>> = Vec::new();
    for &k in &wf.with_args {
        let named = ps[arity - 1 - k as usize].thing.clone();
        wps2.push(with_p(Arg::new(agda_syntax::common::default_arg_info(), named)));
    }
    for p in extra {
        wps2.push(with_p(p));
    }
    wps2.extend(wps);
    reify_display_form_p(tc, wf.parent, ps2, wps2, depth + 1)
}

/// `substWithOrigin` on an `Arg DisplayTerm` (`DisplayForm.hs`, #2590): a
/// pattern variable takes the origin of the pattern it is matched against
/// (the with-function's, e.g. `CaseSplit` for a revealed hidden variable),
/// unless the parent's argument was user-written.
fn subst_origin(
    info: &agda_syntax::common::ArgInfo,
    t: &super::display_form::DTerm,
    ps: &[NamedArg<a::Pattern>],
    arity: u32,
) -> agda_syntax::common::ArgInfo {
    let mut info = info.clone();
    if let super::display_form::DTerm::Var(k) = t {
        if info.origin != Origin::UserWritten {
            if let Some(p) = ps.get(arity as usize - 1 - *k as usize) {
                info.origin = p.info.origin;
            }
        }
    }
    info
}

/// `okDisplayTerm`, on what `patsToElims` makes.
fn ok_display_term(t: &super::display_form::DTerm) -> bool {
    use super::display_form::DTerm;
    match t {
        // `DTerm' v []` with `okTerm v`: a variable, or `wild` (a `Def` of a
        // no-name).
        DTerm::Var(_) | DTerm::Wild => true,
        DTerm::Lit(_) | DTerm::Def(..) => false,
        DTerm::Con(..) | DTerm::Dot(_) => true,
    }
}

/// `termToPat`: substitute the patterns `ps` into a display term.
fn term_to_pat(
    tc: &mut Tc<'_>,
    wf: &super::display_form::WithDisplay,
    ps: &[NamedArg<a::Pattern>],
    t: &super::display_form::DTerm,
    depth: u32,
) -> TCM<agda_syntax::common::Named_<a::Pattern>> {
    use super::display_form::DTerm;
    use agda_syntax::common::unnamed;
    if depth > MAX_DEPTH {
        return Err(ni("termToPat on a display term nested too deeply"));
    }
    let arity = wf.arity as usize;
    Ok(match t {
        // `termToPat (DTerm (I.Var n [])) = unArg $ ps !!! n`.
        DTerm::Var(k) => ps[arity - 1 - *k as usize].thing.clone(),
        // `termToPat (DTerm (I.Def _ []))`, `termToPat (DDef _ [])`.
        DTerm::Wild => unnamed(a::Pattern::WildP(Box::new(agda_syntax::info::pat_no_range()))),
        DTerm::Def(_, args) if args.is_empty() => {
            unnamed(a::Pattern::WildP(Box::new(agda_syntax::info::pat_no_range())))
        }
        DTerm::Def(..) => return Err(ni("termToPat of a definition pattern in a with display form")),
        DTerm::Lit(l) => {
            let l = tc.st.terms.literal(*l).into_owned();
            unnamed(a::Pattern::LitP(Box::new(a::pat::LitP {
                info: agda_syntax::info::pat_no_range(),
                literal: l,
            })))
        }
        // `termToPat (DCon c ci vs) = tryRecPFromConP =<< A.ConP …`.
        DTerm::Con(c, co, args) => {
            let x = tc.st.terms.con_head(*c).name;
            let data = match tc.st.def_id(x).and_then(|d| tc.st.definition(d)).map(|d| &d.the_def) {
                Some(Defn::Constructor(cd)) => cd.data_name,
                _ => return Err(ni("termToPat of a constructor without a definition")),
            };
            if let Some(Defn::Record(r)) = tc.st.def_id(data).and_then(|d| tc.st.definition(d)).map(|d| &d.the_def) {
                if !r.named_con || *co == ConOrigin::ConORec {
                    return Err(ni("reifying a record pattern (tryRecPFromConP)"));
                }
            }
            let mut aps = Vec::with_capacity(args.len());
            for (info, u) in args {
                let named = term_to_pat(tc, wf, ps, u, depth + 1)?;
                aps.push(Arg::new(subst_origin(info, u, ps, wf.arity), named));
            }
            let q = tc.st.terms.qname(x).clone();
            unnamed(a::Pattern::ConP(Box::new(a::pat::ConP {
                info: agda_syntax::info::ConPatInfo {
                    origin: *co,
                    info: agda_syntax::info::pat_no_range(),
                    lazy: agda_syntax::info::ConPatLazy::ConPatEager,
                },
                name: a::AmbiguousQName::unambiguous(q),
                args: aps.into_boxed_slice(),
            })))
        }
        // `termToPat (DDot' v es) = A.DotP <$> termToExpr v`.
        DTerm::Dot(v) => {
            let e = term_to_expr(tc, wf, ps, *v, depth + 1)?;
            unnamed(a::Pattern::DotP(Box::new(a::pat::DotP {
                info: agda_syntax::info::pat_no_range(),
                expr: e,
            })))
        }
    })
}

/// `termToExpr`, for a dot pattern's term in the parent's context: its
/// variables go through `rho` to the form's context, and from there to
/// the patterns `ps`.
fn term_to_expr(
    tc: &mut Tc<'_>,
    wf: &super::display_form::WithDisplay,
    ps: &[NamedArg<a::Pattern>],
    v: crate::syntax_internal::TermId,
    depth: u32,
) -> TCM<a::Expr> {
    use crate::syntax_internal::Elim;
    if depth > MAX_DEPTH {
        return Err(ni("termToExpr on a term nested too deeply"));
    }
    let v = crate::reduce::instantiate(tc, v)?;
    let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
    let head = match tc.st.terms.view(v) {
        Term::Con(c, _, _) => {
            let x = tc.st.terms.con_head(c).name;
            a::Expr::Con(Box::new(a::AmbiguousQName::unambiguous(tc.st.terms.qname(x).clone())))
        }
        Term::Def(f, _) => a::Expr::def(tc.st.terms.qname(f).clone()),
        Term::Var(i, _) => {
            let Some(Some(k)) = wf.ren.get(i as usize) else {
                return Err(ni("termToExpr of a variable the with-function dropped"));
            };
            let n = wf.arity as usize - 1 - *k as usize;
            let Some(p) = ps.get(n) else {
                return Err(ni("termToExpr of a variable outside the patterns"));
            };
            a::pattern::pattern_to_expr(p.thing.thing.clone())
        }
        _ => return Ok(super::reify::underscore()),
    };
    let mut e = head;
    for el in es {
        let Elim::Apply(info, u) = el else {
            return Err(ni("termToExpr of a projection or path application"));
        };
        let info = tc.st.terms.arg_info(info).clone();
        let a = term_to_expr(tc, wf, ps, u, depth + 1)?;
        e = super::reify::app(e, Arg::new(info, agda_syntax::common::unnamed(a)));
    }
    Ok(e)
}

/// `reintroduceEllipsis` (`Syntax/Concrete/Pattern.hs`).
fn reintroduce_ellipsis(
    ell: &agda_syntax::common::ExpandedEllipsis,
    p: agda_syntax::concrete::Pattern,
) -> TCM<agda_syntax::concrete::Pattern> {
    use agda_syntax::common::ExpandedEllipsis;
    use agda_syntax::concrete::Pattern as CP;
    let ExpandedEllipsis::ExpandedEllipsis { range, with_args } = ell else {
        return Ok(p);
    };
    let args = pattern_app_view(p.clone())?;
    if !args.iter().any(|a| matches!(a.thing.thing, CP::WithP(..))) {
        return Ok(p);
    }
    // `splitEllipsis k`.
    let mut k = *with_args;
    let mut cut = args.len();
    for (j, a) in args.iter().enumerate() {
        if matches!(a.thing.thing, CP::WithP(..)) {
            if k == 0 {
                cut = j;
                break;
            }
            k -= 1;
        }
    }
    let mut it = args.into_iter();
    let Some(hd) = it.next() else { return Err(ni("reintroduceEllipsis of an empty pattern")) };
    let rest: Vec<_> = it.collect();
    if cut == 0 {
        return Err(ni("reintroduceEllipsis with the head a with-pattern (__IMPOSSIBLE__)"));
    }
    let (core_args, wargs) = rest.split_at(cut - 1);
    let mut core = hd.thing.thing;
    for a in core_args {
        core = CP::AppP(Box::new(agda_syntax::concrete::AppP { fun: core, arg: a.clone() }));
    }
    let mut out = CP::EllipsisP(range.clone(), Some(Box::new(core)));
    for a in wargs {
        out = CP::AppP(Box::new(agda_syntax::concrete::AppP { fun: out, arg: a.clone() }));
    }
    Ok(out)
}

/// `patternAppView`.
fn pattern_app_view(
    p: agda_syntax::concrete::Pattern,
) -> TCM<Vec<NamedArg<agda_syntax::concrete::Pattern>>> {
    use agda_syntax::concrete::Pattern as CP;
    Ok(match p {
        CP::AppP(b) => {
            let b = *b;
            let mut v = pattern_app_view(b.fun)?;
            v.push(b.arg);
            v
        }
        CP::OpAppP(r, b) => {
            let b = *b;
            let mut v = vec![agda_syntax::common::default_named_arg(CP::IdentP(true, Box::new(b.name)))];
            let _ = r;
            v.extend(b.args.into_iter());
            v
        }
        CP::ParenP(_, q) => pattern_app_view(*q)?,
        CP::RawAppP(..) => return Err(ni("patternAppView of an unparsed pattern (__IMPOSSIBLE__)")),
        p => vec![agda_syntax::common::default_named_arg(p)],
    })
}

/// `anyEllipsisVar f cl xs`: does a split variable sit under the ellipsis?
fn any_ellipsis_var(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::QNameId,
    cl: &a::SpineClause,
    xs: &[a::name::NameId],
) -> TCM<bool> {
    Ok(match ellipsis_bound(tc, f, cl)? {
        None => false,
        Some((pre, _)) => xs.iter().any(|x| pre.contains(x)),
    })
}

/// The variables bound before and after the ellipsis of the clause's
/// (display-form rewritten) patterns, `C.splitEllipsis k ps'`; `None` with
/// no ellipsis.
#[allow(clippy::type_complexity)]
fn ellipsis_bound(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::QNameId,
    cl: &a::SpineClause,
) -> TCM<Option<(FxHashSet<a::name::NameId>, FxHashSet<a::name::NameId>)>> {
    use agda_syntax::common::ExpandedEllipsis;
    let ExpandedEllipsis::ExpandedEllipsis { with_args, .. } = &cl.lhs.info.ellipsis else {
        return Ok(None);
    };
    let (_, ps) = reify_display_form_p(tc, f, cl.lhs.pats.to_vec(), Vec::new(), 0)?;
    let mut k = *with_args;
    let mut in_pre = true;
    let mut pre = FxHashSet::default();
    let mut post = FxHashSet::default();
    for p in ps {
        if in_pre && matches!(p.thing.thing, a::Pattern::WithP(_)) {
            if k == 0 {
                in_pre = false;
            } else {
                k -= 1;
            }
        }
        vars_bound_in(&p.thing.thing, if in_pre { &mut pre } else { &mut post }, 0)?;
    }
    Ok(Some((pre, post)))
}

/// Is any with-function on `f`'s display-form chain [unfaithful]
/// (super::display_form::WithDisplay::unfaithful)?
fn chain_unfaithful(tc: &Tc<'_>, f: crate::syntax_internal::QNameId) -> bool {
    let mut f = f;
    for _ in 0..MAX_DEPTH {
        let Some(w) = tc.st.display.as_deref().and_then(|d| d.with_forms.get(&f)) else {
            return false;
        };
        if w.unfaithful {
            return true;
        }
        f = w.parent;
    }
    true
}

/// For an [unfaithful](super::display_form::WithDisplay::unfaithful)
/// with-function: the printed clause must hide the parent's patterns behind
/// the ellipsis, and every split variable must be bound after it (so
/// `anyEllipsisVar`, which reads the hidden patterns, cannot differ).
fn check_faithful_enough(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::QNameId,
    cl: &a::SpineClause,
    ell: &agda_syntax::common::ExpandedEllipsis,
    split: &[a::name::NameId],
) -> TCM<()> {
    if !chain_unfaithful(tc, f) {
        return Ok(());
    }
    let refuse = || {
        Err(ni(
            "Cmd_make_case in a with-function whose parent has a user-written dotted variable \
             (stripWithClausePatterns keeps it; this port's with-functions are built without \
             pattern origins)",
        ))
    };
    if matches!(ell, agda_syntax::common::ExpandedEllipsis::NoEllipsis) {
        return refuse();
    }
    match ellipsis_bound(tc, f, cl)? {
        Some((_, post)) if split.iter().all(|x| post.contains(x)) => Ok(()),
        _ => refuse(),
    }
}
