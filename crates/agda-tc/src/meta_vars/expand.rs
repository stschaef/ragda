//! `expandProjectedVars` (`MetaVars.hs:1547-1640`) and the eta-contraction it
//! runs first: `reduceAndEtaContract`, `EtaContract.hs`'s `etaLam`, and
//! `Records.hs`'s `etaContractRecord` and `expandRecordVar`.
//!
//! `assign` calls this between its preliminary checks and the occurs check:
//!
//! ```haskell
//! -- Normalise and eta contract the arguments to the meta. These are
//! -- usually small, and simplifying might let us instantiate more metas.
//! -- Also, try to expand away projected vars in meta args.
//! expandProjectedVars args (v, target) $ \ args (v, target) -> do …
//! ```
//!
//! Without it, `_X (λ z → x (fst z , snd z)) =?= x` (`Succeed/
//! EtaContractToMillerPattern`) and `X (proj₁ x , proj₁ y) =?= proj₁ x`
//! (`Succeed/Issue1316`) are outside the pattern fragment and stay postponed,
//! where upstream solves them.
//!
//! # Deviations from the Haskell original
//!
//! * **Iterative.**  `reduceAndEtaContract` recurses under lambdas and into
//!   eta-record constructors; here that is an explicit frame stack.
//! * **One context switch for the whole loop.**  Upstream's
//!   `etaExpandProjectedVar` enters `unsafeInTopContext $ addContext delta`
//!   once per expanded variable and continues inside.  Here each expansion is
//!   computed against an explicit telescope (the current context, then each
//!   successive `Δ`), and the continuation is entered once, in the final `Δ`.
//!   The telescopes and substitutions are the same; only the nesting differs.
//!   The context is entered with [`Tc::in_top_context`], whose checkpoint is
//!   the root rather than the stale one upstream's `unsafeInTopContext` keeps;
//!   the continuation only builds terms in `Δ` and solves `x` with a closed
//!   instantiation, so the checkpoint is never consulted.
//! * **A `NoAbs` lambda is not contracted.**  Upstream's `underAbstraction_`
//!   enters a `NoAbs` without binding anything and `etaLam` then rebuilds
//!   `Lam i (Abs x b)` — reading the body's `var 0`, which is a variable of
//!   the *enclosing* context, as the bound one.  The body is still reduced and
//!   contracted, and the `NoAbs` is put back as it was: a matchable `Lam` arg,
//!   so `inverse_subst` refuses it, which is the conservative outcome.

use crate::monad::base::{Tc, TCM};
use crate::syntax_internal::{
    Abs, AbsKind, ArgInfoId, ConHeadId, Elim, Telescope, TeleEntry, Term, TermId, Tier,
};
use crate::syntax_internal::QNameId;
use agda_syntax::common::ConOrigin;

/// One spine argument: its `ArgInfo` and the term.
pub type MetaArg = (ArgInfoId, TermId);

/* -------------------------------------------------------------------------- */
/* reduceAndEtaContract                                                       */
/* -------------------------------------------------------------------------- */

enum Frame {
    Visit(TermId),
    /// Rebuild `Lam info (Abs name kind _)` from the top of the value stack.
    Lam(ArgInfoId, Abs<()>),
    /// `etaContractRecord` over the last `infos.len()` values.
    Con {
        con: ConHeadId,
        ci: ConOrigin,
        infos: Vec<ArgInfoId>,
    },
}

/// `instance ReduceAndEtaContract Term`:
///
/// ```haskell
/// reduceAndEtaContract u = do
///   u <- reduce u
///   case u of
///     Lam ai bAbs -> underAbstraction_ bAbs $ \b ->
///       etaLam ai (absName bAbs) =<< reduceAndEtaContract b
///     Con c ci es -> etaCon c ci es $ \ r c ci args -> do
///       args <- reduceAndEtaContract args
///       etaContractRecord r c ci args
///     v -> return v
/// ```
pub fn reduce_and_eta_contract(tc: &mut Tc<'_>, t: TermId) -> TCM<TermId> {
    let mut stack = vec![Frame::Visit(t)];
    let mut values: Vec<TermId> = Vec::new();
    while let Some(f) = stack.pop() {
        match f {
            Frame::Visit(t) => {
                let u = crate::reduce::reduce(tc, t)?;
                match tc.st.terms.view(u) {
                    Term::Lam(info, b) => {
                        stack.push(Frame::Lam(
                            info,
                            Abs {
                                name: b.name,
                                kind: b.kind,
                                body: (),
                            },
                        ));
                        stack.push(Frame::Visit(b.body));
                    }
                    Term::Con(c, ci, _) if eta_record_of_con(tc, c).is_some() => {
                        let es: Vec<Elim> = tc.st.terms.spine(u).to_vec();
                        // `let Just args = allApplyElims es`: a record
                        // constructor is never projected or path-applied.
                        let Some(args) = crate::conversion::all_apply_elims(&es) else {
                            values.push(u);
                            continue;
                        };
                        stack.push(Frame::Con {
                            con: c,
                            ci,
                            infos: args.iter().map(|(i, _)| *i).collect(),
                        });
                        // Left to right onto the value stack.
                        for (_, a) in args.iter().rev() {
                            stack.push(Frame::Visit(*a));
                        }
                    }
                    _ => values.push(u),
                }
            }
            Frame::Lam(info, b) => {
                let body = values.pop().expect("a lambda body was computed");
                let r = match b.kind {
                    AbsKind::Abs => eta_lam(tc, info, b.name, body),
                    // See the module header.
                    AbsKind::NoAbs => tc.st.terms.lam(
                        Tier::Scratch,
                        info,
                        Abs {
                            name: b.name,
                            kind: AbsKind::NoAbs,
                            body,
                        },
                    ),
                };
                values.push(r);
            }
            Frame::Con { con, ci, infos } => {
                let n = infos.len();
                let vs = values.split_off(values.len() - n);
                let args: Vec<MetaArg> = infos.into_iter().zip(vs).collect();
                let r = eta_contract_record(tc, con, ci, &args);
                values.push(r);
            }
        }
    }
    Ok(values.pop().expect("reduce_and_eta_contract produced a value"))
}

/// `etaCon`'s test: the eta record a constructor builds, if any.
fn eta_record_of_con(tc: &Tc<'_>, c: ConHeadId) -> Option<QNameId> {
    let name = tc.st.terms.con_head(c).name;
    let d = tc.st.def_id(name).and_then(|i| tc.st.definition(i))?;
    let crate::monad::state::Defn::Constructor(cd) = &d.the_def else {
        return None;
    };
    let r = cd.data_name;
    crate::conversion::is_eta_record(tc, r).then_some(r)
}

/// `isVar0`, `EtaContract.hs:118-129`, with `--type-in-type` irrelevant: the
/// level case recurses through `Level (Max 0 [Plus 0 l])` regardless.
fn is_var0(tc: &mut Tc<'_>, mut v: TermId) -> bool {
    loop {
        match tc.st.terms.view(v) {
            Term::Var(0, _) => return tc.st.terms.spine(v).is_empty(),
            Term::Level(l) => {
                let lv = tc.st.terms.level(l);
                let ps = tc.st.terms.level_plus(l);
                match ps {
                    [p] if lv.constant == 0 && p.n == 0 => v = p.atom,
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
}

/// `etaLam i x b`: contract `λ x → u x` to `u` when `x` is not free in `u`
/// and the binder and the argument agree on hiding and modality.
///
/// `binAppView`: only a `Var`, a `Def` or a *data* constructor application
/// whose last elimination is an `Apply` is an application; a record
/// constructor is never contracted ("\ x -> s , x", issue 889).
fn eta_lam(tc: &mut Tc<'_>, info: ArgInfoId, name: agda_utils::Symbol, body: TermId) -> TermId {
    let fallback = |tc: &mut Tc<'_>| {
        tc.st.terms.lam(
            Tier::Scratch,
            info,
            Abs {
                name,
                kind: AbsKind::Abs,
                body,
            },
        )
    };
    let node = tc.st.terms.view(body);
    match node {
        Term::Var(..) | Term::Def(..) => {}
        Term::Con(c, _, _) => {
            if !matches!(
                tc.st.terms.con_head(c).data_record,
                agda_syntax::common::DataOrRecord::IsData
            ) {
                return fallback(tc);
            }
        }
        _ => return fallback(tc),
    }
    let es: Vec<Elim> = tc.st.terms.spine(body).to_vec();
    let Some((Elim::Apply(ainfo, v), init)) = es.split_last().map(|(l, i)| (*l, i)) else {
        return fallback(tc);
    };
    let u = match node {
        Term::Var(i, _) => tc.st.terms.var(Tier::Scratch, i, init),
        Term::Def(f, _) => tc.st.terms.def(Tier::Scratch, f, init),
        Term::Con(c, ci, _) => tc.st.terms.con(Tier::Scratch, c, ci, init),
        _ => return fallback(tc),
    };
    let (bi, ai) = (
        tc.st.terms.arg_info(info).clone(),
        tc.st.terms.arg_info(ainfo).clone(),
    );
    if is_var0(tc, v)
        && agda_syntax::common::same_hiding(&bi, &ai)
        && agda_syntax::common::same_modality(&bi, &ai)
        && !crate::free::free_in(&mut tc.st.terms, 0, &u)
    {
        // `strengthen impossible u`.
        let rho = crate::substitute::strengthen_s(
            &mut tc.st.terms,
            1,
            crate::substitute::id_s(),
        );
        crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, u)
    } else {
        fallback(tc)
    }
}

/// `all (a ==) as` (`Records.hs:819`): upstream's syntactic `Eq Term`
/// (`conversion::same_term_upto_spelling`).
fn same_term(tc: &mut Tc<'_>, a: TermId, b: TermId) -> bool {
    crate::conversion::same_term_upto_spelling(tc, a, b)
}

/// `etaContractRecord r c ci args` (`Records.hs:794-838`): `c (t .f₁) … (t
/// .fₙ)` is `t`.
fn eta_contract_record(
    tc: &mut Tc<'_>,
    c: ConHeadId,
    ci: ConOrigin,
    args: &[MetaArg],
) -> TermId {
    let fallback = |tc: &mut Tc<'_>| {
        let es: Vec<Elim> = args.iter().map(|(i, t)| Elim::Apply(*i, *t)).collect();
        tc.st.terms.con(Tier::Scratch, c, ci, &es)
    };
    // `if all (not . usableModality) args then fallBack`.
    if args
        .iter()
        .all(|(i, _)| !agda_syntax::common::usable_modality(tc.st.terms.arg_info(*i)))
    {
        return fallback(tc);
    }
    let name = tc.st.terms.con_head(c).name;
    let Some(fields) = super::record_fields(tc, name) else {
        return fallback(tc);
    };
    // `LT -> fallBack` (not fully applied); `GT -> fallBack` (#7564).
    if args.len() != fields.len() {
        return fallback(tc);
    }
    let mut first: Option<TermId> = None;
    let mut rest: Vec<TermId> = Vec::new();
    for ((ai, a), f) in args.iter().zip(fields.iter()) {
        // `(Irrelevant{}, _) -> Just Nothing`: skip irrelevant fields.
        if agda_syntax::common::is_irrelevant(tc.st.terms.arg_info(*ai)) {
            continue;
        }
        // `hasElims`: `Var`, `Def` and `MetaV` only.
        let node = tc.st.terms.view(*a);
        if !matches!(node, Term::Var(..) | Term::Def(..) | Term::MetaV(..)) {
            return fallback(tc);
        }
        let es: Vec<Elim> = tc.st.terms.spine(*a).to_vec();
        let Some((Elim::Proj(_, g), init)) = es.split_last().map(|(l, i)| (*l, i)) else {
            return fallback(tc);
        };
        if g != f.thing {
            return fallback(tc);
        }
        let h = match node {
            Term::Var(i, _) => tc.st.terms.var(Tier::Scratch, i, init),
            Term::Def(d, _) => tc.st.terms.def(Tier::Scratch, d, init),
            Term::MetaV(m, _) => tc.st.terms.meta_v(Tier::Scratch, m, init),
            _ => return fallback(tc),
        };
        match first {
            None => first = Some(h),
            Some(_) => rest.push(h),
        }
    }
    let Some(a) = first else {
        // "just irrelevant terms".
        return fallback(tc);
    };
    for b in rest {
        if !same_term(tc, a, b) {
            return fallback(tc);
        }
    }
    a
}

/* -------------------------------------------------------------------------- */
/* noProjectedVar                                                             */
/* -------------------------------------------------------------------------- */

/// `noProjectedVar`: the first argument (left to right, depth first through
/// inductive record constructors, issue #1316) that is a variable under one or
/// more projections.  Returns the variable.
fn projected_var(tc: &mut Tc<'_>, args: &[MetaArg]) -> Option<u32> {
    let mut stack: Vec<TermId> = args.iter().rev().map(|(_, t)| *t).collect();
    while let Some(t) = stack.pop() {
        match tc.st.terms.view(t) {
            // `Var i es | qs@(_:_) <- takeWhileJust id $ map' isProjElim es`.
            Term::Var(i, _) => {
                if matches!(tc.st.terms.spine(t).first(), Some(Elim::Proj(..))) {
                    return Some(i);
                }
            }
            // `Con (ConHead _ IsRecord{} Inductive _) _ es | Just vs <-
            // allApplyElims es -> noProjectedVar vs`.
            Term::Con(c, _, _) => {
                let ch = tc.st.terms.con_head(c);
                let is_rec = matches!(
                    ch.data_record,
                    agda_syntax::common::DataOrRecord::IsRecord(_)
                );
                if is_rec && ch.inductive == agda_syntax::common::Induction::Inductive {
                    let es: Vec<Elim> = tc.st.terms.spine(t).to_vec();
                    if let Some(vs) = crate::conversion::all_apply_elims(&es) {
                        for (_, v) in vs.iter().rev() {
                            stack.push(*v);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    None
}

/* -------------------------------------------------------------------------- */
/* expandRecordVar                                                            */
/* -------------------------------------------------------------------------- */

/// `expandRecordVar i Γ = (Δ, σ, τ, Γ')`, keeping `Δ` and `τ` — all that
/// `etaExpandProjectedVar` uses (`Records.hs:556-622`).
///
/// Precondition: `Γ = Γ₁, x:R pars, Γ₂` with `|Γ₂| = i` and `R` an
/// eta-expandable record type with constructor `c` and fields `Γ'`.
/// Postcondition: `Δ = Γ₁, Γ', Γ₂[c Γ']` and `Δ ⊢ τ : Γ`.
fn expand_record_var(
    tc: &mut Tc<'_>,
    i: u32,
    gamma: &Telescope,
) -> TCM<Option<(Telescope, crate::syntax_internal::SubstId)>> {
    let n = gamma.len();
    let i = i as usize;
    if i >= n {
        return Ok(None);
    }
    let l = n - 1 - i;
    let entry = gamma.entries[l];
    let a = tc.st.terms.dom(entry.dom).value;
    // `isRecordType a`: blocked or not a record → `Nothing`.
    let ab = crate::reduce::whnf(tc, a)?;
    if matches!(ab, crate::syntax_internal::Blocked::Blocked(..)) {
        return Ok(None);
    }
    let a = *ab.value();
    let Term::Def(r, _) = tc.st.terms.view(a) else {
        return Ok(None);
    };
    let es: Vec<Elim> = tc.st.terms.spine(a).to_vec();
    let Some(pars) = crate::conversion::all_apply_elims(&es) else {
        return Ok(None);
    };
    // `isEtaRecordDef def`.
    if !crate::conversion::is_eta_record(tc, r) {
        return Ok(None);
    }
    let Some(d) = tc.st.def_id(r).and_then(|k| tc.st.definition(k)) else {
        return Ok(None);
    };
    let crate::monad::state::Defn::Record(rd) = &d.the_def else {
        return Ok(None);
    };
    let (con, fields, rtel) = (rd.con_head, rd.fields.clone(), rd.tel.clone());
    // `tel = _recTel def `apply` pars`: the field telescope at the parameters.
    let vs: Vec<TermId> = pars.iter().map(|(_, t)| *t).collect();
    let tel = if vs.is_empty() {
        rtel
    } else {
        if vs.len() > rtel.len() {
            return Ok(None);
        }
        crate::telescope::tele_apply_tele(&mut tc.st.terms, Tier::Scratch, &rtel, &vs)
    };
    let m = tel.len();
    if fields.len() != m {
        return Ok(None);
    }
    // `ys = zipWith' (\ f i -> f $> var i) fs $ downFrom m`;
    // `u = mkCon (_recConHead def) ConOSystem ys`.
    let ys: Vec<Elim> = fields
        .iter()
        .enumerate()
        .map(|(k, f)| {
            let info = tc.st.terms.intern_arg_info(f.info.clone());
            let v = tc.st.terms.var(Tier::Scratch, (m - 1 - k) as u32, &[]);
            Elim::Apply(info, v)
        })
        .collect();
    let u = tc.st.terms.con(Tier::Scratch, con, ConOrigin::ConOSystem, &ys);
    // `tau0 = consS u $ raiseS m`; `tau = liftS (size gamma2) tau0`.
    let raise = crate::substitute::raise_s(&mut tc.st.terms, m as u32);
    let tau0 = crate::substitute::cons_s(&mut tc.st.terms, u, raise);
    let gamma2 = Telescope {
        entries: gamma.entries[l + 1..].to_vec(),
    };
    let tau = crate::substitute::lift_s(&mut tc.st.terms, gamma2.len() as u32, tau0);
    // `delta = gamma1 ++ tel' ++ applySubst tau0 gamma2`.
    let gamma2 =
        crate::substitute::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, tau0, &gamma2);
    let mut entries: Vec<TeleEntry> = gamma.entries[..l].to_vec();
    entries.extend(tel.entries.iter().copied());
    entries.extend(gamma2.entries.iter().copied());
    Ok(Some((Telescope { entries }, tau)))
}

/* -------------------------------------------------------------------------- */
/* expandProjectedVars                                                        */
/* -------------------------------------------------------------------------- */

/// A bound on the expansion loop.  Each round removes a projected variable by
/// replacing it with its fields, so the loop terminates on its own; the bound
/// is the usual belt to the braces, and running out of it only means the
/// arguments are handed on as they are, which is what a failed expansion does.
const MAX_EXPANSIONS: usize = 1024;

/// `expandProjectedVars args v ret`:
///
/// ```haskell
/// expandProjectedVars args v ret = loop (args, v) where
///   loop (args, v) = do
///     args <- callByName $ reduceAndEtaContract args
///     let done = ret args v
///     case noProjectedVar args of
///       Right ()              -> done
///       Left (ProjectedVar i _) -> etaExpandProjectedVar i (args, v) done loop
/// ```
///
/// `k` runs with the final arguments and right-hand side, in the context they
/// live in: the current one if nothing was expanded, `Δ` otherwise.
pub fn expand_projected_vars<R>(
    tc: &mut Tc<'_>,
    args: &[MetaArg],
    v: TermId,
    k: impl FnOnce(&mut Tc<'_>, Vec<MetaArg>, TermId) -> TCM<R>,
) -> TCM<R> {
    let mut args: Vec<MetaArg> = args.to_vec();
    let mut v = v;
    let mut ctx: Option<Telescope> = None;
    for _ in 0..MAX_EXPANSIONS {
        for a in args.iter_mut() {
            a.1 = reduce_and_eta_contract(tc, a.1)?;
        }
        let Some(i) = projected_var(tc, &args) else {
            break;
        };
        // `etaExpandProjectedVar i (args, v) done loop`: `done` (the `fail`
        // continuation) when the variable's type is not an eta record.
        let gamma = match &ctx {
            Some(t) => t.clone(),
            None => tc.context_telescope(),
        };
        let Some((delta, tau)) = expand_record_var(tc, i, &gamma)? else {
            break;
        };
        for a in args.iter_mut() {
            a.1 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, tau, a.1);
        }
        v = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, tau, v);
        ctx = Some(delta);
    }
    match ctx {
        None => k(tc, args, v),
        Some(delta) => tc.in_top_context(|tc| tc.add_context_tele(&delta, |tc| k(tc, args, v))),
    }
}
