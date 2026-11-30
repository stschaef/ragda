//! `Agda.TypeChecking.Rules.LHS.Unify.LeftInverse`: the left-inverse part
//! of a `UnifyEquiv`, which `createMissingIndexedClauses`
//! (`Coverage/Cubical.hs`) needs to write a function's clauses for a
//! `transpX-D` value.
//!
//! Given the unifier's log (`crate::rules::lhs::unify::UnifyLog`),
//! [`build_left_inverse`] builds, for the working telescope
//! `W = Γ, φ : I, us ≡ vs` of the initial state,
//!
//! ```text
//! W, i : I ⊢ leftInv : W      with   leftInv[i1] = id   and   leftInv[φ = i1] = id
//! ```
//!
//! one retract per step (`buildEquiv`), composed (`composeRetract`).  Only
//! `Solution` steps are ported; `EtaExpandVar` (`LeftInverse.hs:452`) is
//! not, and a log that has one gives no left inverse here, so no indexed
//! clause is generated for that constructor: a call on a `transpX-D` value
//! stays stuck where upstream reduces it (over-rejection).  That is sound
//! for the same reason as every other missing indexed clause; whether
//! upstream could *fail* to build the clause is checked separately
//! (`coverage::split::hcomp_clause_obligation`).
//!
//! Terms are built with explicit de Bruijn indices.  Each function states
//! the context its terms live in; `W` is the working telescope.

use crate::monad::base::{Tc, TCErr, TCM};
use crate::primitive::cubical::base::{imax, imin, ineg, prim_interval_type};
use crate::primitive::cubical::kan_ix::{transp_sys_tel_flag, TelSys};
use crate::rules::lhs::unify::{LogEntry, LogStep, StepWhy, UState, UnifyLog};
use crate::substitute as S;
use crate::syntax_internal::{Elim, SubstId, Telescope, TermId, Tier, Type};

/// `Retract = (Telescope, Substitution, Substitution, Substitution)`:
/// `Γ` (the problem, including equalities), `Δ ⊢ ρ : Γ`, `Γ ⊢ τ : Δ`, and
/// `Γ, i : I ⊢ leftInv : Γ` with `(λ i → leftInv) : ρ[τ] = id_Γ`.
struct Retract {
    prob: Telescope,
    rho: SubstId,
    tau: SubstId,
    left_inv: SubstId,
}

/// Why no left inverse: upstream's `NoLeftInv` (`LeftInverse.hs:85`), as far
/// as `getTauInv` under `--cubical-compatible` can return it, plus this
/// port's own gaps.  Every reason means "no `UnifyEquiv`"
/// (`Coverage.hs:1066`); which one it is is what `UnsupportedIndexedMatch`
/// prints (`Coverage.hs:1084`).
#[derive(Debug)]
pub(crate) enum NoLeftInv {
    /// `UnsupportedYet step`.
    UnsupportedYet(StepWhy),
    /// `Illegal step`.
    Illegal(StepWhy),
    /// `UnsupportedCxt`.
    UnsupportedCxt,
    /// `CantTransport t`, `CantTransport' t`; the type is not kept.
    CantTransport(#[expect(dead_code, reason = "read through Debug, by the LEFTINVDEBUG trace")] &'static str),
    /// A step or a shape this port does not build.
    Port(#[expect(dead_code, reason = "read through Debug, by the LEFTINVDEBUG trace")] &'static str),
}

fn debug(what: &str) {
    if std::env::var_os("RAGDA_LEFTINV_DEBUG").is_some() {
        eprintln!("LEFTINVDEBUG {what}");
    }
}

/// `termsS e xs = reverse xs ++# EmptyS e`: the substitution whose
/// variable `n-1-j` is `xs[j]`.
fn terms_s(tc: &mut Tc<'_>, xs: &[TermId]) -> SubstId {
    // Each `cons_s` becomes variable 0, so the last of `xs` ends up there.
    let mut rho = S::empty_s(&mut tc.st.terms);
    for t in xs {
        rho = S::cons_s(&mut tc.st.terms, *t, rho);
    }
    rho
}

/// `teleArgs tel`, as terms: `var (n-1), …, var 0`.
fn tele_vars(tc: &mut Tc<'_>, n: usize) -> Vec<TermId> {
    (0..n)
        .map(|j| tc.st.terms.var(Tier::Scratch, (n - 1 - j) as u32, &[]))
        .collect()
}

/// `xs ++# raiseS k`, `xs` first-first: variable `|xs|-1-j` is `xs[j]`,
/// variable `|xs| + r` is `var (k + r)`.
fn prepend_raise(tc: &mut Tc<'_>, xs: &[TermId], k: u32) -> SubstId {
    let mut rho = S::raise_s(&mut tc.st.terms, k);
    for t in xs {
        rho = S::cons_s(&mut tc.st.terms, *t, rho);
    }
    rho
}

fn sub_tele(tc: &mut Tc<'_>, rho: SubstId, tel: &Telescope) -> Telescope {
    S::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, rho, tel)
}

fn sub_term(tc: &mut Tc<'_>, rho: SubstId, t: TermId) -> TermId {
    S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, t)
}

fn slice(tel: &Telescope, from: usize, to: usize) -> Telescope {
    Telescope {
        entries: tel.entries[from..to].to_vec(),
    }
}

fn concat(a: &Telescope, b: &Telescope) -> Telescope {
    let mut t = a.clone();
    t.entries.extend(b.entries.iter().copied());
    t
}

/// The telescope `I`, one entry.
fn interval_tel(tc: &mut Tc<'_>, name: &str) -> TCM<Telescope> {
    let it = prim_interval_type(tc)?;
    let dom = crate::rules::term::mk_dom(tc, &agda_syntax::common::default_arg_info(), it);
    let mut t = Telescope::empty();
    t.entries.push(crate::syntax_internal::TeleEntry {
        name: agda_utils::intern(name),
        dom,
    });
    Ok(t)
}

/// `permuteTel perm tel` (`Telescope.hs:93`):
///
/// ```haskell
/// permuteTel perm tel =
///   let names = permute perm $ teleNames tel
///       types = permute perm $ renameP impossible (reverseP perm) $ flattenTel tel
///   in  unflattenTel names types
/// ```
fn permute_tel(
    tc: &mut Tc<'_>,
    perm: &agda_utils::Permutation,
    tel: &Telescope,
) -> TCM<Telescope> {
    let names: Vec<agda_utils::Symbol> = tel.entries.iter().map(|e| e.name).collect();
    let flat = crate::telescope::flatten_tel(&mut tc.st.terms, Tier::Scratch, tel);
    let ren = crate::rules::lhs::unify::PatSubst::renaming(&perm.reverse()).to_terms(tc)?;
    let mut types = Vec::with_capacity(flat.len());
    for d in flat {
        types.push(S::apply_subst_dom(&mut tc.st.terms, Tier::Scratch, ren, d));
    }
    let names1 = perm.permute(&names);
    let types1 = perm.permute(&types);
    Ok(crate::telescope::unflatten_tel(
        &mut tc.st.terms,
        Tier::Scratch,
        &names1,
        &types1,
    ))
}

/// The level `l` of a type in `Type l`, reduced, or `None`.
fn type_level(tc: &mut Tc<'_>, t: Type) -> TCM<Option<TermId>> {
    use crate::syntax_internal::{Sort, Univ};
    let s = crate::conversion::sorts::reduce_sort(tc, t.sort)?.ignore();
    Ok(match tc.st.terms.view_sort(s) {
        Sort::Univ(Univ::UType, l) => Some(tc.st.terms.level_term(Tier::Scratch, l)),
        _ => None,
    })
}

/// `pathTelescope' tel lhs rhs` (`Primitive/Cubical.hs:1044`), in the
/// current context `C`: `tel` in `C`, `lhs`/`rhs` in `C`.  `None` is
/// `CantTransport'` (an entry not in `Type l`).
///
/// Entry `k` becomes `PathP {l} (λ i → t_k[x_j := eq_j @ i]) lhs_k rhs_k`
/// in `C, eq_0, …, eq_{k-1}`.
fn path_telescope(
    tc: &mut Tc<'_>,
    tel: &Telescope,
    lhs: &[TermId],
    rhs: &[TermId],
) -> TCM<Option<Telescope>> {
    let n = tel.len();
    if lhs.len() != n || rhs.len() != n {
        return crate::monad::base::impossible();
    }
    let pathp = crate::monad::builtin::get_builtin_(tc.st, agda_syntax::builtin::BuiltinId::BuiltinPathP)?;
    let flat = crate::telescope::flatten_tel(&mut tc.st.terms, Tier::Scratch, tel);
    let itel = interval_tel(tc, "i")?;
    let mut out = Telescope::empty();
    for k in 0..n {
        // `flat[k]` is in `C, x_0 … x_{n-1}`?  No: `flattenTel` states every
        // entry in the full telescope; entry `k` mentions only `x_j`, j < k,
        // as variables `n-1-j`.  Map it into `C, eq_0 … eq_{k-1}, i`.
        //   x_j (index n-1-j)      ↦ eq_j @ (u_j, v_j, i)   (eq_j at index k-j)
        //   x_j, j ≥ k             ↦ dummy (does not occur)
        //   C variable (n + r)     ↦ var (k + 1 + r)
        let mut sig = S::raise_s(&mut tc.st.terms, (k + 1) as u32);
        // Build from x_0 (deepest, index n-1) to x_{n-1} (index 0).
        for j in 0..n {
            let t = if j < k {
                let eqv = tc.st.terms.var(Tier::Scratch, (k - j) as u32, &[]);
                let u = S::raise(&mut tc.st.terms, Tier::Scratch, (k + 1) as u32, lhs[j]);
                let v = S::raise(&mut tc.st.terms, Tier::Scratch, (k + 1) as u32, rhs[j]);
                let iv = tc.st.terms.var(Tier::Scratch, 0, &[]);
                S::apply_elims(&mut tc.st.terms, Tier::Scratch, eqv, &[Elim::IApply(u, v, iv)])
            } else {
                tc.st.terms.dummy(Tier::Scratch, agda_utils::intern("pathTelescope'"), &[])
            };
            sig = S::cons_s(&mut tc.st.terms, t, sig);
        }
        let d = S::apply_subst_dom(&mut tc.st.terms, Tier::Scratch, sig, flat[k]);
        let ty = crate::rules::term::dom_type(tc, d);
        // The context `C, eq_0 … eq_{k-1}, i`.
        let ctx = concat(&out, &itel);
        let l = tc.add_context_tele(&ctx, |tc| type_level(tc, ty))?;
        let Some(l) = l else {
            debug("pathTelescope': an equation type outside Type _");
            return Ok(None);
        };
        // `subst 0 __DUMMY_TERM__ l`: the level does not depend on `i`.
        if crate::free::free_in(&mut tc.st.terms, 0, &l) {
            return Err(TCErr::NotImplemented(
                "pathTelescope': an equation whose level depends on the line",
            ));
        }
        let strengthen = {
            let d = tc.st.terms.dummy(Tier::Scratch, agda_utils::intern("pathTelescope'"), &[]);
            S::singleton_s(&mut tc.st.terms, d)
        };
        let l0 = sub_term(tc, strengthen, l);
        let u = S::raise(&mut tc.st.terms, Tier::Scratch, k as u32, lhs[k]);
        let v = S::raise(&mut tc.st.terms, Tier::Scratch, k as u32, rhs[k]);
        let pty = {
            let mut b = crate::primitive::build::Build::new(tc);
            let info = b.tc.st.terms.intern_arg_info(agda_syntax::common::default_arg_info());
            let line = b.tc.st.terms.lam(
                Tier::Scratch,
                info,
                crate::syntax_internal::Abs::abs(agda_utils::intern("i"), ty.term),
            );
            let f = b.happ(pathp, l0);
            let f = b.app(f, line);
            let f = b.app(f, u);
            let f = b.app(f, v);
            b.el_at(l0, f)
        };
        let info = tc.st.terms.dom(flat[k]).info;
        let ai = tc.st.terms.arg_info(info).clone();
        let dom = crate::rules::term::mk_dom(tc, &ai, pty);
        out.entries.push(crate::syntax_internal::TeleEntry {
            name: tel.entries[k].name,
            dom,
        });
    }
    Ok(Some(out))
}

/// `trFillTel' flag delta phi args r` (`Primitive/Cubical.hs:1031`), all in
/// the current context `C`; `delta` in `C, i`.
///
/// ```haskell
/// transpTel' flag (Abs "j" $ raise 1 delta `lazyAbsApp` (imin `apply` [var 0, raise 1 r]))
///            (imax `apply` [ineg `apply` [r], phi]) args
/// ```
pub(crate) fn tr_fill_tel_at(
    tc: &mut Tc<'_>,
    flag: bool,
    delta: &Telescope,
    phi: TermId,
    args: &[TermId],
    r: TermId,
) -> TCM<Option<Vec<TermId>>> {
    let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let r1 = S::raise(&mut tc.st.terms, Tier::Scratch, 1, r);
    let jr = imin(tc, v0, r1)?;
    let up = S::raise_s(&mut tc.st.terms, 1);
    let sig = S::cons_s(&mut tc.st.terms, jr, up);
    let line = sub_tele(tc, sig, delta);
    let nr = ineg(tc, r)?;
    let face = imax(tc, nr, phi)?;
    transp_sys_tel_flag(tc, flag, &line, &[], face, args)
}

/// The part of `buildLeftInverse` that needs no construction:
/// `digestUnifyLog` (`LeftInverse.hs:58`), which answers with the first step
/// of the log that is `Illegal` or `UnsupportedYet`, and then `cond`
/// (`LeftInverse.hs:112`, "TODO: handle open contexts").
pub(crate) fn left_inverse_obstacle(tc: &Tc<'_>, log: &UnifyLog) -> Option<NoLeftInv> {
    for e in &log.entries {
        match e.step {
            LogStep::Solution { .. } | LogStep::EtaExpandVar { .. } => {}
            LogStep::Illegal(s) => return Some(NoLeftInv::Illegal(s)),
            LogStep::Unsupported(s) => return Some(NoLeftInv::UnsupportedYet(s)),
        }
    }
    (tc.env.context.len() != 0).then_some(NoLeftInv::UnsupportedCxt)
}

/// `buildLeftInverse s0 log` (`LeftInverse.hs:98`), given that upstream's
/// `getTauInv` takes the `cubicalCompatible` arm (the caller checks
/// `eSplitOnStrict`, the cohesion and the option).
///
/// The result is `leftInv`: `W, i ⊢ leftInv : W` for `W = Γ, φ : I,
/// us ≡ vs`, the initial state's working telescope.
pub(crate) fn build_left_inverse(
    tc: &mut Tc<'_>,
    log: &UnifyLog,
) -> TCM<Result<SubstId, NoLeftInv>> {
    // `digestUnifyLog`, then `cond`.
    if let Some(no) = left_inverse_obstacle(tc, log) {
        return Ok(Err(no));
    }
    // `buildEquiv`'s `DEtaExpandVar` case, after the digest as upstream's
    // `forM log $ uncurry buildEquiv` is.
    if log.entries.iter().any(|e| matches!(e.step, LogStep::EtaExpandVar { .. })) {
        return Ok(Err(NoLeftInv::Port(
            "buildEquiv's EtaExpandVar case (LeftInverse.hs:452) is not ported",
        )));
    }
    if log.entries.is_empty() {
        // `compose [] = __IMPOSSIBLE__`: a solved state with equations left
        // cannot come out of an empty log.
        return Ok(Err(NoLeftInv::Port("an empty unification log")));
    }
    let mut equivs: Vec<(Retract, TermId)> = Vec::with_capacity(log.entries.len());
    for e in &log.entries {
        match build_equiv(tc, e)? {
            Ok(x) => equivs.push(x),
            Err(no) => return Ok(Err(no)),
        }
    }
    // `compose ((x, t):xs) = composeRetract x t =<< compose xs`.
    let (last, _) = equivs.pop().expect("non-empty");
    let mut acc = last;
    while let Some((x, t)) = equivs.pop() {
        acc = match compose_retract(tc, x, t, acc)? {
            Ok(r) => r,
            Err(no) => return Ok(Err(no)),
        };
    }
    let s0 = &log.initial;
    let m = s0.var_tel.len();
    let neqs = s0.eq_tel.len();
    let nw = m + 1 + neqs;
    // `phieq = neg (var 0) `max` var (size (eqTel s0) + 1)`, in `W, i`.
    let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let nv0 = ineg(tc, v0)?;
    let vphi = tc.st.terms.var(Tier::Scratch, (neqs + 1) as u32, &[]);
    let phieq = imax(tc, nv0, vphi)?;
    // `map (lookupS leftInv0) (downFrom (size (varTel s0) + 1 + size (eqTel s0)))`,
    // with the φ entry replaced.
    let mut xs: Vec<TermId> = (0..nw)
        .map(|j| S::lookup(&mut tc.st.terms, Tier::Scratch, acc.left_inv, (nw - 1 - j) as u32))
        .collect();
    xs[m] = phieq;
    let _ = (acc.prob, acc.rho, acc.tau);
    Ok(Ok(terms_s(tc, &xs)))
}

/// `composeRetract (prob0,rho0,tau0,leftInv0) phi0 (prob1,rho1,tau1,leftInv1)`
/// (`LeftInverse.hs:163`).
fn compose_retract(
    tc: &mut Tc<'_>,
    r0: Retract,
    phi0: TermId,
    r1: Retract,
) -> TCM<Result<Retract, NoLeftInv>> {
    let rho = S::compose_subst(&mut tc.st.terms, Tier::Scratch, r1.rho, r0.rho);
    let tau = S::compose_subst(&mut tc.st.terms, Tier::Scratch, r0.tau, r1.tau);
    // `step0 = liftS 1 tau0 `composeS` leftInv1 `composeS` rho0`: Γ0, i ⊢ step0 : Γ0.
    let lt = S::lift_s(&mut tc.st.terms, 1, r0.tau);
    let a = S::compose_subst(&mut tc.st.terms, Tier::Scratch, lt, r1.left_inv);
    let step0 = S::compose_subst(&mut tc.st.terms, Tier::Scratch, a, r0.rho);
    let prob0 = r0.prob.clone();
    let n0 = prob0.len();
    // In `Γ0, i`:
    let step0i: Vec<TermId> = (0..n0)
        .map(|j| S::lookup(&mut tc.st.terms, Tier::Scratch, step0, (n0 - 1 - j) as u32))
        .collect();
    let li0: Vec<TermId> = (0..n0)
        .map(|j| S::lookup(&mut tc.st.terms, Tier::Scratch, r0.left_inv, (n0 - 1 - j) as u32))
        .collect();
    // `tel <- bind "_" $ \ _ -> g0`: Γ0's types, in Γ0, i, _.
    let up = S::raise_s(&mut tc.st.terms, (n0 + 2) as u32);
    let tel = sub_tele(tc, up, &prob0);
    // The system `[(i, leftInv0)]`: components in Γ0, i, j with leftInv0's
    // own line variable `r := j`.
    let up1 = S::raise_s(&mut tc.st.terms, 1);
    let lift = S::lift_s(&mut tc.st.terms, 1, up1);
    let comps: Vec<TermId> = li0.iter().map(|t| sub_term(tc, lift, *t)).collect();
    let iv = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let ni = ineg(tc, iv)?;
    let phi1 = S::raise(&mut tc.st.terms, Tier::Scratch, 1, phi0);
    let face = imax(tc, ni, phi1)?;
    let itel = interval_tel(tc, "i")?;
    let ctx = concat(&prob0, &itel);
    let sys = [TelSys { psi: iv, comps }];
    let res = tc.add_context_tele(&ctx, |tc| {
        transp_sys_tel_flag(tc, true, &tel, &sys, face, &step0i)
    })?;
    let Some(li) = res else {
        return Ok(Err(NoLeftInv::CantTransport("CantTransport (composeRetract)")));
    };
    let sigma = terms_s(tc, &li);
    Ok(Ok(Retract {
        prob: prob0,
        rho,
        tau,
        left_inv: sigma,
    }))
}

/// `buildEquiv` for a `DSolution` step (`LeftInverse.hs:274`): the retract
/// and the step's `φ`.
fn build_equiv(tc: &mut Tc<'_>, e: &LogEntry) -> TCM<Result<(Retract, TermId), NoLeftInv>> {
    let LogStep::Solution { k, i: fx, left } = e.step else {
        return crate::monad::base::impossible();
    };
    let (Some(sol), Some(rho_p)) = (e.sol.as_ref(), e.subst.as_ref()) else {
        return crate::monad::base::impossible();
    };
    let st: &UState = &e.before;
    let next: &UState = &e.after;
    let m = st.var_tel.len();
    let neqs = st.eq_tel.len();
    let perm = &sol.perm;
    if perm.range() != m || perm.size() != m {
        return crate::monad::base::impossible();
    }
    // `x = lookupRP (reverseP perm) (flexVar fx)`: fx's new de Bruijn index.
    let Some(x) = perm.reverse().lookup_reverse(fx as usize) else {
        return crate::monad::base::impossible();
    };
    // Γ, φ : I.
    let itel = interval_tel(tc, "phi0")?;
    let gamma_phis = concat(&st.var_tel, &itel);
    // working_tel = Γ, φ, eqs : lhs ≡ rhs.
    let pe = {
        let up = S::raise_s(&mut tc.st.terms, 1);
        let eqt = sub_tele(tc, up, &st.eq_tel);
        let lhs: Vec<TermId> = st.eq_lhs.iter().map(|t| S::raise(&mut tc.st.terms, Tier::Scratch, 1, *t)).collect();
        let rhs: Vec<TermId> = st.eq_rhs.iter().map(|t| S::raise(&mut tc.st.terms, Tier::Scratch, 1, *t)).collect();
        tc.add_context_tele(&gamma_phis, |tc| path_telescope(tc, &eqt, &lhs, &rhs))?
    };
    let Some(pe) = pe else {
        return Ok(Err(NoLeftInv::CantTransport("CantTransport'")));
    };
    let w = concat(&gamma_phis, &pe);
    let nw = w.len();
    debug(&format!("buildEquiv: m={m} neqs={neqs} k={k} fx={fx} x={x} left={left}"));
    // `permw = liftP (size working_tel - size gamma) perm`, `working_tel'`.
    let permw = perm.lift(nw - m);
    let w_p = permute_tel(tc, &permw, &w)?;

    // Everything below is in context W.
    let raise_from_gamma = (nw - m) as u32;
    let u = S::raise(&mut tc.st.terms, Tier::Scratch, raise_from_gamma, st.eq_lhs[k]);
    let v = S::raise(&mut tc.st.terms, Tier::Scratch, raise_from_gamma, st.eq_rhs[k]);
    let phi = tc.st.terms.var(Tier::Scratch, neqs as u32, &[]);
    let w_args = tele_vars(tc, nw);
    let all_args = permw.permute(&w_args);
    let g1n = m - x - 1;
    let gamma1_args: Vec<TermId> = all_args[..g1n].to_vec();
    let xxi_args: Vec<TermId> = all_args[g1n..].to_vec();
    let split_at = m - g1n + 1 + k;
    let x_arg_xi0 = &xxi_args[..split_at];
    let k_arg_xi1 = &xxi_args[split_at..];
    let xi0: Vec<TermId> = x_arg_xi0[1..].to_vec();
    let k_arg = k_arg_xi1[0];
    let xi1: Vec<TermId> = k_arg_xi1[1..].to_vec();
    // `xxi_here = absAppN xxi gamma1_args`: W'[g1n..] at Γ₁'s arguments, in W.
    let xxi_here = {
        let sig = prepend_raise(tc, &gamma1_args, nw as u32);
        sub_tele(tc, sig, &slice(&w_p, g1n, nw))
    };
    // (xpre, krest): x : A, Γ₂, φ, eqs<k | eq_k, eqs>k.
    let xpre = slice(&xxi_here, 0, split_at);
    let krest = slice(&xxi_here, split_at, xxi_here.len());
    let l1 = split_at - 1;

    // `csingl' i`: [x(i), eq(i)], given `i` in W + `d` binders and the
    // depth `d` above W at which to build.
    let side = |tc: &mut Tc<'_>, i: TermId| -> TCM<TermId> {
        if left {
            Ok(i)
        } else {
            ineg(tc, i)
        }
    };
    let csingl = |tc: &mut Tc<'_>, i: TermId, d: u32| -> TCM<(TermId, TermId)> {
        let kd = S::raise(&mut tc.st.terms, Tier::Scratch, d, k_arg);
        let ud = S::raise(&mut tc.st.terms, Tier::Scratch, d, u);
        let vd = S::raise(&mut tc.st.terms, Tier::Scratch, d, v);
        let si = side(tc, i)?;
        let xi = S::apply_elims(&mut tc.st.terms, Tier::Scratch, kd, &[Elim::IApply(ud, vd, si)]);
        // `lam "j" $ \ j -> k_arg <@@> (u, v, r i j)`: under one more binder.
        let k1 = S::raise(&mut tc.st.terms, Tier::Scratch, 1, kd);
        let u1 = S::raise(&mut tc.st.terms, Tier::Scratch, 1, ud);
        let v1 = S::raise(&mut tc.st.terms, Tier::Scratch, 1, vd);
        let i1 = S::raise(&mut tc.st.terms, Tier::Scratch, 1, i);
        let j = tc.st.terms.var(Tier::Scratch, 0, &[]);
        let r = if left {
            imax(tc, j, i1)?
        } else {
            let ni = ineg(tc, i1)?;
            imin(tc, j, ni)?
        };
        let body = S::apply_elims(&mut tc.st.terms, Tier::Scratch, k1, &[Elim::IApply(u1, v1, r)]);
        let info = tc.st.terms.intern_arg_info(agda_syntax::common::default_arg_info());
        let eqi = tc.st.terms.lam(
            Tier::Scratch,
            info,
            crate::syntax_internal::Abs::abs(agda_utils::intern("j"), body),
        );
        Ok((xi, eqi))
    };

    // delta: in W, x, eq.
    //   (xpre `apply1` x) — xpre[1..] lives in W, x_pre0.
    let tel1 = {
        let x1 = tc.st.terms.var(Tier::Scratch, 1, &[]);
        let sig = prepend_raise(tc, &[x1], 2);
        sub_tele(tc, sig, &slice(&xpre, 1, xpre.len()))
    };
    //   krest[1..] lives in W, x_pre0 … x_pre_{l1}, eq_k; map into W, x, eq, args(l1).
    let tel2 = {
        // First-first: x_pre0, x_pre1 … x_pre_{l1}, eq_k.
        let mut xs = Vec::with_capacity(l1 + 2);
        xs.push(tc.st.terms.var(Tier::Scratch, (l1 + 1) as u32, &[]));
        for jj in 1..=l1 {
            xs.push(tc.st.terms.var(Tier::Scratch, (l1 - jj) as u32, &[]));
        }
        xs.push(tc.st.terms.var(Tier::Scratch, l1 as u32, &[]));
        let sig = prepend_raise(tc, &xs, (l1 + 2) as u32);
        sub_tele(tc, sig, &slice(&krest, 1, krest.len()))
    };
    let delta = concat(&tel1, &tel2);
    // `d = bind "i" $ \ i -> applyN delta (csingl' i)`, in W, i.
    let d = {
        let i0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
        let (xi, eqi) = csingl(tc, i0, 1)?;
        let sig = prepend_raise(tc, &[xi, eqi], 1);
        sub_tele(tc, sig, &delta)
    };
    let delta0_args: Vec<TermId> = xi0.iter().chain(xi1.iter()).copied().collect();
    let witv = interval_tel(tc, "i")?;
    let wi = concat(&w, &witv);
    // `tau <- (gamma1_args ++) <$> transpTel' flag d phi delta0_args`.
    let tau_rest = tc.add_context_tele(&w, |tc| {
        transp_sys_tel_flag(tc, true, &d, &[], phi, &delta0_args)
    })?;
    let Some(tau_rest) = tau_rest else {
        return Ok(Err(NoLeftInv::CantTransport("CantTransport (tau)")));
    };
    let tau: Vec<TermId> = gamma1_args.iter().chain(tau_rest.iter()).copied().collect();

    // leftInv, built in W, i (i = var 0) and then flipped (i := ~ i').
    let li_terms = {
        let i0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
        let (xi, eqi) = csingl(tc, i0, 1)?;
        // delta0 = bind "i" $ \ i -> xpre `apply` [x(i)]: in W, i.
        let delta0 = {
            let sig = prepend_raise(tc, &[xi], 1);
            sub_tele(tc, sig, &slice(&xpre, 1, xpre.len()))
        };
        // In W, i, i': delta0 at its own line variable i'.
        let delta0_up = {
            let up = S::raise_s(&mut tc.st.terms, 1);
            let lift = S::lift_s(&mut tc.st.terms, 1, up);
            sub_tele(tc, lift, &delta0)
        };
        let phi1 = S::raise(&mut tc.st.terms, Tier::Scratch, 1, phi);
        let xi0_1: Vec<TermId> = xi0.iter().map(|t| S::raise(&mut tc.st.terms, Tier::Scratch, 1, *t)).collect();
        let xi0f = tc.add_context_tele(&wi, |tc| {
            tr_fill_tel_at(tc, true, &delta0_up, phi1, &xi0_1, i0)
        })?;
        let Some(xi0f) = xi0f else {
            return Ok(Err(NoLeftInv::CantTransport("CantTransport (xi0f)")));
        };
        // delta1 = krest `applyN` (x(i) : xi0f(i)) `apply` eq(i): in W, i.
        let delta1 = {
            let mut xs = Vec::with_capacity(l1 + 2);
            xs.push(xi);
            xs.extend(xi0f.iter().copied());
            xs.push(eqi);
            let sig = prepend_raise(tc, &xs, 1);
            sub_tele(tc, sig, &slice(&krest, 1, krest.len()))
        };
        let delta1_up = {
            let up = S::raise_s(&mut tc.st.terms, 1);
            let lift = S::lift_s(&mut tc.st.terms, 1, up);
            sub_tele(tc, lift, &delta1)
        };
        let xi1_1: Vec<TermId> = xi1.iter().map(|t| S::raise(&mut tc.st.terms, Tier::Scratch, 1, *t)).collect();
        let xi1f = tc.add_context_tele(&wi, |tc| {
            tr_fill_tel_at(tc, true, &delta1_up, phi1, &xi1_1, i0)
        })?;
        let Some(xi1f) = xi1f else {
            return Ok(Err(NoLeftInv::CantTransport("CantTransport (xi1f)")));
        };
        let mut xs: Vec<TermId> = gamma1_args
            .iter()
            .map(|t| S::raise(&mut tc.st.terms, Tier::Scratch, 1, *t))
            .collect();
        xs.push(xi);
        xs.extend(xi0f);
        xs.push(eqi);
        xs.extend(xi1f);
        // `i = neg i'`.
        let ni = ineg(tc, i0)?;
        let up = S::raise_s(&mut tc.st.terms, 1);
        let flip = S::cons_s(&mut tc.st.terms, ni, up);
        let xs: Vec<TermId> = xs.iter().map(|t| sub_term(tc, flip, *t)).collect();
        // `permute (invertP __IMPOSSIBLE__ permw)`.
        let inv = permw.invert(|| usize::MAX);
        if inv.picks().iter().any(|&p| p == usize::MAX) || xs.len() != nw {
            return crate::monad::base::impossible();
        }
        inv.permute(&xs)
    };

    // `rho0 = fromPatternSubstitution $ unifySubst output`: Γ' ⊢ rho0 : Γ.
    let rho0 = rho_p.to_terms(tc)?;
    let proof = sol.proof.to_terms(tc)?;
    let neqs_next = next.eq_tel.len();
    // `c0 = Lam "i" $ raise 1 $ lookupS proof (neqs - k - 1)`.
    let c0 = {
        let p = S::lookup(&mut tc.st.terms, Tier::Scratch, proof, (neqs - k - 1) as u32);
        let p1 = S::raise(&mut tc.st.terms, Tier::Scratch, 1, p);
        let info = tc.st.terms.intern_arg_info(agda_syntax::common::default_arg_info());
        tc.st.terms.lam(
            Tier::Scratch,
            info,
            crate::syntax_internal::Abs::abs(agda_utils::intern("i"), p1),
        )
    };
    // `c = liftS (size $ eqTel next) (raiseS 1) `applySubst` c0`.
    let c = {
        let up = S::raise_s(&mut tc.st.terms, 1);
        let lift = S::lift_s(&mut tc.st.terms, neqs_next as u32, up);
        sub_term(tc, lift, c0)
    };
    // `rho = singletonS (neqs - k - 1) c `composeS` liftS (1 + neqs) rho0`.
    let rho = {
        let n = (neqs - k - 1) as u32;
        let mut sg = S::raise_s(&mut tc.st.terms, n);
        sg = S::cons_s(&mut tc.st.terms, c, sg);
        for j in (0..n).rev() {
            let vj = tc.st.terms.var(Tier::Scratch, j, &[]);
            sg = S::cons_s(&mut tc.st.terms, vj, sg);
        }
        let l = S::lift_s(&mut tc.st.terms, (1 + neqs) as u32, rho0);
        S::compose_subst(&mut tc.st.terms, Tier::Scratch, sg, l)
    };
    let tau_s = terms_s(tc, &tau);
    let li_s = terms_s(tc, &li_terms);
    Ok(Ok((
        Retract {
            prob: w,
            rho,
            tau: tau_s,
            left_inv: li_s,
        },
        phi,
    )))
}
