//! `Agda.TypeChecking.ProjectionLike`: dropping the parameters of a function
//! that can reconstruct them from its principal argument.
//!
//! A function `f : Γ → D Γ → C` whose clauses only match on the `D Γ`
//! argument (and do not mention `Γ` in their bodies) is *projection-like*:
//! every application `f pars u es` is stored as `Def f (u : es)`, the
//! parameters dropped, and the parameters are recovered on demand from the
//! type of `u` (`Records.hs`'s `getDefType`, [`compute_def_type`]).  See the
//! long comment at the top of `ProjectionLike.hs` for the motivation.
//!
//! # When it runs
//!
//! Whenever `--projection-like` is on, which is the default, as upstream.
//! (It was introduced behind an off-by-default switch, proved
//! behaviour-preserving with the switch on over the whole corpus by the batch
//! gate, and then flipped; `RAGDA_PROJECTION_LIKE_TRACE` prints its verdicts.)
//!
//! # Representation
//!
//! [`Projection`]'s `orig` is upstream's `projProper`-and-`projOrig`:
//! `Some(projOrig)` for a proper projection, `None` for a projection-like
//! function, whose `projOrig` is [`Projection::like_orig`]: `projDropPars`
//! eliminates with it, so a module copy's applications are stored at the
//! original.
//!
//! `projIndex` counts against the definition's *closed* type, as every other
//! reader of [`Projection::index`] in this port does (see
//! `rules::application::proj_drop_pars_apply`).

use agda_syntax::common::{self, ConOrigin};

use crate::compiled_clause::CompiledClauses;
use crate::monad::base::{AllowedReductions, Tc, TCErr, TCM};
use crate::monad::state::{
    Definition, Defn, DefnPatch, FunctionFlags, IsAbstract, IsOpaque, Projection,
};
use crate::syntax_internal::{
    Abs, AbsKind, ArgInfoId, Clause, Elim, Pattern, QNameId, Term, TermId, Tier, Type,
};

/// `whenM (optProjectionLike <$> pragmaOptions)`.
pub fn enabled(tc: &Tc<'_>) -> bool {
    tc.st.pragma_options().projection_like
}

/* -------------------------------------------------------------------------- */
/* Signature queries (Monad/Signature.hs:1612-1690)                           */
/* -------------------------------------------------------------------------- */

fn definition<'a>(tc: &'a Tc<'_>, q: QNameId) -> Option<&'a Definition> {
    tc.st.def_id(q).and_then(|d| tc.st.definition(d))
}

/// `isProjection_ :: Defn -> Maybe Projection` (`Signature.hs:1631`).
pub fn is_projection_(d: &Defn) -> Option<&Projection> {
    match d {
        Defn::Function(fd) => fd.projection.as_deref(),
        _ => None,
    }
}

/// `isRelevantProjection_` (`Signature.hs:1642`): `Nothing` for an
/// irrelevant definition.
pub fn is_relevant_projection_(def: &Definition) -> Option<&Projection> {
    if common::is_irrelevant(&def.modality) {
        None
    } else {
        is_projection_(&def.the_def)
    }
}

/// `isRelevantProjection q`.
pub fn is_relevant_projection(tc: &Tc<'_>, q: QNameId) -> Option<Projection> {
    definition(tc, q).and_then(is_relevant_projection_).cloned()
}

/// `projectionArgs` (`Signature.hs:1667`): the number of dropped initial
/// arguments of a projection(-like) function, counted against the closed
/// type.
pub fn projection_args(def: &Definition) -> u32 {
    is_relevant_projection_(def).map_or(0, |p| p.index.saturating_sub(1))
}

/// Is `q` a relevant *projection-like* function (`projProper = Nothing`,
/// `projIndex > 0`) that drops at least one argument?  The question every
/// consumer that walks a definition's type along a stored spine has to ask.
pub fn drops_parameters(tc: &Tc<'_>, q: QNameId) -> bool {
    definition(tc, q).is_some_and(|d| {
        is_relevant_projection_(d).is_some_and(|p| p.orig.is_none() && p.index > 0)
    })
}

/// [`projection_args`] of a projection-*like* function by name; `0` for
/// anything else, including proper projections (whose applications are
/// postfix and so never stored as a parameter-dropped `Def`).
pub fn dropped_args_of(tc: &Tc<'_>, q: QNameId) -> u32 {
    definition(tc, q).map_or(0, |d| match is_relevant_projection_(d) {
        Some(p) if p.orig.is_none() => p.index.saturating_sub(1),
        _ => 0,
    })
}

/* -------------------------------------------------------------------------- */
/* ProjectionView                                                             */
/* -------------------------------------------------------------------------- */

/// `ProjectionView` (`ProjectionLike.hs:91`).
#[derive(Clone, Debug)]
pub enum ProjectionView {
    /// A projection or projection-like function, applied to its principal
    /// argument.
    ProjectionView {
        f: QNameId,
        self_info: ArgInfoId,
        self_val: TermId,
        spine: Vec<Elim>,
    },
    /// A lone projection-like function, missing its principal argument.
    LoneProjectionLike(QNameId),
    /// Not a projection or projection-like thing.
    NoProjection(TermId),
}

/// `projView` (`ProjectionLike.hs:113`): top-level, no reduction.
pub fn proj_view(tc: &Tc<'_>, v: TermId) -> TCM<ProjectionView> {
    let Term::Def(f, _) = tc.st.terms.term(v) else {
        return Ok(ProjectionView::NoProjection(v));
    };
    let Some(p) = is_relevant_projection(tc, f) else {
        return Ok(ProjectionView::NoProjection(v));
    };
    if p.index == 0 {
        return Ok(ProjectionView::NoProjection(v));
    }
    let es = tc.st.terms.spine(v);
    match es.first() {
        None => Ok(ProjectionView::LoneProjectionLike(f)),
        Some(Elim::Apply(i, a)) => Ok(ProjectionView::ProjectionView {
            f,
            self_info: *i,
            self_val: *a,
            spine: es[1..].to_vec(),
        }),
        // "Since a projection is a function, it cannot be projected itself."
        // "The principal argument of a projection-like cannot be the interval?"
        Some(Elim::Proj(..) | Elim::IApply(..)) => crate::monad::base::impossible(),
    }
}

/// `projArgInfo`: the `ArgInfo` of the principal argument, the last of
/// `projLams`, recovered from the closed type (see
/// `rules::application::proj_drop_pars_apply` for why `projLams` is not
/// stored).
pub fn proj_arg_info_of(tc: &mut Tc<'_>, f: QNameId) -> Option<ArgInfoId> {
    let (ty, idx) = {
        let d = definition(tc, f)?;
        let p = is_projection_(&d.the_def)?;
        (d.ty.get(), p.index as usize)
    };
    if idx == 0 {
        return None;
    }
    let (tel, _) = crate::telescope::tele_view_up_to(&mut tc.st.terms, idx, ty);
    if tel.entries.len() != idx {
        return None;
    }
    let e = tel.entries.last()?;
    Some(tc.st.terms.dom(e.dom).info)
}

/// `onlyReduceProjections` (`Monad/Env.hs:109`).
pub fn only_reduce_projections<R>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> R) -> R {
    tc.scoped(
        |e| {
            e.allowed_reductions = AllowedReductions(
                e.allowed_reductions.0 & AllowedReductions::PROJECTION.0,
            );
        },
        k,
    )
}

/// `reduceProjectionLike` (`ProjectionLike.hs:139`): reduce away a top-level
/// projection-like application, and nothing else.
pub fn reduce_projection_like(tc: &mut Tc<'_>, v: TermId) -> TCM<TermId> {
    match proj_view(tc, v)? {
        ProjectionView::ProjectionView { .. } => {
            only_reduce_projections(tc, |tc| crate::reduce::reduce(tc, v))
        }
        _ => Ok(v),
    }
}

/// [`reduce_projection_like`], telling a reduction from a stuck application:
/// `None` when `v` is not a projection-like application or its head did not
/// move (a projection-like function matching on a neutral principal
/// argument).  `reduce` may hand back a fresh handle for the same term, so
/// handle inequality alone says nothing.
pub fn reduce_projection_like_step(tc: &mut Tc<'_>, v: TermId) -> TCM<Option<TermId>> {
    let ProjectionView::ProjectionView { .. } = proj_view(tc, v)? else {
        return Ok(None);
    };
    let r = only_reduce_projections(tc, |tc| crate::reduce::reduce(tc, v))?;
    if r == v {
        return Ok(None);
    }
    let same_head = match (tc.st.terms.view(v), tc.st.terms.view(r)) {
        (Term::Def(f, _), Term::Def(g, _)) => {
            f == g && tc.st.terms.spine(v).len() == tc.st.terms.spine(r).len()
        }
        _ => false,
    };
    Ok(if same_head { None } else { Some(r) })
}

/// `LoneProjectionLikeToLambda` (`ProjectionLike.hs:151`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LoneProjectionLike {
    /// Turn lone projection-like functions into lambdas.
    ToLambda,
    /// Leave them as they are.
    Keep,
}

/// `elimView` (`ProjectionLike.hs:171`): turn prefix projection-like
/// applications into postfix ones, one layer at a time down the principal
/// argument, so that the top spine carries the projection-like functions as
/// `Proj` eliminations.
///
/// # Deviation: iterative
///
/// Upstream recurses on the principal argument.  Its nesting depth is the
/// number of nested projection-like applications, which is user-sized, so
/// this walks down with a stack of pending suffixes and applies them on the
/// way back up.
pub fn elim_view(tc: &mut Tc<'_>, lone: LoneProjectionLike, v: TermId) -> TCM<TermId> {
    // The suffixes `Proj ProjPrefix f : es`, outermost first.
    let mut suffixes: Vec<Vec<Elim>> = Vec::new();
    let mut cur = v;
    let base = loop {
        let w = reduce_projection_like(tc, cur)?;
        match proj_view(tc, w)? {
            ProjectionView::LoneProjectionLike(f) => match lone {
                LoneProjectionLike::ToLambda => {
                    // `Lam ai $ Abs "r" $ Var 0 [Proj ProjPrefix f]`.
                    let Some(ai) = proj_arg_info_of(tc, f) else {
                        return crate::monad::base::impossible();
                    };
                    let body = tc.st.terms.var(
                        Tier::Scratch,
                        0,
                        &[Elim::Proj(common::ProjOrigin::ProjPrefix, f)],
                    );
                    break tc.st.terms.lam(
                        Tier::Scratch,
                        ai,
                        Abs::abs(agda_utils::Symbol::from("r"), body),
                    );
                }
                LoneProjectionLike::Keep => break w,
            },
            ProjectionView::ProjectionView {
                f,
                self_val,
                spine,
                ..
            } => {
                let mut s = Vec::with_capacity(spine.len() + 1);
                s.push(Elim::Proj(common::ProjOrigin::ProjPrefix, f));
                s.extend(spine);
                suffixes.push(s);
                cur = self_val;
            }
            ProjectionView::NoProjection(w) => break w,
        }
    };
    // A projection-like application still stuck on a principal argument that
    // is not neutral (a constructor, literal or lambda) has no postfix form:
    // upstream's `applyE` would reach `__IMPOSSIBLE__` (or `conApp`'s failed
    // field lookup).  Refused rather than built.
    if !suffixes.is_empty()
        && !matches!(
            tc.st.terms.view(base),
            Term::Var(..) | Term::Def(..) | Term::MetaV(..) | Term::DontCare(..) | Term::Dummy(..)
        )
    {
        return Err(TCErr::NotImplemented(
            "elimView: a projection-like application stuck on a non-neutral principal \
             argument",
        ));
    }
    let mut out = base;
    while let Some(s) = suffixes.pop() {
        out = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, out, &s);
    }
    Ok(out)
}

/* -------------------------------------------------------------------------- */
/* eligibleForProjectionLike                                                  */
/* -------------------------------------------------------------------------- */

/// `eligibleForProjectionLike` (`ProjectionLike.hs:195`): data, record,
/// postulate and data/record signatures, looking through `AbstractDefn`.
///
/// `getConstInfo` here is the *visible* definition: in `ConcreteMode` an
/// abstract record reads as `AbstractDefn`, whose payload is still eligible
/// (issue #2682).  A name this port cannot see answers `false`, which only
/// makes fewer functions projection-like.
pub fn eligible_for_projection_like(tc: &Tc<'_>, d: QNameId) -> bool {
    let Some(defn) = crate::opacity::visible_defn(tc.st, &tc.env, d) else {
        return false;
    };
    let mut cur = &defn;
    loop {
        match cur {
            Defn::Datatype(_) | Defn::Record(_) | Defn::Axiom { .. } => return true,
            Defn::DataOrRecSig { .. } => return true,
            Defn::AbstractDefn(inner) => cur = inner,
            Defn::GeneralizableVar { .. }
            | Defn::Function(_)
            | Defn::Primitive(_)
            | Defn::Constructor(_) => return false,
        }
    }
}

/* -------------------------------------------------------------------------- */
/* DropArgs (TypeChecking/DropArgs.hs)                                        */
/* -------------------------------------------------------------------------- */

/// `dropArgs n` on a `Clause`: only `namedClausePats`, the telescope is left
/// intact (`DropArgs.hs:42`).
fn drop_args_clause(n: usize, mut c: Clause) -> Clause {
    let ps: Vec<_> = c.named_pats.iter().skip(n).cloned().collect();
    c.named_pats = ps.into_boxed_slice();
    c
}

/// `instantiateFull` on every leaf body of a case tree, iteratively.
fn instantiate_full_cc(tc: &mut Tc<'_>, cc: &mut CompiledClauses) -> TCM<()> {
    let mut stack: Vec<&mut CompiledClauses> = vec![cc];
    while let Some(node) = stack.pop() {
        match node {
            CompiledClauses::Case(_, br) => {
                let br = &mut **br;
                for (_, wa) in br.con_branches.iter_mut() {
                    stack.push(&mut wa.content);
                }
                if let Some(eb) = br.eta_branch.as_mut() {
                    stack.push(&mut eb.1.content);
                }
                for (_, c) in br.lit_branches.iter_mut() {
                    stack.push(c);
                }
                if let Some(c) = br.catchall_branch.as_mut() {
                    stack.push(&mut **c);
                }
            }
            CompiledClauses::Done(d) => {
                let b2 = crate::meta_vars::instantiate_full::instantiate_full(tc, d.body)?;
                d.body = tc.st.terms.promote(b2).get();
            }
            CompiledClauses::Fail(_) => {}
        }
    }
    Ok(())
}

/// `dropArgs n` on `CompiledClauses` (`DropArgs.hs:66`), iteratively.
/// `None` is upstream's `__IMPOSSIBLE__` (a case on a dropped argument, or a
/// leaf binding fewer than `n` variables).
fn drop_args_cc(n: u32, mut cc: CompiledClauses) -> Option<CompiledClauses> {
    let mut stack: Vec<&mut CompiledClauses> = vec![&mut cc];
    let mut ok = true;
    while let Some(node) = stack.pop() {
        match node {
            CompiledClauses::Case(i, br) => {
                if i.thing < n {
                    ok = false;
                    break;
                }
                i.thing -= n;
                let br = &mut **br;
                for (_, wa) in br.con_branches.iter_mut() {
                    stack.push(&mut wa.content);
                }
                if let Some(eb) = br.eta_branch.as_mut() {
                    stack.push(&mut eb.1.content);
                }
                for (_, c) in br.lit_branches.iter_mut() {
                    stack.push(c);
                }
                if let Some(c) = br.catchall_branch.as_mut() {
                    stack.push(&mut **c);
                }
            }
            CompiledClauses::Done(d) => {
                if d.bound_vars.len() < n as usize {
                    ok = false;
                    break;
                }
                let xs: Vec<_> = d.bound_vars.iter().skip(n as usize).cloned().collect();
                d.bound_vars = xs.into_boxed_slice();
            }
            CompiledClauses::Fail(xs) => {
                if xs.len() < n as usize {
                    ok = false;
                    break;
                }
                let ys: Vec<_> = xs.iter().skip(n as usize).cloned().collect();
                *xs = ys.into_boxed_slice();
            }
        }
    }
    drop(stack);
    ok.then_some(cc)
}

/* -------------------------------------------------------------------------- */
/* makeProjection                                                             */
/* -------------------------------------------------------------------------- */

/// `isRecordExpression` (`ProjectionLike.hs:357`).
fn is_record_expression(tc: &Tc<'_>, v: TermId) -> bool {
    matches!(
        tc.st.terms.term(v),
        Term::Con(_, ConOrigin::ConORec | ConOrigin::ConORecWhere, _)
    )
}

/// `reduceDefCopies v` (`TypeChecking/Reduce.hs:880`): unfold the head of
/// `v` while it is a module-application copy (`reduceDefCopy`,
/// `Reduce.hs:842`), and reduce nothing else.
///
/// A copy is unfolded by `whnf` restricted to that one name
/// (`OnlyReduceDefs {f}`, as `injectivity`'s `reduce_head` does), which
/// instantiates the copy's single clause `f Γ = x ts'` and stops at the next
/// head, since that one is not in the allowed set.  A `Con` head is left
/// alone: a constructor is never `eligibleForProjectionLike`, which is all
/// the one caller asks.
///
/// `None` when a copy head did not unfold here (e.g. one this port's reducer
/// will not open in the current abstract mode, where upstream's `appDefE_`
/// would).  The caller must then not read the un-unfolded arguments -- that
/// is exactly `Fail/Issue8686ModuleApp` -- and treats the domain as a
/// port-only "not a candidate".
pub(crate) fn reduce_def_copies(tc: &mut Tc<'_>, v: TermId) -> TCM<Option<TermId>> {
    let mut v = v;
    // One copy indirection per round; chains are as long as the nesting of
    // module applications.
    for _ in 0..1024 {
        let Term::Def(f, _) = tc.st.terms.view(v) else {
            return Ok(Some(v));
        };
        if !definition(tc, f).is_some_and(|d| d.copy) {
            return Ok(Some(v));
        }
        // A fresh scratch node, so that the narrowed result is never written
        // to the whnf memo under `v`'s id.
        let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
        let fresh = tc.st.terms.def(Tier::Scratch, f, &es);
        let only: rustc_hash::FxHashSet<QNameId> = std::iter::once(f).collect();
        let r = tc.scoped(
            |e| {
                std::rc::Rc::make_mut(&mut e.cold).reduce_defs =
                    crate::monad::base::ReduceDefs::OnlyReduceDefs(std::rc::Rc::new(only))
            },
            |tc| crate::reduce::whnf(tc, fresh),
        )?;
        let r = *r.value();
        if let Term::Def(g, _) = tc.st.terms.view(r) {
            if g == f {
                return Ok(None);
            }
        }
        v = r;
    }
    Ok(None)
}

/// `candidateArgs [] t` (`ProjectionLike.hs:418`): every `(d, n)` such that
/// the `n`-th domain (from 0) of `t`, after `reduceDefCopies`, is `d`
/// applied to exactly the `n` preceding variables, relevantly, with `d`
/// eligible.
///
/// # Upstream's fix of issue #8686, not the 2.9.0 binary
///
/// The 2.9.0 release read the domain as written, so a domain `N.D B` whose
/// copy `N.D` reduces to `M.D ⊤` counted as `D` applied to the variable `B`;
/// the function was made projection-like, dropping `B` and "reconstructing"
/// it as `⊤` -- a proof of `true ≡ false` (`Fail/Issue8686ModuleApp`).
/// Upstream's newer source (commit 15fdea9188, `ProjectionLike.hs:434`)
/// first removes copy indirections with `reduceDefCopies`, and that is what
/// is ported here.  An honest copy (`open M Γ` inside a module whose
/// parameters are `Γ`, the common case) unfolds to the original applied to
/// the same variables and is a candidate under both.
///
/// The `bool` is set when a copy head could not be unfolded here (see
/// [`reduce_def_copies`]); that domain is not a candidate, and the caller
/// reports its verdict as one of this port's own.
fn candidate_args(tc: &mut Tc<'_>, t: Type) -> TCM<(Vec<(QNameId, u32)>, bool)> {
    let mut skipped_copy = false;
    let mut out = Vec::new();
    let mut k: u32 = 0;
    let mut cur = t.term;
    // The domains passed so far: the context `reduceDefCopies` runs in.
    let mut prefix = crate::syntax_internal::Tele::empty();
    loop {
        let Term::Pi(dom, cod) = tc.st.terms.view(cur) else {
            break;
        };
        // `if null vs then continue`.
        if k > 0 {
            let a0 = tc.st.terms.dom(dom).value;
            // `reduceDefCopies (unEl (unDom a))`.
            let is_copy_head = match tc.st.terms.view(a0) {
                Term::Def(d, _) => definition(tc, d).is_some_and(|def| def.copy),
                _ => false,
            };
            let a = if is_copy_head {
                let p = prefix.clone();
                let r = tc.in_top_context(|tc| {
                    tc.add_context_tele(&p, |tc| reduce_def_copies(tc, a0))
                })?;
                skipped_copy |= r.is_none();
                r
            } else {
                Some(a0)
            };
            if let Some((d, a)) = a.and_then(|a| match tc.st.terms.view(a) {
                Term::Def(d, _) => Some((d, a)),
                _ => None,
            }) {
                if eligible_for_projection_like(tc, d) {
                    // `Just us <- allApplyElims es, all (not . isIrrelevant) us,
                    //  vs == map unArg us`, with `vs = [var (k-1), …, var 0]`.
                    let es = tc.st.terms.spine(a).to_vec();
                    let good = es.len() == k as usize
                        && es.iter().enumerate().all(|(j, e)| match e {
                            Elim::Apply(i, u) => {
                                !common::is_irrelevant(tc.st.terms.arg_info(*i))
                                    && matches!(
                                        tc.st.terms.view(*u),
                                        Term::Var(x, _) if x == k - 1 - j as u32
                                            && tc.st.terms.spine(*u).is_empty()
                                    )
                            }
                            _ => false,
                        });
                    if good {
                        out.push((d, k));
                    }
                }
            }
        }
        // `candidateRec NoAbs{} = return []`.
        if cod.kind != AbsKind::Abs {
            break;
        }
        prefix.extend(cod.name, dom);
        cur = cod.body.term;
        k += 1;
    }
    Ok((out, skipped_copy))
}

/// `onlyMatch n ps` (`ProjectionLike.hs:384`).
fn only_match(n: usize, ps: &[common::NamedArg<crate::syntax_internal::DeBruijnPattern>]) -> bool {
    fn no_match(p: &crate::syntax_internal::DeBruijnPattern) -> bool {
        matches!(p, Pattern::VarP(..) | Pattern::DotP(..) | Pattern::IApplyP(..))
    }
    let (ps0, ps1) = ps.split_at(n.min(ps.len()));
    let shallow = ps1.first().is_none_or(|p| match &p.thing.thing {
        Pattern::ConP(_, _, qs) => qs.iter().all(|q| no_match(&q.thing.thing)),
        _ => true,
    });
    shallow
        && ps0.iter().all(|p| no_match(&p.thing.thing))
        && ps1.iter().skip(1).all(|p| no_match(&p.thing.thing))
}

/// `nonOccur n cl` (`ProjectionLike.hs:372`).
fn non_occur(tc: &mut Tc<'_>, n: usize, cl: &Clause) -> TCM<bool> {
    let Some(perm) = crate::coverage::split::db_pat_perm(&cl.named_pats) else {
        // `fromMaybe __IMPOSSIBLE__ $ clausePerm cl`: not a candidate.
        return Ok(false);
    };
    let picks = perm.picks();
    // `take n p == [0..n - 1]`.
    if picks.len() < n || !picks[..n].iter().enumerate().all(|(i, &x)| x == i) {
        if std::env::var_os("RAGDA_PROJECTION_LIKE_TRACE").is_some() {
            eprintln!("tc.proj.like:   perm {:?} (n = {n})", picks);
        }
        return Ok(false);
    }
    if !only_match(n, &cl.named_pats) {
        if std::env::var_os("RAGDA_PROJECTION_LIKE_TRACE").is_some() {
            eprintln!("tc.proj.like:   matches on a non-principal argument");
        }
        return Ok(false);
    }
    // `checkBody m n b` with `b = compiledClauseBody cl`, `m = size
    // (concatMap patternVars ps)` (dot patterns included).
    let m = perm.range() as u32;
    let Some(body) = cl.body else {
        // Absurd clauses are excluded before this is reached.
        return Ok(false);
    };
    let tier = Tier::of(body.raw());
    let rho = crate::telescope::renaming_r(&mut tc.st.terms, tier, &perm);
    let b = crate::substitute::apply_subst_term(&mut tc.st.terms, tier, rho, body);
    // Upstream's clause bodies are `instantiateFull`ed when the clauses are
    // added; this port's may still hold solved metas, whose spines (the
    // whole clause context) would read as occurrences of every parameter.
    let b = crate::meta_vars::instantiate_full::instantiate_full(tc, b)?;
    let n = n as u32;
    let bad = crate::free::any_free_var(
        &mut tc.st.terms,
        |x| m.saturating_sub(n) <= x && x < m,
        &b,
    );
    if bad && std::env::var_os("RAGDA_PROJECTION_LIKE_TRACE").is_some() {
        let es: Vec<String> = tc.st.terms.spine(b).iter().map(|e| match e { Elim::Apply(_, u) => format!("{:?}", tc.st.terms.term(*u)), o => format!("{o:?}") }).collect();
        eprintln!("tc.proj.like:   a parameter occurs in the body {:?} {es:?} (m = {m})", tc.st.terms.view(b));
    }
    Ok(!bad)
}

/// What [`decide_projection_like`] concluded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Decision {
    /// Projection-like in argument `n` (from 0) for type `d`.
    Make(QNameId, u32),
    /// Not projection-like.  `port_only` is set when the reason is one of
    /// this port's own restrictions (a copy-headed domain, an extended
    /// lambda, a definition that is not readable here), so upstream may well
    /// have made it projection-like.
    No { why: &'static str, port_only: bool },
}

/// The decision half of `makeProjection x` (`ProjectionLike.hs:251`), with
/// no effect on the signature; ignores the gate and `--projection-like`.
/// [`make_projection`] is this followed by the rewrite.
///
/// Runs on a single non-mutual function after its mutual checks
/// (`Rules/Decl.hs:533`) and on every module copy (`Monad/Signature.hs:655`).
/// When every condition holds, the function's clauses, case tree, polarity
/// and occurrences lose their first `n` arguments and `funProjection`
/// becomes `Right Projection{ projProper = Nothing, projIndex = n + 1 }`.
pub fn decide_projection_like(tc: &mut Tc<'_>, x: QNameId) -> TCM<Decision> {
    macro_rules! no {
        ($why:expr) => {{
            return Ok(Decision::No { why: $why, port_only: false });
        }};
        ($why:expr, port) => {{
            return Ok(Decision::No { why: $why, port_only: true });
        }};
    }
    let Some(did) = tc.st.def_id(x) else {
        no!("not in the signature", port);
    };
    let Some(defn) = tc.st.definition(did).cloned() else {
        no!("not decoded", port);
    };
    // "projection-like functions cannot be irrelevant" (#5809).
    if common::is_irrelevant(&defn.modality) {
        no!("projection-like functions cannot be irrelevant");
    }
    let Defn::Function(fd) = &defn.the_def else {
        no!("not a function");
    };
    if fd.clauses.iter().any(|c| c.body.is_none()) {
        no!("projection-like functions cannot have absurd clauses");
    }
    // A module application's copies hold scratch bodies that may be
    // deferred: force each head first.
    let bodies: Vec<TermId> = fd.clauses.iter().filter_map(|c| c.body).collect();
    for &b in &bodies {
        tc.st.terms.force(b);
    }
    if bodies.iter().any(|&b| is_record_expression(tc, b)) {
        no!("projection-like functions cannot have record rhss");
    }
    // `funProjection = Left MaybeProjection`.
    if fd.projection.is_some() || fd.flags.has(FunctionFlags::NEVER_PROJECTION) {
        no!("already projection like, or NOT_PROJECTION_LIKE");
    }
    // `funInv = NotInjective`.
    if !matches!(fd.inv, crate::injectivity::FunctionInverse::NotInjective) {
        no!("injective functions can't be projections");
    }
    // `funMutual = Just []`: "only consider non-mutual funs".  `Nothing`
    // ("mutuality check has not run yet") is not a candidate either.
    match &fd.mutual {
        Some(m) if m.is_empty() => {}
        _ => no!("mutual functions can't be projections (or mutuality not yet known)"),
    }
    // `funOpaque = TransparentDef`, `not (def ^. funAbstract)`.
    if fd.opaque != IsOpaque::TransparentDef
        || fd.abstr != IsAbstract::ConcreteDef
        || fd.flags.has(FunctionFlags::ABSTRACT)
    {
        no!("abstract or opaque functions can't be projections");
    }
    // Upstream's `funSplitTree`; this port never stores one (and a function
    // with one is not something this transcription has been checked against).
    // (A system lambda's `ext_lam` is new and does not change the answer it
    // got before it was recorded.)
    if fd.split_tree.is_some()
        || fd.treeless.is_some()
        || fd.ext_lam.is_some_and(|(_, k)| k != crate::monad::state::EXT_LAM_SYSTEM)
    {
        no!("split tree, treeless or extended lambda", port);
    }
    let (ps0, skipped_copy) = candidate_args(tc, defn.ty.get())?;
    if ps0.is_empty() {
        if skipped_copy {
            no!("no candidates found (a copy-headed domain did not unfold here)", port);
        }
        no!("no candidates found");
    }
    // `recursive`: `funMutual = Just []` already excludes it here.
    // `lastMaybe (filter (checkOccurs cls . snd) ps0)`.
    let mut chosen = None;
    for &(d, n) in &ps0 {
        let mut all = true;
        for c in fd.clauses.iter() {
            if !non_occur(tc, n as usize, c)? {
                all = false;
                break;
            }
        }
        if all {
            chosen = Some((d, n));
        }
    }
    let Some((d, n)) = chosen else {
        if skipped_copy {
            no!("occurs check failed (a copy-headed domain did not unfold here)", port);
        }
        no!("occurs check failed");
    };
    Ok(Decision::Make(d, n))
}

/// `makeProjection x` (`ProjectionLike.hs:251`): [`decide_projection_like`],
/// then the rewrite.
pub fn make_projection(tc: &mut Tc<'_>, x: QNameId) -> TCM<()> {
    if !enabled(tc) {
        return Ok(());
    }
    let (d, n) = match decide_projection_like(tc, x)? {
        Decision::Make(d, n) => (d, n),
        Decision::No { why, .. } => {
            // `reportSLn "tc.proj.like" 30`, on stderr when
            // `RAGDA_PROJECTION_LIKE_TRACE` is set.
            if std::env::var_os("RAGDA_PROJECTION_LIKE_TRACE").is_some() {
                eprintln!("tc.proj.like: {}: {}", tc.st.terms.qname(x), why);
            }
            return Ok(());
        }
    };
    let Some(did) = tc.st.def_id(x) else {
        return Ok(());
    };
    let Some(defn) = tc.st.definition(did).cloned() else {
        return Ok(());
    };
    let Defn::Function(fd) = &defn.the_def else {
        return Ok(());
    };

    // `__CRASH_WHEN__ "tc.proj.like.crash" 1000` (`ProjectionLike.hs:297`):
    // agda fails with an internal error here; this build refuses.
    if tc.st.pragma_options().crash_proj_like {
        return Err(crate::monad::base::TCErr::NotImplemented(
            "__CRASH_WHEN__ tc.proj.like.crash 1000 reached (ProjectionLike.hs:297): \
             agda fails with an internal error here",
        ));
    }
    // "Yes, we are projection-like!"  (`-v tc.proj.like:10`'s report, on
    // stderr when `RAGDA_PROJECTION_LIKE_TRACE` is set.)
    if std::env::var_os("RAGDA_PROJECTION_LIKE_TRACE").is_some() {
        eprintln!(
            "tc.proj.like: {} is projection like in argument {} for type {}",
            tc.st.terms.qname(x),
            n,
            tc.st.terms.qname(d)
        );
    }
    // The bodies are `instantiateFull`ed first (upstream's already are; see
    // `non_occur`): a solved meta's spine names every clause variable,
    // dropped parameters included, and the dropped case-tree leaves no longer
    // bind those.
    let mut cls: Vec<Clause> = Vec::with_capacity(fd.clauses.len());
    for c in fd.clauses.iter() {
        let mut c = c.clone();
        if let Some(b) = c.body {
            let b2 = crate::meta_vars::instantiate_full::instantiate_full(tc, b)?;
            c.body = Some(tc.st.terms.promote(b2).get());
        }
        cls.push(drop_args_clause(n as usize, c));
    }
    let compiled = match fd.compiled {
        None => None,
        Some(id) => {
            let Some(tree) = tc.st.cc_tree(id) else {
                return Ok(());
            };
            let mut t1 = (*tree).clone();
            instantiate_full_cc(tc, &mut t1)?;
            let Some(t2) = drop_args_cc(n, t1) else {
                return Err(TCErr::NotImplemented(
                    "makeProjection: the case tree splits on a dropped argument \
                     (DropArgs.hs __IMPOSSIBLE__)",
                ));
            };
            Some(tc.st.add_cc(t2))
        }
    };
    let p_index = n + 1;
    // `unless (length tel == pIndex) __IMPOSSIBLE__`.
    let (tel, _) = crate::telescope::tele_view_up_to(&mut tc.st.terms, p_index as usize, defn.ty.get());
    if tel.entries.len() != p_index as usize {
        return crate::monad::base::impossible();
    }
    let mut new_fd = fd.clone();
    new_fd.projection = Some(Box::new(Projection {
        orig: None,
        from_type: d,
        index: p_index,
        like_orig: Some(x),
    }));
    new_fd.clauses = cls.into_boxed_slice();
    new_fd.compiled = compiled;
    // `funInv = dropArgs n NotInjective = NotInjective`.
    let pol: Box<[_]> = defn.polarity.iter().skip(n as usize).copied().collect();
    let occ: Vec<_> = defn.arg_occurrences.iter().skip(n as usize).copied().collect();
    tc.st.patch_defn(did, DefnPatch::TheDef(Box::new(Defn::Function(new_fd))));
    tc.st.patch_defn(did, DefnPatch::DefPolarity(pol));
    tc.st.patch_defn(did, DefnPatch::DefArgOccurrences(occ));
    tc.st.patch_defn(did, DefnPatch::DefDisplay(Box::new([])));
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* inferNeutral / computeDefType                                              */
/* -------------------------------------------------------------------------- */

/// Where [`infer_neutral`] could not see a `Pi` or a path: upstream's
/// `patternViolation . getBlocker` when the type is blocked; otherwise a
/// refusal (upstream's `__IMPOSSIBLE__` territory).
fn stuck_type<T>(tc: &mut Tc<'_>, t: Type) -> TCM<T> {
    let b = crate::reduce::whnf(tc, t.term)?;
    match b {
        crate::syntax_internal::Blocked::Blocked(blk, _) => {
            crate::monad::base::pattern_violation(blk)
        }
        crate::syntax_internal::Blocked::NotBlocked(..) => Err(TCErr::NotImplemented(
            "inferNeutral: a spine that does not fit its head's type \
             (TypeChecking/ProjectionLike.hs:454)",
        )),
    }
}

/// `inferNeutral u` (`ProjectionLike.hs:454`): the type of a neutral term,
/// by walking its head's type along its spine.  The arguments are not
/// checked.
///
/// Precondition: `u` is not a projection-like function in prefix form
/// (it has been through [`elim_view`]).
pub fn infer_neutral(tc: &mut Tc<'_>, u: TermId) -> TCM<Type> {
    let (mut t, head): (Type, TermId) = match tc.st.terms.view(u) {
        Term::Var(i, _) => {
            let Some(a) = crate::conversion::elims::type_of_bv_shifted(tc, i) else {
                return crate::monad::base::impossible();
            };
            (a, tc.st.terms.var(Tier::Scratch, i, &[]))
        }
        Term::Def(f, _) => {
            // "f is not a lone projection-like function, see precondition."
            if is_relevant_projection(tc, f).is_some_and(|p| p.orig.is_none() && p.index > 0) {
                return crate::monad::base::impossible();
            }
            let Some(d) = definition(tc, f) else {
                return crate::monad::base::pattern_violation(
                    crate::syntax_internal::Blocker::UnblockOnDef(f),
                );
            };
            (d.ty.get(), tc.st.terms.def(Tier::Scratch, f, &[]))
        }
        Term::MetaV(m, _) => (
            crate::meta_vars::meta_type(tc, m)?,
            tc.st.terms.meta_v(Tier::Scratch, m, &[]),
        ),
        _ => {
            return Err(TCErr::NotImplemented(
                "inferNeutral: non-inferable term (ProjectionLike.hs:480)",
            ))
        }
    };
    let es: Vec<Elim> = tc.st.terms.spine(u).to_vec();
    let mut hd = head;
    for e in es {
        match e {
            Elim::Apply(_, v) | Elim::IApply(_, _, v) => {
                match crate::telescope::pi_apply_m(tc, t, &[v])? {
                    Some(t2) => t = t2,
                    None => return stuck_type(tc, t),
                }
            }
            Elim::Proj(o, f) => {
                // "@projectTyped@ expects the type to be reduced."
                let red = crate::reduce::reduce(tc, t.term)?;
                let tr = Type { sort: t.sort, term: red };
                match crate::conversion::elims::project_typed(tc, hd, tr, o, f)? {
                    Some((_, t2)) => t = t2,
                    None => {
                        return Err(TCErr::NotImplemented(
                            "inferNeutral: projectTyped failed (ProjectionLike.hs:497 \
                             __IMPOSSIBLE__)",
                        ))
                    }
                }
            }
        }
        hd = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, hd, &[e]);
    }
    Ok(t)
}

/// `computeDefType f es` (`ProjectionLike.hs:504`): the head type of a `Def`
/// application.  For a projection-like `f` the parameters are recovered from
/// the type of the principal argument.
pub fn compute_def_type(tc: &mut Tc<'_>, f: QNameId, es: &[Elim]) -> TCM<Type> {
    let (ty, pargs) = match definition(tc, f) {
        Some(d) => (d.ty.get(), projection_args(d)),
        None => {
            return crate::monad::base::pattern_violation(
                crate::syntax_internal::Blocker::UnblockOnDef(f),
            )
        }
    };
    if pargs == 0 {
        return Ok(ty);
    }
    let Some(Elim::Apply(_, arg)) = es.first().copied() else {
        return Ok(ty);
    };
    // "infer crashes on non-inferable terms, e.g. applications of
    // projection-like functions. Hence we bring them into postfix form."
    let v = elim_view(tc, LoneProjectionLike::ToLambda, arg)?;
    let targ = infer_neutral(tc, v)?;
    // `abortIfBlocked targ`.
    let b = crate::reduce::whnf(tc, targ.term)?;
    let targ = match b {
        crate::syntax_internal::Blocked::Blocked(blk, _) => {
            return crate::monad::base::pattern_violation(blk)
        }
        crate::syntax_internal::Blocked::NotBlocked(_, t) => Type { sort: targ.sort, term: t },
    };
    match crate::conversion::elims::def_type_at(tc, f, targ)? {
        Some(t) => Ok(t),
        // `fromMaybeM __IMPOSSIBLE__`.
        None => Err(TCErr::NotImplemented(
            "computeDefType: the parameters of a projection-like function could not be \
             recovered from its principal argument (ProjectionLike.hs:527)",
        )),
    }
}
