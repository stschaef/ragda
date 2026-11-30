//! `Agda.TypeChecking.Polarity`: the variance of a definition's arguments.
//!
//! # Why this module is a soundness fix and not a parity gain
//!
//! [`crate::conversion`] already consults
//! [`Definition::polarity`](crate::monad::state::Definition::polarity):
//! `compareDef` reads it through `getPolarity'` and `compareElims` skips an
//! argument whose polarity is
//! [`Polarity::Nonvariant`](crate::monad::state::Polarity::Nonvariant).  What
//! was missing was the *writer* — nothing set the field, so it was `[]`,
//! `nextPolarity []` is `Invariant`, and every argument of every definition was
//! compared.
//!
//! Comparing more than upstream sounds conservative.  It is not.  Comparing an
//! argument **solves the metavariables in it**, and upstream leaves them
//! unsolved on purpose:
//!
//! ```agda
//! ConstA : Unit → Set → Set
//! ConstA tt _ = A          -- second argument Unused, hence Nonvariant
//! a : ConstA x B
//! a = f _                  -- f : (Z : Set) → ConstA x Z
//! ```
//!
//! `agda` skips the `Nonvariant` argument when it compares `ConstA x ?0` with
//! `ConstA x B`, so `?0` is still open at the end of the module and
//! `[UnsolvedMetaVariables]` fires.  Without polarity the port unified `?0 := B`,
//! the meta closed, `checkSolvedMetas` had nothing to report, and
//! `test/Fail/Issue7669Unify` — a file `agda` rejects — **exited 0**.
//!
//! # Deviations from the Haskell original
//!
//! * **`sizePolarity` is not ported.**  It is guarded by `sizedTypesOption`
//!   upstream and `--sized-types` is off by default in 2.9.0, so the whole
//!   function is `return pol0` under the flags this port supports.  It is also
//!   the only caller of `isSizeType` here, which is `Monad/SizedTypes.hs`,
//!   unported.  The same absence shows up inside [`dependent_polarity`]'s
//!   `phantom`, where upstream asks `isSizeType` to decide whether a
//!   data parameter that positivity called `Unused` should stay `Nonvariant`
//!   rather than becoming a phantom: with sized types off the answer is always
//!   "not a size type", i.e. the `q` branch, which is the *less* `Nonvariant`
//!   and therefore the safer one.
//! * **`dependentPolarity` is iterative.**  Upstream recurses down the `Pi`
//!   spine in `StateT VarSet ReduceM`; here the spine is collected in a forward
//!   pass and the polarities are decided in a backward one, which is the same
//!   order of effects on the `VarSet` and avoids
//!   recursion over user-controlled depth.  The spine is cut at
//!   `ps.len()` either way, so the two agree on where they stop.
//! * **`inConcreteOrAbstractMode` is not available.**  Upstream runs both
//!   passes under it so that an `abstract` definition is analysed by its real
//!   body.  This port has no abstract mode in `TCEnv`, so
//!   [`concrete_defn`] unwraps
//!   [`Defn::AbstractDefn`](crate::monad::state::Defn::AbstractDefn)
//!   directly.  That matters for `enablePhantomTypes`, which has to see
//!   `Datatype`/`Record` to turn a `Nonvariant` parameter back into a
//!   `Covariant` one; leaving it wrapped would leave parameters `Nonvariant`,
//!   which is the direction that *skips* comparisons.

use agda_utils::VarSet;

use crate::free;
use crate::monad::base::{Tc, TCM};
use crate::monad::state::{DefId, Defn, DefnPatch, Definition, Polarity};
use crate::positivity::occurrence::Occurrence;
use crate::syntax_internal::{AbsKind, DomId, QNameId, Tele, Term, Type};

/* -------------------------------------------------------------------------- */
/* The polarity lattice                                                       */
/* -------------------------------------------------------------------------- */

/// `neg`: swap monotone and antitone.
#[must_use]
pub fn neg(p: Polarity) -> Polarity {
    match p {
        Polarity::Covariant => Polarity::Contravariant,
        Polarity::Contravariant => Polarity::Covariant,
        Polarity::Invariant => Polarity::Invariant,
        Polarity::Nonvariant => Polarity::Nonvariant,
    }
}

/// `composePol`: the polarity of a composition.
#[must_use]
pub fn compose_pol(a: Polarity, b: Polarity) -> Polarity {
    match (a, b) {
        (Polarity::Nonvariant, _) | (_, Polarity::Nonvariant) => Polarity::Nonvariant,
        (Polarity::Invariant, _) => Polarity::Invariant,
        (Polarity::Covariant, x) => x,
        (Polarity::Contravariant, x) => neg(x),
    }
}

/// `polFromOcc`: the positivity checker's verdict, read as a variance.
#[must_use]
pub fn pol_from_occ(o: Occurrence) -> Polarity {
    match o {
        Occurrence::GuardPos | Occurrence::StrictPos | Occurrence::JustPos => Polarity::Covariant,
        Occurrence::JustNeg => Polarity::Contravariant,
        Occurrence::Mixed => Polarity::Invariant,
        Occurrence::Unused => Polarity::Nonvariant,
    }
}

/// `purgeNonvariant`: replace `Nonvariant` by `Covariant`.
fn purge_nonvariant(ps: &mut [Polarity]) {
    for p in ps {
        if *p == Polarity::Nonvariant {
            *p = Polarity::Covariant;
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Auxiliary                                                                  */
/* -------------------------------------------------------------------------- */

/// `theDef` after `inConcreteOrAbstractMode`; see the module note.
fn concrete_defn(d: &Defn) -> &Defn {
    let mut d = d;
    while let Defn::AbstractDefn(inner) = d {
        d = inner;
    }
    d
}

/// `droppedPars` (`Monad/Signature.hs:1612`): how many leading arguments the
/// *recorded type* has that the definition's own argument occurrences do not
/// cover.
pub(crate) fn dropped_pars(def: &Definition) -> usize {
    match concrete_defn(&def.the_def) {
        // `projectionArgs = maybe 0 (max 0 . pred . projIndex) . isRelevantProjection_`
        Defn::Function(f) => f
            .projection
            .as_ref()
            .map_or(0, |p| p.index.saturating_sub(1) as usize),
        Defn::Constructor(c) => c.n_pars as usize,
        _ => 0,
    }
}

/// `enablePhantomTypes`: a data or record *parameter* that positivity called
/// `Unused` becomes `Covariant`, because parameters are used as phantom
/// arguments all over the test suite.
fn enable_phantom_types(d: &Defn, pol: &[Polarity]) -> Vec<Polarity> {
    let np = match concrete_defn(d) {
        Defn::Datatype(dt) => dt.n_pars as usize,
        // `recPars`.  `RecordData` has no such field; `recTel` is
        // `parameters ++ fields` and `fields` has one entry per field, so the
        // count comes from the two things that must agree — the same
        // derivation `positivity::check` and `termination::term_check` make,
        // and for the same reason.
        Defn::Record(r) => r.tel.entries.len().saturating_sub(r.fields.len()),
        _ => return pol.to_vec(),
    };
    let mut out = pol.to_vec();
    let np = np.min(out.len());
    purge_nonvariant(&mut out[..np]);
    out
}

/* -------------------------------------------------------------------------- */
/* The pass                                                                   */
/* -------------------------------------------------------------------------- */

/// `setPolarity q ps`.
fn set_polarity(tc: &mut Tc<'_>, d: DefId, ps: &[Polarity]) {
    let same = tc
        .st
        .definition(d)
        .is_some_and(|def| &*def.polarity == ps);
    if same {
        return;
    }
    tc.st
        .patch_defn(d, DefnPatch::DefPolarity(ps.to_vec().into_boxed_slice()));
}

/// `replicate npars Nonvariant ++ map polFromOcc (defArgOccurrences def)`.
fn pol_from_positivity(def: &Definition) -> (usize, Vec<Polarity>) {
    let npars = dropped_pars(def);
    let mut pol0: Vec<Polarity> = vec![Polarity::Nonvariant; npars];
    pol0.extend(def.arg_occurrences.iter().copied().map(pol_from_occ));
    (npars, pol0)
}

/// `polarityFromPositivity`: the crude first approximation a mutual block needs
/// before any member of it can be refined.
fn polarity_from_positivity(tc: &mut Tc<'_>, x: QNameId) {
    let Some(did) = tc.st.def_id(x) else { return };
    let Some(def) = tc.st.definition(did) else {
        return;
    };
    let (npars, pol0) = pol_from_positivity(def);
    set_polarity(tc, did, &pol0[npars.min(pol0.len())..]);
}

/// `computePolarity`: the main function of `TypeChecking/Polarity.hs`.
///
/// Runs after `checkStrictlyPositive` on the same mutual block, because it is
/// the argument occurrences that pass computes that it reads.
pub fn compute_polarity(tc: &mut Tc<'_>, xs: &[QNameId]) -> TCM<()> {
    if !tc.st.policy().polarity_inference {
        return Ok(());
    }

    // `when (length xs >= 2) $ mapM_ polarityFromPositivity xs` (issue #2554).
    if xs.len() >= 2 {
        for &x in xs {
            polarity_from_positivity(tc, x);
        }
    }

    for &x in xs {
        let Some(did) = tc.st.def_id(x) else { continue };
        let Some(def) = tc.st.definition(did) else {
            continue;
        };
        let (npars, pol0) = pol_from_positivity(def);
        // `pol1 <- sizePolarity x pol0`.
        let pol1 = size_polarity(tc, x, pol0)?;
        let Some(def) = tc.st.definition(did) else {
            continue;
        };
        let qs = enable_phantom_types(&def.the_def, &pol1);
        let ty = def.ty.get();
        // "Instantiation takes place in Rules.Decl.instantiateDefinitionType"
        // (`Polarity.hs:161`; `Decl.hs:281`, which runs `instantiateFull` on
        // every type of the block before the mutual checks).  This port does
        // not write the instantiated type back, so it is instantiated here:
        // `dependentPolarity`'s free-variable test is not in the monad, and a
        // solved-but-uninstantiated meta in the type (`{m : _28 n i}`, the
        // type of an implicit binder of a `where` function) makes every
        // module parameter it was applied to look like a dependency, so an
        // unused parameter came out `Invariant` (`Succeed/Issue44`).
        let ty = crate::meta_vars::instantiate_full::instantiate_full_type(tc, ty)?;
        // `forM_ xs $ \ x -> inConcreteOrAbstractMode x $ \ def -> …`
        // (`Polarity.hs:136`): `dependentPolarity` reduces `x`'s type in
        // `x`'s own reducibility environment.
        let pol = crate::opacity::in_concrete_or_abstract_mode(tc, did, |tc| {
            dependent_polarity(tc, ty, &qs, &pol1)
        })?;
        if std::env::var_os("RAGDA_POLARITY_DEBUG").is_some() {
            eprintln!(
                "polarity: {} npars={npars} occ={:?} pol1={pol1:?} pol={pol:?}",
                tc.st.terms.qname(x),
                tc.st.definition(did).map(|d| d.arg_occurrences.to_vec())
            );
        }
        set_polarity(tc, did, &pol[npars.min(pol.len())..]);
    }
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* dependentPolarity                                                          */
/* -------------------------------------------------------------------------- */

/// One `Pi` of the spine, as the forward pass recorded it.
struct Step {
    dom: DomId,
    /// `Abs` (the binder extends the context) rather than `NoAbs`.
    is_abs: bool,
    p: Polarity,
    q: Polarity,
}

/* -------------------------------------------------------------------------- */
/* Sized types (Polarity.hs:276-370)                                          */
/* -------------------------------------------------------------------------- */

/// `p /\ q`: the infimum.
fn meet(p: Polarity, q: Polarity) -> Polarity {
    match (p, q) {
        (Polarity::Nonvariant, b) => b,
        (a, Polarity::Nonvariant) => a,
        (a, b) if a == b => a,
        _ => Polarity::Invariant,
    }
}

/// `polarity i a = getLeastPolarity $ polarity' i Covariant a`
/// (`Polarity.hs:373`): the least polarity of de Bruijn index `i` in `a`.
/// Iterative, with an explicit stack of (term, index, root polarity); the
/// `Invariant` short cut is upstream's `LeastPolarity` semigroup.
///
/// # Deviation from the Haskell original
///
/// A `Level` that mentions `i` at all counts as `Invariant` rather than
/// being taken apart: the only reader is [`size_polarity`], where a lower
/// polarity can only fail its check (an invariant size index), never pass it.
fn least_polarity(tc: &mut Tc<'_>, i: u32, a: crate::syntax_internal::TermId) -> TCM<Polarity> {
    use crate::syntax_internal::Elim;
    let mut acc = Polarity::Nonvariant;
    let mut stack: Vec<(crate::syntax_internal::TermId, u32, Polarity)> = vec![(a, i, Polarity::Covariant)];
    let push_elims = |stack: &mut Vec<_>, es: &[Elim], k: u32, ps: &dyn Fn(usize) -> Polarity| {
        for (n, e) in es.iter().enumerate() {
            match *e {
                Elim::Apply(_, t) => stack.push((t, k, ps(n))),
                Elim::Proj(..) => {}
                Elim::IApply(x, y, r) => {
                    stack.push((x, k, ps(n)));
                    stack.push((y, k, ps(n)));
                    stack.push((r, k, ps(n)));
                }
            }
        }
    };
    while let Some((t, k, p)) = stack.pop() {
        if acc == Polarity::Invariant {
            break;
        }
        let v = crate::reduce::instantiate(tc, t)?;
        let v = tc.st.terms.force(v);
        match tc.st.terms.view(v) {
            Term::Var(n, _) => {
                if n == k {
                    acc = meet(acc, p);
                }
                let es = tc.st.terms.spine(v).to_vec();
                push_elims(&mut stack, &es, k, &|_| Polarity::Invariant);
            }
            Term::Lam(_, b) => stack.push((b.body, k + u32::from(!b.is_no_abs()), p)),
            Term::Lit(_) | Term::Sort(_) | Term::Dummy(..) => {}
            Term::Level(_) => {
                if free::free_in(&mut tc.st.terms, k, &v) {
                    acc = meet(acc, Polarity::Invariant);
                }
            }
            Term::Def(x, _) => {
                let pols: Vec<Polarity> = tc
                    .st
                    .def_id(x)
                    .and_then(|d| tc.st.definition(d))
                    .map(|d| d.polarity.to_vec())
                    .unwrap_or_default();
                let es = tc.st.terms.spine(v).to_vec();
                push_elims(&mut stack, &es, k, &|n| match pols.get(n) {
                    Some(q) => compose_pol(p, *q),
                    None => Polarity::Invariant,
                });
            }
            Term::Con(..) => {
                let es = tc.st.terms.spine(v).to_vec();
                push_elims(&mut stack, &es, k, &|_| p);
            }
            Term::Pi(d, b) => {
                let dv = tc.st.terms.dom(d).value;
                stack.push((dv, k, neg(p)));
                stack.push((b.body.term, k + u32::from(!b.is_no_abs()), p));
            }
            Term::MetaV(..) => {
                let es = tc.st.terms.spine(v).to_vec();
                push_elims(&mut stack, &es, k, &|_| Polarity::Invariant);
            }
            Term::DontCare(t) => stack.push((t, k, p)),
        }
    }
    Ok(acc)
}

/// `sizePolarity d pol0` (`Polarity.hs:283`): "Hack for polarity of size
/// indices.  As a side effect, this sets the positivity of the size index."
///
/// A data type whose first index is `Size` gets that index `Covariant` if
/// every constructor has a `Size` argument that is the target's size index
/// (up to successors) and occurs only covariantly in the later arguments,
/// and `Invariant` otherwise.  Leaving it out is **not** the conservative
/// direction: positivity calls an index of a type with no constructors
/// `Unused`, i.e. `Nonvariant`, and conversion then skips the index
/// altogether (`test/Fail/Issue2774`, a wrong accept without this).
fn size_polarity(tc: &mut Tc<'_>, d: QNameId, pol0: Vec<Polarity>) -> TCM<Vec<Polarity>> {
    if !crate::sized_types::sized_types_option(tc) {
        return Ok(pol0);
    }
    let Some(did) = tc.st.def_id(d) else { return Ok(pol0) };
    let Some(def) = tc.st.definition(did) else { return Ok(pol0) };
    let Defn::Datatype(dt) = concrete_defn(&def.the_def) else {
        return Ok(pol0);
    };
    let np = dt.n_pars as usize;
    let cons: Vec<QNameId> = dt.cons.to_vec();
    let ty = def.ty.get();
    // `TelV tel _ = telView' $ defType def`.
    let (tel, _) = crate::telescope::tele_view(&mut tc.st.terms, ty);
    if tel.entries.len() <= np {
        return Ok(pol0);
    }
    let par_tel = Tele {
        entries: tel.entries[..np].to_vec(),
    };
    let ix0 = tc.st.terms.dom(tel.entries[np].dom).as_type();
    if crate::sized_types::is_size_type(tc, ix0) != Some(crate::sized_types::BoundedSize::BoundedNo) {
        return Ok(pol0);
    }
    // "we assume the size index to be 'Covariant' ..."
    let mut pol: Vec<Polarity> = pol0.iter().copied().take(np).collect();
    let mut pol_co = pol.clone();
    pol_co.push(Polarity::Covariant);
    pol.push(Polarity::Invariant);
    let pol_in = pol;
    set_polarity(tc, did, &pol_co);
    // "and seek confirm it by looking at the constructor types"
    let mut all = true;
    for c in cons {
        if !size_polarity_check(tc, d, c, np, &par_tel)? {
            all = false;
            break;
        }
    }
    if !all {
        // "no, does not conform to the rules of sized types"
        return Ok(pol_in);
    }
    // "As a side effect, mark the size also covariant for subsequent
    // positivity checking": `modifyArgOccurrences d $ \ occ -> take np occ
    // ++ [JustPos]`.
    if let Some(def) = tc.st.definition(did) {
        let mut occ: Vec<Occurrence> = def.arg_occurrences.iter().copied().take(np).collect();
        occ.push(Occurrence::JustPos);
        tc.st.patch_defn(did, DefnPatch::DefArgOccurrences(occ));
    }
    Ok(pol_co)
}

/// `check c` of [`size_polarity`].
fn size_polarity_check(
    tc: &mut Tc<'_>,
    d: QNameId,
    c: QNameId,
    np: usize,
    par_tel: &Tele,
) -> TCM<bool> {
    let Some(t) = tc.st.def_id(c).and_then(|x| tc.st.definition(x)).map(|x| x.ty.get()) else {
        return Ok(false);
    };
    tc.add_context_tele(par_tel, |tc| {
        let pars: Vec<crate::syntax_internal::TermId> = (0..np as u32)
            .rev()
            .map(|k| tc.st.terms.var(crate::syntax_internal::Tier::Scratch, k, &[]))
            .collect();
        let Some(t2) = crate::telescope::pi_apply_m(tc, t, &pars)? else {
            return Ok(false);
        };
        let (con_tel, target) = crate::telescope::tele_view_up_to_m(tc, usize::MAX, t2)?;
        let target_red = tc.add_context_tele(&con_tel, |tc| crate::reduce::reduce(tc, target.term))?;
        let n = con_tel.entries.len();
        for k in 0..n {
            let prefix = Tele { entries: con_tel.entries[..k].to_vec() };
            let dom_ty = tc.st.terms.dom(con_tel.entries[k].dom).as_type();
            let is_sz = tc.add_context_tele(&prefix, |tc| crate::sized_types::is_size_type(tc, dom_ty));
            if is_sz != Some(crate::sized_types::BoundedSize::BoundedNo) {
                continue;
            }
            // "check that the size argument appears in the right spot in
            // the target type"
            let size_arg = (n - k - 1) as u32;
            let is_lin = tc.add_context_tele(&con_tel, |tc| check_size_index(tc, d, size_arg, target_red))?;
            if !is_lin {
                continue;
            }
            // "check that only positive occurences in tel"
            let mut ok = true;
            for j in 0..(n - k - 1) {
                let e = con_tel.entries[k + 1 + j].dom;
                let ty = tc.st.terms.dom(e).value;
                let pre = Tele { entries: con_tel.entries[..k + 1 + j].to_vec() };
                let p = tc.add_context_tele(&pre, |tc| least_polarity(tc, j as u32, ty))?;
                if !matches!(p, Polarity::Nonvariant | Polarity::Covariant) {
                    ok = false;
                    break;
                }
            }
            if ok {
                return Ok(true);
            }
        }
        // "no suitable size argument"
        Ok(false)
    })
}

/// `checkSizeIndex d i a` (`Polarity.hs:349`): the constructor target `a`
/// has the form `d ps (↑ⁿ i) idxs` with `i` not free in `ps` and `idxs`.
fn check_size_index(tc: &mut Tc<'_>, d: QNameId, i: u32, a: crate::syntax_internal::TermId) -> TCM<bool> {
    use crate::syntax_internal::Elim;
    let a = tc.st.terms.force(a);
    // Upstream's `__IMPOSSIBLE__` for a target that is not `d …`: reachable
    // here when the target goes through a definition of the same mutual block
    // that does not unfold yet (`Succeed/Issue4049`, `B = A`).  "No" is the
    // invariant answer, which can only reject.
    let Term::Def(d0, _) = tc.st.terms.view(a) else {
        return Ok(false);
    };
    if d0 != d {
        return Ok(false);
    }
    let Some(np) = tc
        .st
        .def_id(d0)
        .and_then(|x| tc.st.definition(x))
        .and_then(|x| match concrete_defn(&x.the_def) {
            Defn::Datatype(dt) => Some(dt.n_pars as usize),
            _ => None,
        })
    else {
        return crate::monad::base::impossible();
    };
    let es = tc.st.terms.spine(a).to_vec();
    let Some(Elim::Apply(_, ix)) = es.get(np).copied() else {
        return crate::monad::base::impossible();
    };
    match crate::sized_types::deep_size_view(tc, ix)? {
        crate::sized_types::DeepSizeView::DSizeVar(pv, _) if pv.projs.is_empty() && pv.index == i => {
            let mut others: Vec<Elim> = es[..np].to_vec();
            others.extend_from_slice(&es[np + 1..]);
            let free = others.iter().any(|e| match *e {
                Elim::Apply(_, t) => free::free_in(&mut tc.st.terms, i, &t),
                Elim::Proj(..) => false,
                Elim::IApply(x, y, r) => {
                    free::free_in(&mut tc.st.terms, i, &x)
                        || free::free_in(&mut tc.st.terms, i, &y)
                        || free::free_in(&mut tc.st.terms, i, &r)
                }
            });
            Ok(!free)
        }
        _ => Ok(false),
    }
}

/// `dependentPolarity t qs ps`: make an argument `Invariant` if the type of a
/// later, not-`Nonvariant` argument depends on it.
///
/// The `VarSet` is upstream's state and holds, of the binders inserted so far,
/// exactly those that have **not** been seen to occur relevantly in anything
/// examined since — `setRelInIgnoring` returns the variables that do *not*
/// occur.  So "still a member" means "does not occur in the rest", which is the
/// condition under which the argument may keep its inferred polarity.
fn dependent_polarity(
    tc: &mut Tc<'_>,
    t0: Type,
    qs: &[Polarity],
    ps: &[Polarity],
) -> TCM<Vec<Polarity>> {
    // `all (== Invariant) qs && all (== Invariant) ps`: nothing can be adjusted.
    if qs.iter().all(|p| *p == Polarity::Invariant)
        && ps.iter().all(|p| *p == Polarity::Invariant)
    {
        return Ok(ps.to_vec());
    }

    let mut steps: Vec<Step> = Vec::with_capacity(ps.len());
    let mut s = VarSet::new();
    let mut t = t0;
    let mut i = 0usize;
    // Upstream's `extendEnv x a`: the `reduce` below runs under the binders
    // already peeled, so the context has to carry them.
    let mut under = Tele::empty();
    // The type that the innermost `setRelInIgnoring` sees: the *unreduced*
    // remainder when the polarity list ran out (upstream's `(_, [])` arm, which
    // is matched before the `reduce`), and the *reduced* term when the spine
    // did (upstream's fall-through, which binds the reduced `unEl t`).
    let tail = loop {
        if i >= ps.len() {
            break t;
        }
        let red = tc.add_context_tele(&under, |tc| crate::reduce::reduce(tc, t.term))?;
        let Term::Pi(d, cod) = tc.st.terms.view(red) else {
            break Type {
                sort: t.sort,
                term: red,
            };
        };
        let p = ps[i];
        let q = qs.get(i).copied().unwrap_or(Polarity::Invariant);
        let is_abs = cod.kind == AbsKind::Abs;
        if is_abs {
            s = s.weaken(1);
            if p != Polarity::Invariant {
                s.insert(0);
            }
            under.extend(cod.name, d);
        }
        steps.push(Step {
            dom: d,
            is_abs,
            p,
            q,
        });
        t = cod.body;
        i += 1;
    };
    s = free::set_rel_in_ignoring(&mut tc.st.terms, s, &tail);

    let mut rev: Vec<Polarity> = Vec::with_capacity(steps.len());
    for st in steps.into_iter().rev() {
        if std::env::var_os("RAGDA_POLARITY_DEBUG").is_some() {
            let dv = tc.st.terms.dom(st.dom).value;
            eprintln!(
                "  dep step is_abs={} p={:?} q={:?} s={:?} dom={}",
                st.is_abs,
                st.p,
                st.q,
                s,
                agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, dv))
            );
        }
        let p = if st.is_abs && st.p != Polarity::Invariant && !s.member(0) {
            // The binder occurs relevantly in a later argument's type, so this
            // argument is not free to vary.
            Polarity::Invariant
        } else if st.p != st.q {
            // `phantom | p /= q = ifM (isJust <$> isSizeType (unDom dom))
            // (pure p) (pure q)`.
            let a = tc.st.terms.dom(st.dom).as_type();
            if crate::sized_types::is_size_type(tc, a).is_some() {
                st.p
            } else {
                st.q
            }
        } else {
            st.p
        };
        if st.is_abs {
            s = s.strengthen(1);
        }
        // `finish`: a domain we are going to compare pins its free variables.
        if p != Polarity::Nonvariant {
            s = free::set_rel_in_ignoring(&mut tc.st.terms, s, &st.dom);
        }
        rev.push(p);
    }
    rev.reverse();
    rev.extend_from_slice(&ps[i..]);
    Ok(rev)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pol_from_occ_is_upstreams_transliteration() {
        assert_eq!(pol_from_occ(Occurrence::Unused), Polarity::Nonvariant);
        assert_eq!(pol_from_occ(Occurrence::Mixed), Polarity::Invariant);
        assert_eq!(pol_from_occ(Occurrence::JustNeg), Polarity::Contravariant);
        assert_eq!(pol_from_occ(Occurrence::JustPos), Polarity::Covariant);
        assert_eq!(pol_from_occ(Occurrence::StrictPos), Polarity::Covariant);
        assert_eq!(pol_from_occ(Occurrence::GuardPos), Polarity::Covariant);
    }

    #[test]
    fn compose_pol_is_absorbing_on_nonvariant_and_neutral_on_covariant() {
        for p in [
            Polarity::Covariant,
            Polarity::Contravariant,
            Polarity::Invariant,
            Polarity::Nonvariant,
        ] {
            assert_eq!(compose_pol(Polarity::Nonvariant, p), Polarity::Nonvariant);
            assert_eq!(compose_pol(p, Polarity::Nonvariant), Polarity::Nonvariant);
            // `getPolarity' CmpLeq` relies on this: composing with `Covariant`
            // is the identity, which is why it does not compose at all.
            assert_eq!(compose_pol(Polarity::Covariant, p), p);
        }
        assert_eq!(
            compose_pol(Polarity::Contravariant, Polarity::Covariant),
            Polarity::Contravariant
        );
        assert_eq!(
            compose_pol(Polarity::Contravariant, Polarity::Contravariant),
            Polarity::Covariant
        );
    }

    #[test]
    fn neg_is_an_involution() {
        for p in [
            Polarity::Covariant,
            Polarity::Contravariant,
            Polarity::Invariant,
            Polarity::Nonvariant,
        ] {
            assert_eq!(neg(neg(p)), p);
        }
    }

    #[test]
    fn purge_nonvariant_only_touches_nonvariant() {
        let mut ps = [
            Polarity::Nonvariant,
            Polarity::Invariant,
            Polarity::Contravariant,
        ];
        purge_nonvariant(&mut ps);
        assert_eq!(
            ps,
            [
                Polarity::Covariant,
                Polarity::Invariant,
                Polarity::Contravariant
            ]
        );
    }
}
