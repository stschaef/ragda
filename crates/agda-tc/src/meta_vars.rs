//! `Agda.TypeChecking.MetaVars`: creating and solving metavariables.
//!
//! The store itself is [`crate::monad::state::MetaStore`] (Wave 1); this is
//! the pattern unifier — `assign`, `inverseSubst`, `assignMeta` — and the meta
//! constructors the sort and level rules need.  The occurs check and pruning
//! are the child module [`occurs`], as `MetaVars/Occurs.hs` is upstream.
//!
//! # The shape of pattern unification
//!
//! `assign dir x vs v a` solves `x vs =?= v` when `vs` is a list of distinct
//! variables and `v` mentions only those and not `x`.  Three refinements make
//! it usable in practice, and all three are ported:
//!
//! 1. **Pruning.**  When the spine is *not* a pattern we do not guess; we try
//!    to shrink `x` so that it no longer depends on the offending arguments,
//!    commit that, and throw `PatternErr` so the constraint is retried.  See
//!    [`occurs::prune`].
//! 2. **Benign non-linearity.**  A repeated variable is still invertible if
//!    the ambiguity is between provably equal things; [`check_linearity`]
//!    decides that.
//! 3. **Record patterns in the spine.**  A fully applied eta-record
//!    constructor is inverted field by field.
//!
//! The spine classification is upstream's `isVarOrIrrelevant`;
//! [`InvertError`] is its failure side.
//!
//! ## `assign` installs no `catchConstraint`
//!
//! Upstream has a large commented-out block here labelled "attempt #4159"
//! explaining why.  Reproduced, because it is the reason the code is shaped
//! this way:
//!
//! > Andreas, 2019-11-16, issue #4159: We would like to save the work we put
//! > into expanding projected variables.  However, the Conversion checker
//! > speculatively tries some assignment in some places (e.g. shortcut) and
//! > relies on an exception to be thrown to try other alternatives next.  If
//! > we catch the exception here, this (brittle) mechanism will be broken.
//!
//! So the `ValueCmp`/`ElimCmp` constraint is rebuilt by the *enclosing*
//! `compareAtom`/`compareTerm'`, never here.
//!
//! # What is deferred
//!
//! * **Eta-expansion of metas** ([`eta_expand_meta_records`]) needs
//!   `Rules/Record.hs`'s record machinery.  It is a completeness aid: with it
//!   stubbed, a *projected* meta postpones instead of being solved, which is
//!   exactly the `Nothing` branch upstream already has.
//! * **`subtypingForSizeLt`**, `tryAddBoundary` and the interaction-point
//!   boundary need sized types and the interaction machinery.
//! * **`checkSubtypeIsEqual`** only runs under `--cumulativity`, which is off.

use crate::conversion::{CompareAs, CompareDirection};
use crate::monad::base::{
    impossible, pattern_violation, Comparison, Frozen, Judgement, MetaInfo, MetaInstantiation,
    MetaKind, MetaVariable, Tc, TCM,
};
use crate::monad::state::{Defn, Instantiation};
use crate::syntax_internal::{
    AbsKind, Blocked, Blocker, DomId, Elim, LevelId, Persistent, QNameId, Sort, SortId, Subst,
    Telescope, Term, TermId, Tier, Type,
};
use crate::telescope::Teletype;
use agda_syntax::common::{Arg, MetaId, ProblemId};
use agda_utils::{Symbol, VarSet};
use rustc_hash::FxHashSet;

pub mod boundary;
pub mod expand;
pub mod instantiate_full;
pub mod occurs;
pub mod postulate;

/* -------------------------------------------------------------------------- */
/* Queries                                                                    */
/* -------------------------------------------------------------------------- */

/// `jMetaType`, still in [`Teletype`] form.
///
/// **Do not force this unless you need a real `Type`.**  `Teletype::force` is
/// the quadratic operation the `Teletype` representation exists to avoid; every
/// caller below that only needs the telescope or the body uses
/// [`Teletype::unpack`], which is free.
#[must_use]
pub fn meta_teletype(tc: &Tc<'_>, m: MetaId) -> Teletype {
    match &tc.st.meta(m).judgement {
        Judgement::HasType { ty, .. } | Judgement::IsSort { ty } => ty.clone(),
    }
}

/// `getMetaType`: the metavariable's type as an iterated `Pi`.
///
/// **Forces the [`Teletype`].**  Prefer [`meta_tel_up_to`] where only the
/// telescope is wanted.
pub fn meta_type(tc: &mut Tc<'_>, m: MetaId) -> TCM<Type> {
    let tt = meta_teletype(tc, m);
    Ok(tt.force(&mut tc.st.terms, Tier::Scratch))
}

/// `telViewUpTo n (jMetaType …)`, without building the `Pi`s first.
///
/// This is the `Teletype` meta-type win in its usual shape: upstream computes the
/// meta's type as an iterated `Pi` (quadratic in the telescope, because each
/// `Pi` carries a `PiSort` over the ones inside it) and then immediately takes
/// it apart again.  Here the telescope *is* the representation, so the common
/// case — asking for exactly as many binders as the meta has — is a slice.
pub fn meta_tel_up_to(tc: &mut Tc<'_>, m: MetaId, n: usize) -> TCM<(Telescope, Type)> {
    let tt = meta_teletype(tc, m);
    if tt.tel.len() >= n {
        let tel = Telescope {
            entries: tt.tel.entries[..n].to_vec(),
        };
        if tt.tel.len() == n {
            return Ok((tel, tt.ty));
        }
        // More pending quantifiers than asked for: the residual type is the
        // rest of the telescope over the body.
        let rest = Telescope {
            entries: tt.tel.entries[n..].to_vec(),
        };
        let body = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &rest, tt.ty);
        return Ok((tel, body));
    }
    // Fewer pending quantifiers than asked for: the extra `Pi`s are inside the
    // body and have to be peeled off.
    let extra = n - tt.tel.len();
    // `telViewUpToPathBoundary n t`, whose `telViewUpTo'` **reduces** before it
    // looks for the next `Pi` — see [`crate::telescope::tele_view_up_to_m`].
    // The syntactic view reported "not enough Pis" for a meta whose type is a
    // cubical `Partial φ A`, and `assign_meta` turned that into `Impossible`.
    let (more, body) = crate::telescope::tele_view_up_to_m(tc, extra, tt.ty)?;
    let mut tel = tt.tel;
    tel.entries.extend(more.entries);
    Ok((tel, body))
}

/// `telViewUpToPathBoundary n t` (`Telescope.hs:579`) over a meta's type:
/// [`meta_tel_up_to`], except that a `PathP` is peeled too, as
/// `(i : I) → A i`, and the boundary it imposes is returned as well, already
/// through `fullBoundary` (`Telescope.hs:560`).
///
/// ```haskell
/// telViewUpToPathBoundary i a = do
///    (telv@(TelV tel b), bs) <- telViewUpToPathBoundary' i a
///    return (telv, fullBoundary tel bs)
/// ```
///
/// Each boundary entry is `(i, x, y)`: `var i` of the returned telescope is a
/// path dimension, and `x`, `y` (in the context extended by the whole
/// telescope) are what the solution must be at `i = i0` and `i = i1`.
///
/// The meta's [`Teletype`] prefix is Pis only (it is the context the meta was
/// created in), so it contributes no boundary; only the part peeled off the
/// body can.
pub fn meta_tel_up_to_path(
    tc: &mut Tc<'_>,
    m: MetaId,
    n: usize,
) -> TCM<(Telescope, Type, Vec<(u32, TermId, TermId)>)> {
    let tt = meta_teletype(tc, m);
    if tt.tel.len() >= n {
        let (tel, ty) = meta_tel_up_to(tc, m, n)?;
        return Ok((tel, ty, Vec::new()));
    }
    let extra = n - tt.tel.len();
    let base = tt.tel.clone();
    // Metas are top-level: the type is read in the meta's own context.
    let (more, body, raw) = tc.in_top_context(|tc| {
        tc.add_context_tele(&base, |tc| {
            crate::rules::lhs::tel_view_up_to_path_boundary(tc, extra, tt.ty)
        })
    })?;
    let mut tel = tt.tel;
    tel.entries.extend(more.entries);
    // The indices `telViewUpToPathBoundary'` returned count from the end of
    // `more`, which is the end of `tel` too, and the endpoints already live
    // under all of `tel`.
    let boundary = full_boundary(tc, &tel, &raw);
    Ok((tel, body, boundary))
}

/// `fullBoundary tel bs` (`Telescope.hs:560`):
///
/// ```haskell
/// fullBoundary tel bs =
///    let es = teleElims tel bs
///        l  = size tel
///    in Boundary $ map' (\ (i, xy) -> (i, xy `applyE` (drop (l - i) es))) $ theBoundary bs
/// ```
///
/// with `teleElims` (`Telescope.hs:595`) giving `IApply t u (var i)` for a
/// variable in the boundary and `Apply` for the rest.  An endpoint is a
/// function of the binders peeled *after* its dimension; this applies it to
/// them.
fn full_boundary(
    tc: &mut Tc<'_>,
    tel: &Telescope,
    bs: &[(u32, TermId, TermId)],
) -> Vec<(u32, TermId, TermId)> {
    if bs.is_empty() {
        return Vec::new();
    }
    let l = tel.len();
    let mut es: Vec<Elim> = Vec::with_capacity(l);
    for (p, e) in tel.entries.iter().enumerate() {
        let k = (l - 1 - p) as u32;
        let v = tc.st.terms.var(Tier::Scratch, k, &[]);
        match bs.iter().find(|(i, _, _)| *i == k) {
            Some((_, t, u)) => es.push(Elim::IApply(*t, *u, v)),
            None => {
                let info = tc.st.terms.dom(e.dom).info;
                es.push(Elim::Apply(info, v));
            }
        }
    }
    bs.iter()
        .map(|&(i, x, y)| {
            let rest = &es[l - i as usize..];
            let x = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, x, rest);
            let y = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, y, rest);
            (i, x, y)
        })
        .collect()
}

/// `isInstantiatedMeta'`: the solution, if there is one.
pub fn is_instantiated_meta(tc: &mut Tc<'_>, m: MetaId) -> TCM<Option<TermId>> {
    let MetaInstantiation::InstV(_) = tc.st.meta(m).instantiation else {
        return Ok(None);
    };
    let t = tc.st.terms.meta_v(Tier::Scratch, m, &[]);
    Ok(Some(crate::reduce::instantiate(tc, t)?))
}

/// `isBlockedTerm` (`MetaVars.hs:122`): a meta standing for a term that is
/// not yet allowed to be used — a `BlockedConst` *or* a postponed checking
/// problem.  `assign` refuses both ("meta is a blocked term"): assigning a
/// postponed problem's meta would drop the check it stands for.
#[must_use]
pub fn is_blocked_term(tc: &Tc<'_>, m: MetaId) -> bool {
    matches!(
        tc.st.meta(m).instantiation,
        MetaInstantiation::BlockedConst(_) | MetaInstantiation::PostponedTypeCheckingProblem(_)
    )
}

/* -------------------------------------------------------------------------- */
/* Metas occurring in a term                                                  */
/* -------------------------------------------------------------------------- */

/// One item of the arena walk: terms, sorts, levels and domains are
/// interleaved, so a single stack over their union is the only way to keep the
/// walk iterative.
#[derive(Clone, Copy)]
enum Item {
    T(TermId),
    S(SortId),
    L(LevelId),
    D(DomId),
}

/// `allMetas`: every metavariable mentioned in a term.
///
/// **Iterative.**  Trap 5: this runs over terms that came out of reduction, so
/// its depth is a normal-form property, not a source-text one.
///
/// Upstream's `allMetas` (`Internal/MetaVars.hs`) is a fold that forces every
/// thunk it passes through, so it reads a substituted term like any other.
/// The arena walk reads through `&Terms`, so the entry points force what it
/// can reach first: every lazy position, a
/// `Pi` domain's value among them.  A telescope view forces the
/// codomains it peels but not the domains, so a residual type can reach a
/// deferred domain while its spine is forced.  O(1) on a term that never met
/// lazy substitution.
pub fn all_metas_in(tc: &mut Tc<'_>, root: TermId, out: &mut Vec<MetaId>) {
    tc.st.terms.force_deep(root);
    all_metas_in_strict(tc, root, out)
}

/// [`all_metas_in`] for a caller holding only `&Tc`, on a term it knows is
/// deferred-free: a meta's stored solution or instantiation (persistent, so
/// never deferred).  A deferred node it does reach is a refusal,
/// never a misread.
pub fn all_metas_in_strict(tc: &Tc<'_>, root: TermId, out: &mut Vec<MetaId>) {
    let mut seen: FxHashSet<u32> = FxHashSet::default();
    let mut stack: Vec<Item> = vec![Item::T(root)];
    walk(tc, &mut stack, &mut seen, &mut |h| {
        if let Head::Meta(m) = h {
            out.push(m);
        }
        true
    });
}

/// As [`all_metas_in`], for a [`Type`] (both components).
pub fn all_metas_in_ty(tc: &mut Tc<'_>, ty: Type, out: &mut Vec<MetaId>) {
    tc.st.terms.force_deep_ty(ty);
    let mut seen: FxHashSet<u32> = FxHashSet::default();
    let mut stack: Vec<Item> = vec![Item::T(ty.term), Item::S(ty.sort)];
    walk(tc, &mut stack, &mut seen, &mut |h| {
        if let Head::Meta(m) = h {
            out.push(m);
        }
        true
    });
}

/// `mentionsMeta x` (`MetaVars/Mention.hs`) over terms and sorts, as
/// `getConstraintsMentioning`'s `filter (mentionsMeta m)` (`BasicOps.hs:655`)
/// reads a constraint: `DontCare`, irrelevant arguments and projections are
/// not looked into, nor a domain's tactic (`instance MentionsMeta (Dom t)` is
/// `unDom`); a meta's arguments are.
///
/// `None` when the answer is not known here and no mention was found: the
/// walk met a `BlockedConst` meta (upstream filters after `instantiateFull`
/// under `stInstantiateBlocking`, which replaces it by its term) or a domain
/// whose sort is not recorded (upstream's `El s t` is read whole).
pub fn mentions_meta(tc: &mut Tc<'_>, roots: &[TermId], sorts: &[SortId], x: MetaId) -> Option<bool> {
    for &r in roots {
        tc.st.terms.force_deep(r);
    }
    let mut seen: FxHashSet<u32> = FxHashSet::default();
    let mut stack: Vec<Item> = roots.iter().map(|&t| Item::T(t)).collect();
    stack.extend(sorts.iter().map(|&s| Item::S(s)));
    let mut unknown = false;
    let push_elims = |tc: &Tc<'_>, stack: &mut Vec<Item>, es: &[Elim]| {
        for e in es {
            match *e {
                Elim::Apply(ai, t) => {
                    if !agda_syntax::common::is_irrelevant(tc.st.terms.arg_info(ai)) {
                        stack.push(Item::T(t))
                    }
                }
                Elim::Proj(..) => {}
                Elim::IApply(a, b, r) => {
                    stack.push(Item::T(a));
                    stack.push(Item::T(b));
                    stack.push(Item::T(r));
                }
            }
        }
    };
    let meta = |tc: &Tc<'_>, y: MetaId, unknown: &mut bool| -> bool {
        if y == x {
            return true;
        }
        if matches!(tc.st.meta(y).instantiation, MetaInstantiation::BlockedConst(_)) {
            *unknown = true;
        }
        false
    };
    while let Some(it) = stack.pop() {
        let key = match it {
            Item::T(t) => t.raw(),
            Item::S(s) => s.raw() ^ 0x4000_0000,
            Item::L(l) => l.raw() ^ 0x2000_0000,
            Item::D(d) => d.0 ^ 0x1000_0000,
        };
        if !seen.insert(key) {
            continue;
        }
        match it {
            Item::T(t) => {
                match tc.st.terms.term(t) {
                    Term::MetaV(y, _) => {
                        if meta(tc, y, &mut unknown) {
                            return Some(true);
                        }
                    }
                    Term::Lam(_, b) => stack.push(Item::T(b.body)),
                    Term::Pi(d, cod) => {
                        stack.push(Item::D(d));
                        stack.push(Item::T(cod.body.term));
                        stack.push(Item::S(cod.body.sort));
                    }
                    Term::Sort(s) => stack.push(Item::S(s)),
                    Term::Level(l) => stack.push(Item::L(l)),
                    // `DontCare v -> False`; `Dummy{} -> False`.
                    Term::DontCare(_) | Term::Dummy(..) => continue,
                    Term::Lit(_) | Term::Var(..) | Term::Def(..) | Term::Con(..) => {}
                }
                let es: Vec<Elim> = tc.st.terms.spine(t).to_vec();
                push_elims(tc, &mut stack, &es);
            }
            Item::S(s) => {
                match tc.st.terms.sort(s) {
                    Sort::Univ(_, l) => stack.push(Item::L(l)),
                    Sort::MetaS(y, _) => {
                        if meta(tc, y, &mut unknown) {
                            return Some(true);
                        }
                    }
                    Sort::PiSort(d, s1, cod) => {
                        stack.push(Item::D(d));
                        stack.push(Item::S(s1));
                        stack.push(Item::S(cod.body));
                    }
                    Sort::FunSort(a, b) => {
                        stack.push(Item::S(a));
                        stack.push(Item::S(b));
                    }
                    Sort::UnivSort(a) => stack.push(Item::S(a)),
                    _ => {}
                }
                let es: Vec<Elim> = tc.st.terms.sort_spine(s).to_vec();
                push_elims(tc, &mut stack, &es);
            }
            Item::L(l) => {
                for p in tc.st.terms.level_plus(l) {
                    stack.push(Item::T(p.atom));
                }
            }
            Item::D(d) => {
                let dom = tc.st.terms.dom(d);
                stack.push(Item::T(dom.value));
                match dom.sort {
                    Some(s) => stack.push(Item::S(s)),
                    None => unknown = true,
                }
            }
        }
    }
    if unknown {
        None
    } else {
        Some(false)
    }
}

/// Does `root` mention the definition `q` syntactically (a `Def q` head or a
/// `DefS q` sort)?  Metas are *not* looked through: `instantiate_full` first
/// when solved metas must count.  The same iterative walk as
/// [`all_metas_in`], stopping at the first hit.
pub fn mentions_def(tc: &Tc<'_>, root: TermId, q: QNameId) -> bool {
    let mut seen: FxHashSet<u32> = FxHashSet::default();
    let mut stack: Vec<Item> = vec![Item::T(root)];
    let mut hit = false;
    walk(tc, &mut stack, &mut seen, &mut |h| {
        hit = matches!(h, Head::Def(d) if d == q);
        !hit
    });
    hit
}

/// A head met by [`walk`]: a metavariable or a defined name.
#[derive(Clone, Copy)]
enum Head {
    Meta(MetaId),
    Def(QNameId),
}

/// The shared arena walk: `visit` sees every meta and definition head;
/// returning `false` from it stops the walk.
fn walk(
    tc: &Tc<'_>,
    stack: &mut Vec<Item>,
    seen: &mut FxHashSet<u32>,
    visit: &mut dyn FnMut(Head) -> bool,
) {
    while let Some(it) = stack.pop() {
        // The visited set is keyed on the raw handle, which is exactly the
        // "visited set" win: upstream has no term identity and so
        // re-traverses every shared subterm.
        let key = match it {
            Item::T(t) => t.raw(),
            Item::S(s) => s.raw() ^ 0x4000_0000,
            Item::L(l) => l.raw() ^ 0x2000_0000,
            Item::D(d) => d.0 ^ 0x1000_0000,
        };
        if !seen.insert(key) {
            continue;
        }
        match it {
            Item::T(t) => {
                match tc.st.terms.term(t) {
                    Term::MetaV(m, _) => {
                        if !visit(Head::Meta(m)) {
                            return;
                        }
                    }
                    Term::Def(d, _) => {
                        if !visit(Head::Def(d)) {
                            return;
                        }
                    }
                    Term::Lam(_, b) => stack.push(Item::T(b.body)),
                    Term::Lit(_) => {}
                    Term::Pi(d, cod) => {
                        stack.push(Item::D(d));
                        stack.push(Item::T(cod.body.term));
                        stack.push(Item::S(cod.body.sort));
                    }
                    Term::Sort(s) => stack.push(Item::S(s)),
                    Term::Level(l) => stack.push(Item::L(l)),
                    Term::DontCare(u) => stack.push(Item::T(u)),
                    Term::Var(..) | Term::Con(..) | Term::Dummy(..) => {}
                }
                for e in tc.st.terms.spine(t) {
                    push_elim(stack, *e);
                }
            }
            Item::S(s) => {
                match tc.st.terms.sort(s) {
                    Sort::Univ(_, l) => stack.push(Item::L(l)),
                    Sort::MetaS(m, _) => {
                        if !visit(Head::Meta(m)) {
                            return;
                        }
                    }
                    Sort::DefS(d, _) => {
                        if !visit(Head::Def(d)) {
                            return;
                        }
                    }
                    Sort::PiSort(d, s1, cod) => {
                        stack.push(Item::D(d));
                        stack.push(Item::S(s1));
                        stack.push(Item::S(cod.body));
                    }
                    Sort::FunSort(a, b) => {
                        stack.push(Item::S(a));
                        stack.push(Item::S(b));
                    }
                    Sort::UnivSort(a) => stack.push(Item::S(a)),
                    _ => {}
                }
                for e in tc.st.terms.sort_spine(s) {
                    push_elim(stack, *e);
                }
            }
            Item::L(l) => {
                for p in tc.st.terms.level_plus(l) {
                    stack.push(Item::T(p.atom));
                }
            }
            Item::D(d) => {
                let dom = tc.st.terms.dom(d);
                stack.push(Item::T(dom.value));
                if let Some(s) = dom.sort {
                    stack.push(Item::S(s));
                }
                if let Some(t) = dom.tactic {
                    stack.push(Item::T(t));
                }
            }
        }
    }
}

fn push_elim(stack: &mut Vec<Item>, e: Elim) {
    match e {
        Elim::Apply(_, t) => stack.push(Item::T(t)),
        Elim::Proj(..) => {}
        Elim::IApply(x, y, r) => {
            stack.push(Item::T(x));
            stack.push(Item::T(y));
            stack.push(Item::T(r));
        }
    }
}

/// `unblockOnAnyMetaIn t`.
///
/// **`unblockOnAny []` is `neverUnblock`**, which is the correct answer for a
/// term with no metas in it: nothing will ever make it reduce further.  The
/// callers all treat `never` as "this is a real error".
pub fn unblock_on_any_meta_in(tc: &mut Tc<'_>, t: TermId) -> TCM<Blocker> {
    let t = crate::reduce::instantiate(tc, t)?;
    let mut ms = Vec::new();
    all_metas_in(tc, t, &mut ms);
    ms.retain(|m| tc.st.is_open_meta(*m));
    Ok(Blocker::any(ms.into_iter().map(Blocker::UnblockOnMeta)))
}

/// [`unblock_on_any_meta_in`] at a [`Type`].
pub fn unblock_on_any_meta_in_ty(tc: &mut Tc<'_>, ty: Type) -> TCM<Blocker> {
    let mut ms = Vec::new();
    all_metas_in_ty(tc, ty, &mut ms);
    ms.retain(|m| tc.st.is_open_meta(*m));
    Ok(Blocker::any(ms.into_iter().map(Blocker::UnblockOnMeta)))
}

/* -------------------------------------------------------------------------- */
/* Creating metas                                                             */
/* -------------------------------------------------------------------------- */

/// `newMeta'`: allocate a metavariable in the current context.
///
/// The judgement's type is a [`Teletype`] — the telescope is the current
/// context, the body is `ty`.  Storing a meta's type as
/// `(Telescope, Type)` is free here because [`Judgement`] already has
/// that shape: no `telePi_` is built, so the quadratic `PiSort` chain that
/// `telePi_` produces for a long context never exists.
pub fn new_meta_with(
    tc: &mut Tc<'_>,
    judgement: Judgement,
    kind: MetaKind,
    inst: MetaInstantiation,
) -> TCM<MetaId> {
    // `newMeta' … = ifImpureConv (newMetaTCM' …) $ patternViolation alwaysUnblock`
    // (`MetaVars.hs:74`).
    if tc.env.flags.pure_conversion() {
        return crate::monad::base::pattern_violation(Blocker::always());
    }
    let context = tc.intern_context();
    // `createMetaInfo`'s `buildClosure`: the scope and the context's names,
    // recorded only for an interaction load (`DisplaySites`).
    let scope = tc
        .st
        .display
        .as_deref()
        .map_or(crate::monad::base::ScopeId(0), |d| d.current);
    // `r <- getCurrentRange` (`Monad/MetaVars.hs:494`).  An interaction load
    // keeps `envRange` in `cold.range` (`Tc::with_display_range`); any other
    // run reads it off the call chain, which leaves `cold.range` -- the
    // error range -- untouched.
    let range = tc.closure_range();
    let info = MetaInfo {
        context,
        checkpoint: tc.env.current_checkpoint,
        scope,
        range,
        modality: tc.env.cold.modality.clone(),
        env_modality: tc.env.cold.modality.clone(),
        // `miGeneralizable = defaultArg gen` where `gen <- viewTC
        // eGeneralizeMetas` (`Monad/MetaVars.hs createMetaInfo'`).  Upstream
        // stores the whole `Arg DoGeneralize`; here the `ArgInfo` half lives in
        // the generalisation pass's own table (see [`crate::generalize`]) and
        // only the "is it a candidate at all" bit is per-meta.
        generalizable: tc.env.cold.generalize_metas != crate::generalize::DoGeneralize::NoGeneralize,
        // `createMetaInfo = createMetaInfo' RunMetaOccursCheck`; the
        // `DontRunMetaOccursCheck` creators call [`dont_run_meta_occurs_check`].
        run_occurs_check: true,
    };
    let mv = MetaVariable {
        info,
        judgement,
        instantiation: inst,
        priority: 0,
        frozen: Frozen::Instantiable,
        kind,
        twin: None,
        aux: crate::monad::base::MetaAuxId::NONE,
    };
    let m = tc
        .st
        .new_meta(agda_syntax::top_level_module_name::ModuleNameHash::NONE, mv);
    if tc.st.display.as_deref().is_some_and(|d| d.record_sites) {
        let site = crate::monad::state::MetaSite {
            vars: tc.env.vars.clone(),
            module: tc.env.cold.current_module,
            cold: tc.env.cold.clone(),
        };
        if let Some(d) = tc.st.display.as_deref_mut() {
            d.meta_sites.insert(m, site);
        }
    }
    Ok(m)
}

/// `newMeta Instantiable (mvInfo mv) (mvPriority mv) perm judg`: a meta made
/// with an *existing* meta's `MetaInfo` — its context, checkpoint, range and
/// modality — rather than the current environment's.  `performKill` is the
/// caller: the pruned meta stands for the old one, wherever pruning happens
/// to be running.
pub fn new_meta_with_info(
    tc: &mut Tc<'_>,
    from: MetaId,
    info: MetaInfo,
    priority: i16,
    judgement: Judgement,
    kind: MetaKind,
) -> TCM<MetaId> {
    // `ifImpureConv` (`MetaVars.hs:74`), as in [`new_meta_with`].
    if tc.env.flags.pure_conversion() {
        return crate::monad::base::pattern_violation(Blocker::always());
    }
    let mv = MetaVariable {
        info,
        judgement,
        instantiation: MetaInstantiation::OpenMeta(kind),
        priority,
        frozen: Frozen::Instantiable,
        kind,
        twin: None,
        aux: crate::monad::base::MetaAuxId::NONE,
    };
    let m = tc
        .st
        .new_meta(agda_syntax::top_level_module_name::ModuleNameHash::NONE, mv);
    // `mvInfo`'s closure is the environment the old meta was made in: its
    // printing half (`DisplaySites::meta_sites`, an interaction load only)
    // goes with it.
    if let Some(d) = tc.st.display.as_deref_mut() {
        if let Some(site) = d.meta_sites.get(&from).cloned() {
            d.meta_sites.insert(m, site);
        }
    }
    // `miNameSuggestion`, for an inserted implicit kept apart.
    if let Some(s) = tc.st.printing.meta_suggestions.get(&from).copied() {
        tc.st.printing.meta_suggestions.insert(m, s);
    }
    Ok(m)
}

/* -------------------------------------------------------------------------- */
/* Interaction points                                                         */
/* -------------------------------------------------------------------------- */

/// `registerInteractionPoint`'s replay half: put the points the *scope
/// checker* allocated into the type checker's state.
///
/// `Monad/MetaVars.hs`'s `registerInteractionPoint` does two things at once —
/// hand out an `InteractionId` and file an `InteractionPoint` under it —
/// because upstream's scope checker runs in `TCM`.  This port's scope checker
/// is a separate crate, so the first half lives in
/// `agda_syntax::scope::monad::ScopeM::register_interaction_point` and this is
/// the second: the driver calls it once, with that vector, **before**
/// `check_decls` runs over the module's own declarations.
///
/// `ranges` is indexed by `InteractionId`, so the order is the order the
/// points must be pushed in; a gap (a `?n` that skipped an id) is a point at
/// `noRange`, exactly as the scope checker left it.
///
/// # Why this is the soundness-critical call
///
/// A hole in a `where` block, or in a clause the elaborator never gets to,
/// never makes a metavariable.  A `checkSolvedMetas` that only walks the meta
/// store therefore passes on a file full of holes, and an editor asking for
/// the goal list is told `'()` — "your file has no holes" — because nothing
/// looked.  Registering at scope-check time is what makes the unreachable
/// hole visible, and `agda-cli`'s `audit` is what turns a registered,
/// unsolved point into a refusal.
pub fn register_interaction_points(
    tc: &mut Tc<'_>,
    ranges: &[agda_syntax::position::Range],
) {
    for r in ranges {
        let id = tc.st.side.intern_range(r.clone());
        tc.st.push_interaction_point(id);
    }
}

/// `connectInteractionPoint ii mi`: hook a local metavariable up to the
/// interaction point the scope checker made for this `?`.
///
/// ```haskell
/// connectInteractionPoint ii mi = do
///   ipCl <- viewTC eClause
///   m <- useR stInteractionPoints
///   let ip = InteractionPoint { ipRange = __IMPOSSIBLE__, ipMeta = Just mi, … }
///   case BiMap.insertLookupWithKey (\ key new old -> new { ipRange = ipRange old }) ii ip m of
///     (Nothing, _) -> __IMPOSSIBLE__
///     (Just _, m') -> modifyInteractionPoints $ const m'
/// ```
///
/// The `ipRange = ipRange old` in the combining function is why the port
/// updates the `meta` field in place instead of replacing the entry: the
/// range the *scope checker* recorded is the one that survives.  `ipClause`
/// goes to `DisplaySites::ip_clause` (below); `ipBoundary` is not carried.
///
/// See [`crate::monad::state::TCState::connect_interaction_point`] for why an
/// unknown `ii` is a no-op here and `__IMPOSSIBLE__` upstream.
pub fn connect_interaction_point(
    tc: &mut Tc<'_>,
    ii: agda_syntax::common::InteractionId,
    m: MetaId,
) {
    if ii.0 < 0 {
        return;
    }
    tc.st.connect_interaction_point(
        crate::monad::state::InteractionId(ii.0 as u32),
        m,
    );
    // `ipClause = ipCl` where `ipCl <- viewTC eClause` (`ColdEnv::clause_of`),
    // recorded for an interaction load only (`DisplaySites::ip_clause`).
    // Upstream overwrites it with `IPNoClause` outside a clause; this port
    // keeps an earlier clause then (the table is not rolled back with the
    // state, so a speculative re-check must not erase it).  Every writer of
    // `ipMeta` goes through here, so a hole that is the head of an
    // application (`inferMeta`, `Rules/Application.hs:351`) gets its clause
    // too (test/interaction/Issue2051).
    if let Some(f) = tc.env.cold.clause_of.clone() {
        if let Some(d) = tc.st.display.as_deref_mut() {
            d.ip_clause.insert(ii.0 as u32, f);
        }
    }
}

/// `createMetaInfo' DontRunMetaOccursCheck` for a meta just created:
/// upstream passes the mode to the creator; here the creator's caller marks
/// the meta immediately after, before anything can compare against it.
/// [`occurs`]'s `def_needs_checking` (`initOccursCheck`) reads it.
pub fn dont_run_meta_occurs_check(tc: &mut Tc<'_>, m: MetaId) {
    tc.st.set_meta_run_occurs_check(m, false);
}

/// `newValueMeta`: a meta of type `ty`, applied to the context.
pub fn new_value_meta(tc: &mut Tc<'_>, ty: Type) -> TCM<(MetaId, TermId)> {
    let tel = tc.context_telescope();
    let m = new_meta_with(
        tc,
        Judgement::HasType {
            cmp: Comparison::CmpLeq,
            ty: Teletype { tel: tel.clone(), ty },
        },
        MetaKind::Normal,
        MetaInstantiation::OpenMeta(MetaKind::Normal),
    )?;
    let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &tel);
    let t = tc.st.terms.meta_v(Tier::Scratch, m, &args);
    // "Andreas, 2012-09-24: for Metas X : Size< u add constraint X+1 <= u":
    // `boundedSizeMetaHook u tel a` (`MetaVars.hs:326`, `SizedTypes.hs:203`).
    // `tel` is the whole current context, so the telescope it adds is empty.
    if let Some(crate::sized_types::BoundedSize::BoundedLt(u)) = crate::sized_types::is_size_type(tc, ty) {
        let v = crate::sized_types::size_suc(tc, 1, t)?;
        let lhs = tc.st.terms.promote(v);
        let rhs = tc.st.terms.promote(u);
        let ty0 = crate::conversion::dummy_type(tc);
        crate::constraints::add_constraint(
            tc,
            Blocker::UnblockOnMeta(m),
            crate::monad::state::Constraint::ValueCmp {
                cmp: Comparison::CmpLeq,
                as_kind: crate::monad::state::CompareAsKind::Sizes,
                ty: ty0,
                lhs,
                rhs,
            },
        )?;
    }
    Ok((m, t))
}

/// `newValueMeta`: [`new_value_meta`] followed by `etaExpandMetaSafe`
/// (`newValueMetaCtx'`, `MetaVars.hs:323`).
///
/// [`new_value_meta`] is upstream's `newValueMeta'` — "Create a new value meta
/// without η-expanding" — which is what a `?` gets (`newQuestionMark`).  This
/// is what an `_` and an inserted implicit argument get.
pub fn new_value_meta_eta(tc: &mut Tc<'_>, ty: Type) -> TCM<(MetaId, TermId)> {
    new_value_meta_eta_at(tc, ty)
}

fn new_value_meta_eta_at(tc: &mut Tc<'_>, ty: Type) -> TCM<(MetaId, TermId)> {
    let (m, t) = new_value_meta(tc, ty)?;
    eta_expand_meta_safe_at(tc, m, false)?;
    Ok((m, t))
}

/// `etaExpandMetaSafe = etaExpandMeta [SingletonRecords, Levels]`
/// (`Monad/MetaVars.hs:813`), i.e. `etaExpandMetaTCM` (`MetaVars.hs:674`) at
/// those two classes.
///
/// ```haskell
/// etaExpandMetaTCM kinds m =
///  whenM ((not <$> isFrozen m) `and2M` viewTC eAssignMetas `and2M` isEtaExpandable kinds m) $ do
///     meta <- lookupLocalMeta m
///     case mvJudgement meta of
///       IsSort{} -> dontExpand
///       HasType _ cmp a -> do
///         TelV tel b <- telView a
///         if any domIsFinite (flattenTel tel) then dontExpand else do
///         addContext tel $ do
///         ifBlocked (unEl b) (\ x _ -> waitFor x) $ \ _ t -> case t of
///           lvl@(Def r es) ->
///             ifM (isEtaRecord r) (do
///               let ps = fromMaybe __IMPOSSIBLE__ $ allApplyElims es
///               let expand = do
///                     u <- withMetaInfo' meta $ newRecordMetaCtx … r ps tel (idP $ size tel) $ teleArgs tel
///                     inTopContext $ noConstraints $ assignTerm' m (telToArgs tel) u
///               if Records `elem` kinds then expand
///               else if (SingletonRecords `elem` kinds) then
///                 catchPatternErr (\x -> waitFor x) $ do
///                   ifM (isSingletonRecord r ps) expand dontExpand
///               else dontExpand
///             ) $ {- else -} ifM (andM [ Levels `elem` kinds, typeInType, … ]) (…) dontExpand
///           _ -> dontExpand
/// ```
///
/// Expanding a meta of a singleton record type is solution-*forcing*: the type
/// has exactly one inhabitant, so the assignment is the only one any
/// unification could ever have made.
///
/// # Deviations, each of which can only leave a meta open
///
/// * **Listeners** are ported: `waitFor` registers the meta to be re-expanded
///   when a blocking meta is solved ([`eta_wait_for`],
///   [`eta_expand_listeners`]), so a meta whose type is still blocked is
///   expanded once it is not (`~/agda/test/Succeed/FlexRemoval`,
///   `HereditarilySingletonRecord`'s `baz`).
/// * ~~**Only unification metas.**~~  An instance meta is expanded too, as
///   `isEtaExpandable` allows for these two classes; its `FindInstance`
///   commits through `equalTerm`, which faces a solved meta like any other
///   (`instance_arguments::find_instance_at`).
/// * **`Levels`** is ported: under `--type-in-type` a meta of type `Level` is
///   solved with 0 ([`eta_expand_meta_in_context`]).
/// * **`domIsFinite`** is ported: a meta whose type quantifies over a finite
///   (`IsOne`) domain is not expanded.
/// * **No depth bound**: upstream has none.  The nesting follows the record
///   declarations (user-sized), so the recursion grows its stack instead.  A
///   bound (64) used to leave the meta open, or a record not a singleton,
///   which surfaced as upstream's unsolved-meta or conversion errors.
///   It ends where upstream's does: `isSingletonRecord'`'s visited set
///   stops recursive non-terminating records.
pub fn eta_expand_meta_safe(tc: &mut Tc<'_>, m: MetaId) -> TCM<()> {
    eta_expand_meta_safe_at(tc, m, false)
}

fn eta_expand_meta_safe_at(tc: &mut Tc<'_>, m: MetaId, records: bool) -> TCM<()> {
    // Recursion through `newRecordMetaCtx`'s field metas follows the record
    // declarations, which are user-sized: grow the stack rather than bound it
    // (upstream has no bound; a bound left the meta open, a verdict of ours).
    agda_utils::stack::ensure_sufficient_stack(|| eta_expand_meta_safe_at_(tc, m, records))
}

fn eta_expand_meta_safe_at_(tc: &mut Tc<'_>, m: MetaId, records: bool) -> TCM<()> {
    // `etaExpandMeta x y = ifImpureConv (etaExpandMetaTCM x y) $ return ()`
    // (`MetaVars.hs:87`).
    if tc.env.flags.pure_conversion() {
        return Ok(());
    }
    let mv = tc.st.meta(m);
    // `isEtaExpandable kinds m` (`MetaVars.hs:135`):
    //
    //     OpenMeta UnificationMeta -> True
    //     OpenMeta InstanceMeta    -> Records `notElem` classes
    //     _                        -> False
    let expandable = match mv.instantiation {
        MetaInstantiation::OpenMeta(MetaKind::Normal) => true,
        MetaInstantiation::OpenMeta(MetaKind::Instance) => !records,
        _ => false,
    };
    if mv.frozen == Frozen::Frozen || !tc.env.flags.assign_metas() || !expandable {
        return Ok(());
    }
    // `IsSort{} -> dontExpand`.
    let Judgement::HasType { ty: tt, .. } = mv.judgement.clone() else {
        return Ok(());
    };
    // Upstream runs this in the current context and makes the field metas
    // under `withMetaInfo' meta`, i.e. in the parent meta's own closure, whose
    // `envCurrentCheckpoint` is the parent's.  This port rebuilds the meta's
    // context from the top, which allocates fresh checkpoints with no
    // ancestry in common with the parent's; a field meta then had a
    // checkpoint unrelated to every other, `canGeneralize`'s
    // `checkpointSubstitution'` (`Generalize.hs:361`) found nothing, and a
    // generalisable meta solved by an eta-expansion did not pass its field
    // metas on (stdlib Data.List.Fresh, `∀[_] {n = 2} R` with `R : Rel A r`
    // generalised: a Level meta left unsolved).  So, once the meta's context
    // is rebuilt, stand at the parent's checkpoint: the context is the one it
    // names, and `tel2` below then extends it as children of it.
    let parent_cp = mv.info.checkpoint;
    let parent_ctx_len = tc.st.contexts.len(mv.info.context) as usize;
    let r = tc.in_top_context(|tc| {
        tc.add_context_tele(&tt.tel.clone(), |tc| {
            if parent_ctx_len == tt.tel.len() {
                tc.env.current_checkpoint = parent_cp;
            }
            // `TelV tel b <- telView a`: the rest of the meta's type, reducing.
            let (tel2, b) = crate::telescope::tele_view_up_to_m(tc, usize::MAX, tt.ty)?;
            // "Eta expanding metas with a domFinite will just make sure they
            // go unsolved: conversion will compare them at the different
            // cases for the domain, so it will not find the solution for the
            // whole meta."  `telView a` is the meta's whole type, its
            // context included.
            let finite = tt
                .tel
                .entries
                .iter()
                .chain(tel2.entries.iter())
                .any(|e| tc.st.terms.dom(e.dom).is_finite);
            if finite {
                return Ok(());
            }
            tc.add_context_tele(&tel2.clone(), |tc| {
                eta_expand_meta_in_context(tc, m, &tt.tel, &tel2, b, records)
            })
        })
    });
    match r {
        // `catchPatternErr (\x -> waitFor x)`.
        Err(crate::monad::base::TCErr::PatternErr(b)) => {
            eta_wait_for(tc, m, &b);
            Ok(())
        }
        other => other,
    }
}

/// `waitFor b` in `etaExpandMetaTCM` (`MetaVars.hs:678`):
///
/// ```haskell
/// let waitFor b = do
///       mapM_ (listenToMeta (EtaExpand m)) $ allBlockingMetas b
/// ```
///
/// When any of those metas is solved, [`eta_expand_listeners`] runs
/// `etaExpandMetaSafe m` again.
fn eta_wait_for(tc: &mut Tc<'_>, m: MetaId, b: &Blocker) {
    let mut xs = Vec::new();
    b.blocking_metas(&mut xs);
    for x in xs {
        tc.st.listen_eta_expand(x, m);
    }
}

/// `etaExpandListeners x` (`Monad/MetaVars.hs:816`): take `x`'s `EtaExpand`
/// listeners and run `wakeupListener (EtaExpand m) = etaExpandMetaSafe m` on
/// each.  Called where upstream calls it: after `assignTerm'` stores a
/// solution, and after the occurs check promotes a meta's modality.
///
/// The `CheckConstraint` listeners follow (`Listener`'s `Ord` puts every
/// `EtaExpand` first, `Monad/Base.hs:1974-1978`):
///
/// ```haskell
/// wakeupListener (CheckConstraint _ c) = do
///   modifyAwakeConstraints (c:)
///   solveAwakeConstraints
/// ```
///
/// These are the twin links of `blockTermOnProblem` and
/// `postponeTypeCheckingProblem`: only `x`'s instantiation runs them.
pub fn eta_expand_listeners(tc: &mut Tc<'_>, x: MetaId) -> TCM<()> {
    // `ls <- getMetaListeners m; clearMetaListeners m; mapM_ wakeupListener ls`.
    let ls = tc.st.take_eta_listeners(x);
    let cs = tc.st.take_check_listeners(x);
    for m in ls {
        eta_expand_meta_safe(tc, m)?;
    }
    for c in cs {
        tc.st.wake_listener(c);
        crate::constraints::solve_awake_constraints(tc, false)?;
    }
    Ok(())
}

/// The body of [`eta_expand_meta_safe_at`], in the context `tel ++ tel2`.
fn eta_expand_meta_in_context(
    tc: &mut Tc<'_>,
    m: MetaId,
    tel: &Telescope,
    tel2: &Telescope,
    b: Type,
    records: bool,
) -> TCM<()> {
    // `ifBlocked (unEl b) (\ x _ -> waitFor x)`: `unEl b` is reduced as a
    // term, not under `workOnTypes`.
    let bb = crate::conversion::whnf_term_site(tc, true, b.term)?;
    if let Blocked::Blocked(x, _) = &bb {
        eta_wait_for(tc, m, x);
        return Ok(());
    }
    let t = *bb.value();
    let Term::Def(r, _) = tc.st.terms.view(t) else {
        return Ok(());
    };
    if !crate::conversion::is_eta_record(tc, r) {
        // `MetaVars.hs:747-757`, the `Levels` class (`etaExpandMetaSafe`, not
        // the `[Records]` call):
        //
        //     ifM (andM [ return $! Levels `elem` kinds
        //               , typeInType
        //               , (Just lvl ==) <$> getBuiltin' builtinLevel
        //               ]) (do
        //       noConstraints $ assignTerm m (telToArgs tel) $ Level $ ClosedLevel 0
        //     ) dontExpand
        //
        // Under `--type-in-type` every level is equal (`equalLevel`'s
        // `notok = unlessM typeInType notOk`), so 0 is as good as any.
        if !records && tc.st.pragma_options().type_in_type() && tc.st.is_open_meta(m) {
            let is_level = match crate::monad::builtin::get_builtin(
                tc.st,
                agda_syntax::builtin::BuiltinId::BuiltinLevel,
            ) {
                Some(lvl) => {
                    let lvl = crate::reduce::whnf(tc, lvl)?;
                    let lvl = *lvl.value();
                    matches!(tc.st.terms.view(lvl), Term::Def(q, _) if q == r)
                        && tc.st.terms.spine(lvl).is_empty()
                        && tc.st.terms.spine(t).is_empty()
                }
                None => false,
            };
            if is_level {
                let mut full = tel.clone();
                full.entries.extend(tel2.entries.iter().cloned());
                let names = tele_to_args(tc, &full);
                let z = tc.st.terms.closed_level(Tier::Scratch, 0);
                let u = tc.st.terms.level_term(Tier::Scratch, z);
                return crate::constraints::no_constraints(tc, |tc| assign_term(tc, m, &names, u));
            }
        }
        return Ok(());
    }
    let es: Vec<Elim> = tc.st.terms.spine(t).to_vec();
    let Some(ps) = crate::conversion::all_apply_elims(&es) else {
        return impossible();
    };
    let ps: Vec<TermId> = ps.iter().map(|(_, v)| *v).collect();
    // `ifM (isSingletonRecord r ps) expand dontExpand`.
    if !records && !is_singleton_record(tc, false, r, &ps, &mut Vec::new())? {
        return Ok(());
    }
    // `expand`: `newRecordMetaCtx`, then `assignTerm' m (telToArgs tel) u`.
    // `u <- withMetaInfo' meta $ newRecordMetaCtx …`: the field metas are
    // made in the parent meta's creation closure, so `createMetaInfo` reads
    // the parent's `eGeneralizeMetas`, not the current one.  Without it a
    // field meta of a meta expanded *later* (after the generalising
    // bracket's checking action has moved on, e.g. by a pruning or an
    // assignment) is never generalised: `test/Succeed/Issue4970`'s `_snd`
    // was left unsolved.  Only that flag is restored here; the modality is
    // re-applied per field below, as `newArgsMetaCtx''` does.
    let parent_gen = tc.st.meta(m).info.generalizable;
    let gen = if parent_gen {
        crate::generalize::DoGeneralize::YesGeneralizeMeta
    } else {
        crate::generalize::DoGeneralize::NoGeneralize
    };
    // `withMetaInfo'` also restores the parent's range (`envRange`), which
    // `createMetaInfo` gives every field meta: a hidden goal `_x.snd_15`
    // prints `[ at` the parent's position, not the current one
    // (test/interaction/FieldMetaName).
    let parent_range = tc.st.meta(m).info.range;
    // `newRecordMetaCtx (miNameSuggestion (mvInfo meta))`: the parent's
    // suggestion, as a prefix.  This port keeps an inserted implicit's
    // suggestion in `PrintSites::meta_suggestions` (printing only; see
    // `rules::application::inserted_meta`), so that is where it is read and
    // where the fields' suggestions go.
    let pref: Option<Symbol> = tc
        .st
        .printing
        .record_meta_suggestions
        .then(|| tc.st.meta_suggestion(m).unwrap_or_else(|| agda_utils::intern("")));
    // (Off an interaction load the range is a closure frame, and `cold.range`
    // -- the error range there -- is left alone.)
    //
    // `withMetaInfo'`'s `enterClosure` is `withEnv (clEnv cl)`
    // (`Monad/Closure.hs`), so the environment's modality is the parent's
    // creating one as well, and `createMetaInfo`'s `currentModality` reads
    // it for each field meta (composed with the field's own, below).  It was
    // the expanding context's: a meta made outside a type and eta-expanded
    // while comparing one (`coerceSize`'s `workOnTypes`, quantity 0) got
    // erased field metas, and each occurrence of one in a solution of the
    // parent's own quantity failed `metaCheck` and sent the occurs check
    // into its unfolding pass.  TypeTopology's
    // `SyntheticHomotopyTheory.Circle.Induction` normalised proofs there
    // until killed at 4 GB; agda checks it in seconds.
    let parent_env_mod = tc.st.meta(m).info.env_modality.clone();
    let u = tc.scoped(
        |e| {
            let cold = std::rc::Rc::make_mut(&mut e.cold);
            cold.generalize_metas = gen;
            cold.modality = parent_env_mod;
        },
        |tc| tc.enter_closure_range(parent_range, |tc| new_record_meta_ctx(tc, r, &ps, pref)),
    )?;
    let mut full = tel.clone();
    full.entries.extend(tel2.entries.iter().cloned());
    let names = tele_to_args(tc, &full);
    // The meta may have been solved while its field metas were being made:
    // each field meta's own expansion assigns it, and `assignTerm'`'s
    // `wakeupConstraints` solves the awake constraints, among them this
    // meta's `FindInstance` when it is an instance meta (agda 2.9.0, `-v
    // tc.instance:15 -v tc.meta.eta:30`: `_29 := _` by instance search, then
    // "eta expanding: _29 --> pos ttˢ").  Upstream's `assignTerm'` then runs
    // regardless and replaces that solution with `u`.  For a *singleton*
    // record the two solutions are the same inhabitant, so the replacement is
    // exactly upstream's and changes nothing definitionally; it does change
    // the syntax later passes see (with-abstraction's `equalSy`, 1lab
    // `Data.Nat.DivMod`'s `is-divmod`).  Under the `Records` class the type
    // need not be a singleton, and the first solution is kept: there `u` is
    // the constructor applied to *fresh* field metas, unrelated to the first
    // solution, and overwriting would forget it — every term elaborated
    // against the first value would then be read against a different, less
    // determined one, and nothing would ever re-check that they agree.  That
    // is not a step this port can take on upstream's word (`assignTerm'`'s
    // overwrite there is unconditional, but its `Records` callers are reached
    // only for metas still open in practice), so it is refused by keeping
    // the first solution, which is the sound reading.
    //
    // `inTopContext $ noConstraints $ assignTerm' …`: a problem of its own,
    // drawn from upstream's supply (its id is what a later problem's number
    // counts from, `TCState::problem_number`), whose leftover blocking
    // constraints are an error ("should never produce any constraints").
    if !tc.st.is_open_meta(m) {
        if records || !matches!(tc.st.meta(m).instantiation, MetaInstantiation::InstV(_)) {
            return Ok(());
        }
        return crate::constraints::no_constraints(tc, |tc| reassign_singleton(tc, m, &names, u));
    }
    crate::constraints::no_constraints(tc, |tc| assign_term(tc, m, &names, u))
}

/// `newRecordMetaCtx` (`MetaVars.hs:394`): `con` applied to one fresh meta per
/// field, each made by `newArgsMetaCtx''` — i.e. by `newValueMetaCtx`, which
/// eta-expands it in turn — in the current context.
///
/// ```haskell
/// newRecordMetaCtx pref frozen r pars tel perm ctx = do
///   rdef   <- getRecordDef r
///   let con = killRange $ _recConHead rdef
///   let ftel = apply (_recTel rdef) pars
///   fields <- newArgsMetaCtx'' pref frozen trueCondition (telePi_ ftel __DUMMY_TYPE__) tel perm ctx
///   return $! Con con ConOSystem $! map' Apply fields
/// ```
///
/// `newArgsMetaCtx''` instantiates the telescope one entry at a time with the
/// meta it just made (``codom `absApp` u``), which is the loop below, and makes
/// each meta under `applyModalityToContext info`.
///
/// `pref` is `Some` only on an interaction load: then each field meta gets
/// `setMetaNameSuggestion m (suffixNameSuggestion pref (absName codom))`,
/// recorded for printing in `PrintSites::meta_suggestions`.
fn new_record_meta_ctx(
    tc: &mut Tc<'_>,
    r: QNameId,
    ps: &[TermId],
    pref: Option<Symbol>,
) -> TCM<TermId> {
    let Some(rd) = record_data(tc, r) else {
        return impossible();
    };
    let (con, tel) = (rd.con_head, rd.tel.clone());
    if ps.len() > tel.len() {
        return impossible();
    }
    let mut ftel = crate::telescope::tele_apply_tele(&mut tc.st.terms, Tier::Scratch, &tel, ps);
    let mut fields: Vec<Elim> = Vec::with_capacity(ftel.len());
    while let Some(first) = ftel.entries.first().cloned() {
        let dom = *tc.st.terms.dom(first.dom);
        let a = dom.as_type();
        let modality = tc.st.terms.arg_info(dom.info).modality.clone();
        let (fm, u) = crate::rules::modality::apply_modality_to_context(tc, &modality, |tc| {
            new_value_meta_eta_at(tc, a)
        })?;
        if let Some(pref) = pref {
            // `suffixNameSuggestion` (`Monad/Base.hs:2141`).
            let field = first.name.as_str();
            let s = match pref.as_str() {
                "" | "_" => field.to_string(),
                p => format!("{p}.{field}"),
            };
            // `setMetaNameSuggestion` ignores "" and "_".
            tc.st.suggest_meta_name(fm, agda_utils::intern(&s), false);
        }
        fields.push(Elim::Apply(dom.info, u));
        ftel = crate::telescope::tele_apply_tele(&mut tc.st.terms, Tier::Scratch, &ftel, &[u]);
    }
    Ok(tc
        .st
        .terms
        .con(Tier::Scratch, con, agda_syntax::common::ConOrigin::ConOSystem, &fields))
}

/// `isSingletonRecordModuloRelevance r ps` (`Records.hs:856`): every relevant,
/// non-`Prop` field is (hereditarily) a singleton.  May raise a pattern
/// violation when a field type is blocked.
pub fn is_singleton_record_modulo_relevance(
    tc: &mut Tc<'_>,
    r: QNameId,
    ps: &[TermId],
) -> TCM<bool> {
    is_singleton_record(tc, true, r, ps, &mut Vec::new())
}

fn record_data(tc: &Tc<'_>, r: QNameId) -> Option<crate::monad::state::RecordData> {
    let d = tc.st.def_id(r).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))?;
    match &d.the_def {
        Defn::Record(rd) => Some((**rd).clone()),
        _ => None,
    }
}

/// `isSingletonRecord' regardIrrelevance r ps rs` (`Records.hs:870`),
/// answering only whether an inhabitant exists (`isSingletonRecord = isJust
/// <$> …`).
///
/// ```haskell
/// isSingletonRecord' regardIrrelevance r ps rs = do
///   if r `Set.member` rs then no else do
///     caseMaybeM (isRecord r) no $ \ def -> do
///       let recursive = maybe True (not . null) $ _recMutual def
///       let nonTerminating = maybe True not $ _recTerminates def
///       fmap (mkCon (_recConHead def) ConOSystem) <$> do
///         check (applyWhen (recursive && nonTerminating) (Set.insert r) rs) $ _recTel def `apply` ps
///   where
///   check rs tel = case tel of
///     EmptyTel -> yes
///     ExtendTel dom tel -> ifM (return regardIrrelevance `and2M` isIrrelevantOrPropM dom)
///         (underAbstraction dom tel $ … check rs)
///       $ caseMaybeM (isSingletonType' regardIrrelevance (unDom dom) rs) no $ \ v -> do
///           underAbstraction dom tel $ … check rs
/// ```
///
/// `check` walks the telescope under each binder in turn; here the whole field
/// telescope is entered once and each domain read off [`flatten_tel`], which
/// raises it into that same context — the same types, without nesting one
/// closure per field.  A pattern violation (`abortIfBlocked`) propagates to
/// the caller: [`eta_expand_meta_safe_at`]'s `catchPatternErr`, or the
/// conversion checker, which postpones on it.
///
/// [`flatten_tel`]: crate::telescope::flatten_tel
fn is_singleton_record(
    tc: &mut Tc<'_>,
    modulo_relevance: bool,
    r: QNameId,
    ps: &[TermId],
    rs: &mut Vec<QNameId>,
) -> TCM<bool> {
    Ok(singleton_record(tc, modulo_relevance, false, r, ps, rs)?.is_some())
}

/// The answer of [`singleton_record`] and [`singleton_type`]: `None` is
/// "not a singleton"; `Some(Some(v))` is "a singleton, and `v` is its unique
/// inhabitant"; `Some(None)` is "a singleton" when the inhabitant was not
/// asked for (`build = false`, every boolean caller), so that the conversion
/// checker's `isSingletonRecordModuloRelevance` allocates nothing.
type Singleton = Option<Option<TermId>>;

/// `isSingletonRecord' regardIrrelevance r ps rs`, with the inhabitant
/// (`fmap (mkCon (_recConHead def) ConOSystem) <$> check …`) built when
/// `build` is set.
///
/// # Deviation from the Haskell original
///
/// Upstream's `check` conses each field's inhabitant `v` (computed under the
/// earlier fields' binders) straight into the constructor's argument list,
/// so an inhabitant that mentioned an earlier field would be ill-scoped
/// there.  Here every field type is read in the context of the whole field
/// telescope (see [`flatten_tel`]), and a built inhabitant that mentions any
/// field binder makes the answer "not a singleton" — that can only leave a
/// meta unsolved, never solve one wrongly.
///
/// [`flatten_tel`]: crate::telescope::flatten_tel
fn singleton_record(
    tc: &mut Tc<'_>,
    modulo_relevance: bool,
    build: bool,
    r: QNameId,
    ps: &[TermId],
    rs: &mut Vec<QNameId>,
) -> TCM<Singleton> {
    if rs.contains(&r) {
        return Ok(None);
    }
    let Some(rd) = record_data(tc, r) else {
        return Ok(None);
    };
    // "We might not know yet whether a record type is recursive because the
    // positivity checker hasn't run yet.  In this case, we pessimistically
    // consider the record type to be recursive."  Likewise non-terminating.
    let recursive = rd.mutual.as_ref().map_or(true, |m| !m.is_empty());
    let non_terminating = rd.terminates.map_or(true, |t| !t);
    if ps.len() > rd.tel.len() {
        return Ok(None);
    }
    let ftel = crate::telescope::tele_apply_tele(&mut tc.st.terms, Tier::Scratch, &rd.tel, ps);
    let pushed = recursive && non_terminating;
    if pushed {
        rs.push(r);
    }
    let doms = crate::telescope::flatten_tel(&mut tc.st.terms, Tier::Scratch, &ftel);
    let n_fields = doms.len() as u32;
    let res = tc.add_context_tele(&ftel, |tc| -> TCM<Option<Vec<Elim>>> {
        let mut args: Vec<Elim> = Vec::new();
        for d in doms {
            let dom = *tc.st.terms.dom(d);
            let a = dom.as_type();
            // `ifM (return regardIrrelevance `and2M` isIrrelevantOrPropM dom)`
            // — an irrelevant or `Prop` field is skipped (its inhabitant is
            // `__DUMMY_TERM__`), but only when relevance is disregarded.
            if modulo_relevance {
                let irrelevant =
                    agda_syntax::common::is_irrelevant(tc.st.terms.arg_info(dom.info));
                // `isPropM`: `isProp <$> abortIfBlocked (getSort a)`.
                let sb = crate::conversion::sorts::reduce_sort(tc, a.sort)?;
                if let Blocked::Blocked(b, _) = &sb {
                    return pattern_violation(b.clone());
                }
                if irrelevant || tc.st.terms.view_sort(*sb.value()).is_prop() {
                    // No caller builds modulo relevance; the dummy would be
                    // upstream's `__DUMMY_TERM__`.
                    if build {
                        return Ok(None);
                    }
                    continue;
                }
            }
            match agda_utils::stack::ensure_sufficient_stack(|| singleton_type(tc, modulo_relevance, build, a, rs))? {
                None => return Ok(None),
                Some(None) => {}
                Some(Some(v)) => {
                    // Back out of the field telescope (see the deviation).
                    if crate::free::any_free_var(&mut tc.st.terms, |x| x < n_fields, &v) {
                        return Ok(None);
                    }
                    let str = crate::substitute::strengthen_s(
                        &mut tc.st.terms,
                        n_fields,
                        crate::substitute::id_s(),
                    );
                    let v = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, str, v);
                    args.push(Elim::Apply(dom.info, v));
                }
            }
        }
        Ok(Some(args))
    });
    if pushed {
        rs.pop();
    }
    let Some(args) = res? else {
        return Ok(None);
    };
    if !build {
        return Ok(Some(None));
    }
    // `mkCon (_recConHead def) ConOSystem`.
    let con = tc.st.terms.con(
        Tier::Scratch,
        rd.con_head,
        agda_syntax::common::ConOrigin::ConOSystem,
        &args,
    );
    Ok(Some(Some(con)))
}

/// `isSingletonType' regardIrrelevance t rs` (`Records.hs:929-962`).
///
/// ```haskell
/// isSingletonType' regardIrrelevance t rs = do
///     TelV tel t <- telView t
///     t <- abortIfBlocked t
///     addContext tel $ do
///       let
///         record = runMaybeT $ do
///           (r, ps, def) <- MaybeT $ isRecordType t
///           guard $ isEtaRecordDef def
///           abstract tel <$> MaybeT (isSingletonRecord' regardIrrelevance r ps rs)
///         subtype = runMaybeT $ do
///           (level, tA, phi, elt) <- MaybeT $ isCubicalSubtype t
///           subin <- MaybeT $ getBuiltinName' builtinSubIn
///           itIsOne <- MaybeT $ getBuiltinName' builtinIsOne
///           phiV <- intervalView phi
///           case phiV of
///             IOne -> do
///               let argH = Arg $! setHiding Hidden defaultArgInfo
///                   it = elt `apply` [defaultArg (Def itIsOne [])]
///               pure (Def subin [] `apply` [argH level, argH tA, argH phi, defaultArg it])
///             OTerm phi' -> patternViolation (unblockOnAnyMetaIn phi')
///             _ -> mzero
///       (<|>) <$!> record <*!> subtype
/// ```
///
/// `abstract tel` over a term is the lambda telescope ([`tele_lam`]).
///
/// [`tele_lam`]: crate::telescope::tele_lam
fn singleton_type(
    tc: &mut Tc<'_>,
    modulo_relevance: bool,
    build: bool,
    t: Type,
    rs: &mut Vec<QNameId>,
) -> TCM<Singleton> {
    let (tel, t) = crate::telescope::tele_view_up_to_m(tc, usize::MAX, t)?;
    let inner = tc.add_context_tele(&tel, |tc| -> TCM<Singleton> {
        let t = crate::conversion::elims::abort_if_blocked(tc, t)?;
        let Term::Def(r, _) = tc.st.terms.view(t.term) else {
            return Ok(None);
        };
        let es: Vec<Elim> = tc.st.terms.spine(t.term).to_vec();
        let Some(ps) = crate::conversion::all_apply_elims(&es) else {
            return Ok(None);
        };
        // `record`.
        if record_data(tc, r).is_some() && crate::conversion::is_eta_record(tc, r) {
            let ps: Vec<TermId> = ps.iter().map(|(_, v)| *v).collect();
            return singleton_record(tc, modulo_relevance, build, r, &ps, rs);
        }
        // `subtype`: `isCubicalSubtype` is `Def q es | Just q == msub, Just
        // (level:typ:phi:ext:_) <- allApplyElims es` on the (already
        // reduced) type (`Primitive/Cubical/Base.hs:400`).
        use agda_syntax::builtin::BuiltinId as B;
        let sub = crate::monad::builtin::get_builtin(tc.st, B::BuiltinSub)
            .and_then(|s| match tc.st.terms.view(s) {
                Term::Def(q, _) => Some(q),
                _ => None,
            });
        if sub != Some(r) || ps.len() < 4 {
            return Ok(None);
        }
        let (Some(subin), Some(itisone)) = (
            crate::monad::builtin::get_builtin(tc.st, B::BuiltinSubIn),
            crate::monad::builtin::get_builtin(tc.st, B::BuiltinItIsOne),
        ) else {
            return Ok(None);
        };
        let (level, ta, phi, elt) = (ps[0].1, ps[1].1, ps[2].1, ps[3].1);
        match crate::conversion::cubical::interval_view(tc, phi) {
            crate::conversion::cubical::IntervalView::IOne => {
                if !build {
                    return Ok(Some(None));
                }
                let mut b = crate::primitive::build::Build::new(tc);
                let it = b.app(elt, itisone);
                let v = b.happ(subin, level);
                let v = b.happ(v, ta);
                let v = b.happ(v, phi);
                Ok(Some(Some(b.app(v, it))))
            }
            crate::conversion::cubical::IntervalView::OTerm(phi2) => {
                let blk = unblock_on_any_meta_in(tc, phi2)?;
                pattern_violation(blk)
            }
            _ => Ok(None),
        }
    })?;
    Ok(match inner {
        Some(Some(v)) => Some(Some(crate::telescope::tele_lam(
            &mut tc.st.terms,
            Tier::Scratch,
            &tel,
            v,
        ))),
        other => other,
    })
}

fn is_singleton_type(
    tc: &mut Tc<'_>,
    modulo_relevance: bool,
    t: Type,
    rs: &mut Vec<QNameId>,
) -> TCM<bool> {
    Ok(singleton_type(tc, modulo_relevance, false, t, rs)?.is_some())
}

/// `isSingletonType t` (`Records.hs:913`): the unique inhabitant of `t`, if
/// it is (hereditarily) an eta record of singletons or a cubical `Sub _ i1 _`.
/// May raise a pattern violation when the type is blocked.  The inhabitant is
/// in the current context.
pub fn singleton_inhabitant(tc: &mut Tc<'_>, t: Type) -> TCM<Option<TermId>> {
    Ok(singleton_type(tc, false, true, t, &mut Vec::new())?.flatten())
}

/// `newInstanceMeta` / `newInstanceMetaCtx` (`TypeChecking/MetaVars.hs` 241—266).
///
/// ```haskell
/// newInstanceMetaCtx s t vs = do
///   i0 <- createMetaInfo' DontRunMetaOccursCheck
///   ...
///   x <- newMeta' (OpenMeta InstanceMeta) Instantiable i normalMetaPriority perm (HasType () CmpLeq t)
///   r <- getMetaRange x
///   let c = FindInstance r x Nothing
///   addAwakeConstraint alwaysUnblock c
///   etaExpandMetaSafe x
///   return (x, MetaV x $ map' Apply vs)
/// ```
///
/// The two differences from [`new_value_meta`] are the ones that matter for
/// soundness: the meta is `MetaKind::Instance`, and an **awake**
/// `FindInstance` constraint is filed for it.  `alwaysUnblock` is what puts it
/// on the awake queue (`TCState::add_constraint`), so the next
/// `solveAwakeConstraints` runs instance search on it — which is where this
/// port refuses, in `constraints::solve_constraint`.
///
/// # Why this must not be `new_value_meta`
///
/// Before this existed, `Rules/Application.hs`'s `implicitCheckedArgs` made a
/// plain unification meta for an instance domain.  Nothing then ever looked
/// for a candidate, the meta stayed open, and `check_solved` downgraded an
/// open meta to a warning — so `test/Fail/InstanceArgumentsNotFound.agda` and
/// friends *checked clean*.  An instance argument that nobody resolves is a
/// wrong accept, not an unsolved meta.
///
/// The last line, `etaExpandMetaSafe x`, solves a singleton-record instance
/// meta at once; see [`eta_expand_meta_safe`].
pub fn new_instance_meta(tc: &mut Tc<'_>, ty: Type) -> TCM<(MetaId, TermId)> {
    let tel = tc.context_telescope();
    let m = new_meta_with(
        tc,
        Judgement::HasType {
            cmp: Comparison::CmpLeq,
            ty: Teletype { tel: tel.clone(), ty },
        },
        MetaKind::Instance,
        MetaInstantiation::OpenMeta(MetaKind::Instance),
    )?;
    // "Andreas, 2017-10-04, issue #2753: no metaOccurs check for instance
    // metas": `i0 <- createMetaInfo' DontRunMetaOccursCheck` (`MetaVars.hs:254`).
    dont_run_meta_occurs_check(tc, m);
    let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &tel);
    let t = tc.st.terms.meta_v(Tier::Scratch, m, &args);
    // `addAwakeConstraint alwaysUnblock (FindInstance r x Nothing)`.
    crate::constraints::add_awake_constraint(
        tc,
        Blocker::always(),
        crate::monad::state::Constraint::FindInstance {
            meta: m,
            candidates: None,
            // The closure's `envLetBindings`; see the field.
            vars: crate::monad::state::SavedVars(tc.env.vars.clone()),
            // The closure's `clScope`.
            scope: tc.st.saved_scope(),
        },
    )?;
    // `etaExpandMetaSafe x`: an instance meta of a singleton record type is
    // solved on the spot (its one inhabitant).  The `FindInstance` filed above
    // still runs; it commits its candidate by `equalTerm t (MetaV m …) v`,
    // which then compares instead of assigning.  1lab's `Positive x`
    // (`1 ≤ x`, a record whose only field is an `SProp` proof) depends on
    // it: the nested `⦃ 0 ≤ x ⦄` of the candidate `Leq-suc-suc` is solved
    // here, so `dropSameCandidates` sees no fresh meta and identifies the
    // candidate with the local instance.
    eta_expand_meta_safe(tc, m)?;
    Ok((m, t))
}

/// `newSortMeta` (`MetaVars.hs:195`).
///
/// ```haskell
/// newSortMeta =
///   ifM hasUniversePolymorphism (newSortMetaCtx =<< getContextArgs)
///   -- else (no universe polymorphism)
///   $ do i <- createMetaInfo
///        let j = IsSort () __DUMMY_TYPE__
///        x <- newMeta Instantiable i normalMetaPriority (idP 0) j
///        return $! MetaS x []
/// ```
///
/// Two metas, one function.  With universe polymorphism — the default — the
/// meta abstracts the whole context and is applied to `getContextArgs`, so it
/// may be solved by any sort the context can express.  Without it the
/// permutation is `idP 0` and the spine is empty: the meta lives in the
/// *empty* context, and `occurs::abort_var` then refuses any solution
/// mentioning a context variable, which is the `MetaCannotDependOn` that
/// `~/agda/test/Fail/Issue202` was written for.
///
/// The `IsSort` judgement's type is `__DUMMY_TYPE__` upstream in both
/// branches; here it is `Setω`, which is only ever used for reporting (see
/// below). What differs between the branches is the *telescope* the judgement
/// carries and the spine the returned `MetaS` is applied to, and both come
/// from the same `tel` below, so the two cannot drift apart.
///
/// This is a strictly rejecting difference: the no-polymorphism branch admits
/// a subset of the solutions the other admits. That is why honouring
/// `--no-universe-polymorphism` cannot turn a rejection into an acceptance —
/// and why the flag's oracle spends four of its seven cases on the
/// *accepting* side (`AccSortMetaInContext`, `AccDeepTelescope`), where the
/// failure mode is an over-restriction rather than a hole.
pub fn new_sort_meta(tc: &mut Tc<'_>) -> TCM<SortId> {
    let tel = if tc.st.pragma_options().has_universe_polymorphism() {
        tc.context_telescope()
    } else {
        crate::syntax_internal::Telescope::empty()
    };
    // The type of a sort meta is `Setω`: the judgement is `IsSort`, so the
    // body is only ever used for reporting.
    let s = tc
        .st
        .terms
        .inf_sort(Tier::Persistent, crate::syntax_internal::Univ::UType, 0);
    let term = tc.st.terms.sort_term(Tier::Persistent, s);
    let ty = Type { sort: s, term };
    let m = new_meta_with(
        tc,
        Judgement::IsSort {
            ty: Teletype { tel: tel.clone(), ty },
        },
        MetaKind::Sort,
        MetaInstantiation::OpenMeta(MetaKind::Sort),
    )?;
    let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &tel);
    Ok(tc.st.terms.meta_s(Tier::Scratch, m, &args))
}

/// `newLevelMeta`.
pub fn new_level_meta(tc: &mut Tc<'_>) -> TCM<LevelId> {
    // `=<< levelType` (`MetaVars.hs:234`): fallible, as upstream.
    let ty = crate::monad::builtin::level_type(tc)?;
    let (_, t) = new_value_meta(tc, ty)?;
    let v = crate::conversion::levels::atomic(t);
    Ok(crate::conversion::levels::alloc(
        &mut tc.st.terms,
        Tier::Scratch,
        &v,
    ))
}

/* -------------------------------------------------------------------------- */
/* Assignment                                                                 */
/* -------------------------------------------------------------------------- */

/// `assignTerm'` on a meta that already has a solution, for the one caller
/// upstream has that reaches it: `etaExpandMetaTCM` replacing the solution of
/// a meta of **singleton** record type with the record's unique inhabitant
/// (see [`eta_expand_meta_in_context`]).  Both are that inhabitant, so terms
/// elaborated against the first solution stay correct.  The bookkeeping is
/// [`assign_term`]'s: `etaExpandListeners x; wakeupConstraints x`.
fn reassign_singleton(tc: &mut Tc<'_>, m: MetaId, tel: &[Arg<Symbol>], v: TermId) -> TCM<()> {
    if tc.env.flags.pure_conversion()
        || tc.st.meta(m).frozen == Frozen::Frozen
        || !tc.env.flags.assign_metas()
    {
        return Ok(());
    }
    let body: Persistent<TermId> = tc.st.terms.promote(v);
    if solution_reaches(tc, m, body.get()) {
        return impossible();
    }
    let id = tc.st.push_instantiation(Instantiation {
        tel: tel.to_vec().into_boxed_slice(),
        body,
    });
    tc.st.set_instantiation(m, MetaInstantiation::InstV(id));
    eta_expand_listeners(tc, m)?;
    crate::constraints::wakeup_constraints(tc, m)
}

/// `assignTerm`: record the solution and wake everything blocked on it.
///
/// The `tel` is upstream's `instTel`: the *names and argument info* of the
/// parameters the body abstracts over, not a telescope of types.  See
/// [`Instantiation`] for why the solution is not a closed lambda.
pub fn assign_term(tc: &mut Tc<'_>, m: MetaId, tel: &[Arg<Symbol>], v: TermId) -> TCM<()> {
    // `assignTerm' m tel v = ifImpureConv (assignTermTCM' m tel v) $ do
    //    bv <- isBlocked v; patternViolation (… unblockOnMeta m)` (`MetaVars.hs:82`).
    if tc.env.flags.pure_conversion() {
        let b = pure_assign_blocker(tc, m, v)?;
        return crate::monad::base::pattern_violation(b);
    }
    if tc.st.meta(m).frozen == Frozen::Frozen {
        return impossible();
    }
    if !tc.env.flags.assign_metas() {
        return impossible();
    }
    // Never overwrite a solution.  Upstream has no such check because every
    // caller instantiates before it assigns, so an `InstV` meta never reaches
    // here; in this port one did — `reduce_sort` used to hand back a solved
    // `MetaS` as if it were open (see its `MetaS` arm), and `compareSort`
    // solved it a second time.  A second solution is a meta with two values,
    // and terms elaborated against the first are then checked against the
    // second, so refuse rather than let that through silently.
    if matches!(tc.st.meta(m).instantiation, MetaInstantiation::InstV(_)) {
        return impossible();
    }
    let body: Persistent<TermId> = tc.st.terms.promote(v);
    if std::env::var_os("RAGDA_CHECK_META_CYCLES").is_some() && solution_reaches(tc, m, body.get()) {
        eprintln!(
            "[meta-cycle] _{} := {}\n{}",
            m.id,
            agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, body.get())),
            std::backtrace::Backtrace::force_capture()
        );
    }
    let id = tc.st.push_instantiation(Instantiation {
        tel: tel.to_vec().into_boxed_slice(),
        body,
    });
    tc.st.set_instantiation(m, MetaInstantiation::InstV(id));
    // `etaExpandListeners x; wakeupConstraints x` (`MetaVars.hs:183`).
    eta_expand_listeners(tc, m)?;
    crate::constraints::wakeup_constraints(tc, m)
}

/// Does `v`, read through the solutions of the solved metas it mentions
/// (transitively), mention `m`?  A meta whose solution reaches itself is a
/// cyclic meta store, which upstream's occurs check never lets through.
pub fn solution_reaches(tc: &Tc<'_>, m: MetaId, v: TermId) -> bool {
    let mut stack: Vec<TermId> = vec![v];
    let mut seen_metas: FxHashSet<MetaId> = FxHashSet::default();
    while let Some(t) = stack.pop() {
        let mut ms = Vec::new();
        all_metas_in_strict(tc, t, &mut ms);
        for x in ms {
            if x == m {
                return true;
            }
            if !seen_metas.insert(x) {
                continue;
            }
            if let MetaInstantiation::InstV(id) = tc.st.meta(x).instantiation {
                stack.push(tc.st.instantiation(id).body.get());
            }
        }
    }
    false
}

/// `assignWrapper`: refuse to assign when `envAssignMetas` is off.
fn assign_wrapper(
    tc: &mut Tc<'_>,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<()>,
) -> TCM<()> {
    if !tc.env.flags.assign_metas() {
        // Retry when we are allowed to instantiate metas again.
        return pattern_violation(Blocker::always());
    }
    let r = tc.scoped(|e| e.flags.set_solving_constraints(true), k);
    // `finally solveAwakeConstraints`.
    let s = crate::constraints::solve_awake_constraints(tc, false);
    r.and(s)
}

/// The blocker of `assignV`/`assignTerm'`'s pure-conversion arm
/// (`MetaVars.hs:77-85`):
///
/// ```haskell
/// bv <- isBlocked v
/// let blocker = caseMaybe bv id unblockOnEither $ unblockOnMeta x
/// ```
fn pure_assign_blocker(tc: &mut Tc<'_>, x: MetaId, v: TermId) -> TCM<Blocker> {
    let own = Blocker::UnblockOnMeta(x);
    Ok(match crate::reduce::whnf(tc, v)? {
        crate::syntax_internal::Blocked::Blocked(b, _) => b.either(own),
        _ => own,
    })
}

/// `assign dir x args v target`: Miller pattern unification.
pub fn assign(
    tc: &mut Tc<'_>,
    dir: CompareDirection,
    x: MetaId,
    args: &[(crate::syntax_internal::ArgInfoId, TermId)],
    v: TermId,
    target: CompareAs,
) -> TCM<()> {
    // Not upstream: an assignment of `x` was attempted (see
    // `TCState::mark_constrained`).
    tc.st.mark_constrained(x);
    // `assignV dir x args v t = ifImpureConv (…) $ do bv <- isBlocked v; …`
    // (`MetaVars.hs:77`).
    if tc.env.flags.pure_conversion() {
        let b = pure_assign_blocker(tc, x, v)?;
        return pattern_violation(b);
    }
    let args = args.to_vec();
    assign_wrapper(tc, move |tc| {
        crate::constraints::add_or_unblocker(tc, Blocker::UnblockOnMeta(x), move |tc| {
            let r = assign_go(tc, dir, x, &args, v, target);
            if std::env::var_os("RAGDA_ASSIGN_DEBUG").is_some() {
                if let Err(e) = &r {
                    // Forced first: `raw_term` reads through `&Terms`.
                    let v = crate::meta_vars::instantiate_full::instantiate_full(tc, v).unwrap_or(v);
                    let mut shown: Vec<String> = Vec::with_capacity(args.len());
                    for (_, a) in &args {
                        let a = crate::meta_vars::instantiate_full::instantiate_full(tc, *a).unwrap_or(*a);
                        shown.push(agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, a)));
                    }
                    eprintln!(
                        "assign {x:?} {shown:?} (ctx {}) := {} failed: {}",
                        tc.env.context.len(),
                        agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, v)),
                        format!("{e:?}").chars().take(300).collect::<String>()
                    );
                } else {
                    // Forced first: `raw_term` reads through `&Terms`.
                    let v = crate::meta_vars::instantiate_full::instantiate_full(tc, v).unwrap_or(v);
                    eprintln!(
                        "assign {x:?} := {} ok",
                        agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, v)),
                    );
                    // `RAGDA_ASSIGN_BT=<n>`: who assigned meta `n`.
                    if let Some(n) = std::env::var_os("RAGDA_ASSIGN_BT") {
                        if format!("{x:?}").contains(&format!("MetaId {} ", n.to_string_lossy())) {
                            eprintln!("{}", std::backtrace::Backtrace::force_capture());
                        }
                    }
                }
            }
            r
        })
    })
}

fn assign_go(
    tc: &mut Tc<'_>,
    _dir: CompareDirection,
    x: MetaId,
    args: &[(crate::syntax_internal::ArgInfoId, TermId)],
    v: TermId,
    target: CompareAs,
) -> TCM<()> {
    // Only the top-level meta is instantiated here; full normalisation is far
    // too expensive (Agda issue 415) and the occurs check does what unfolding
    // is actually needed.
    let v = crate::reduce::instantiate(tc, v)?;

    // A solution that is a sort must have a successor sort.
    if let (Term::Sort(s), Judgement::HasType { .. }) =
        (tc.st.terms.view(v), &tc.st.meta(x).judgement)
    {
        crate::conversion::sorts::has_bigger_sort(tc, s)?;
    }

    check_solution_sort(tc, x, args, v, target)?;

    // Frozen metas are never instantiated.
    if tc.st.meta(x).frozen == Frozen::Frozen {
        // "IApplyConfluence can contribute boundary conditions to frozen
        // metas": `void $ boundary v` (`MetaVars.hs:938`).
        boundary::boundary(tc, x, args, v);
        return pattern_violation(Blocker::never());
    }
    if is_blocked_term(tc, x) {
        return pattern_violation(Blocker::UnblockOnMeta(x));
    }

    // `expandProjectedVars args (v, target) $ \ args (v, target) -> …`
    // (`MetaVars.hs:961`): eta-contract the arguments and eta-expand any
    // projected record variable away, then carry on in the context that
    // leaves.  `subtypingForSizeLt` before it is the identity with sized
    // types off; `target` is not read past this point.
    //
    // `subtypingForSizeLt dir x mvar t args v $ \ v -> …` (`MetaVars.hs:956`,
    // `:1506`): "Turn the assignment problem @_X args >= SizeLt u@ into
    // @_X args = SizeLt (_Y args)@ and constraint @_Y args >= u@."
    if _dir != CompareDirection::DirEq && crate::sized_types::sized_types_option(tc) {
        if let (Some(q_size), Some(q_lt)) = crate::sized_types::get_builtin_size(tc) {
            let vr = crate::reduce::reduce(tc, v)?;
            let vr = tc.st.terms.force(vr);
            if let Term::Def(q, _) = tc.st.terms.view(vr) {
                let es = tc.st.terms.spine(vr).to_vec();
                if q == q_lt && es.len() == 1 {
                    if let Elim::Apply(ai, u) = es[0] {
                        return subtyping_for_size_lt(tc, _dir, x, args, q_size, q_lt, ai, u);
                    }
                }
            }
        }
    }
    expand::expand_projected_vars(tc, args, v, move |tc, args, v| {
        assign_after_expansion(tc, x, &args, v)
    })
}

/// The `Def q [Apply (Arg ai u)] | q == qSizeLt` arm of
/// `subtypingForSizeLt` (`MetaVars.hs:1525-1543`).
#[allow(clippy::too_many_arguments)]
fn subtyping_for_size_lt(
    tc: &mut Tc<'_>,
    dir: CompareDirection,
    x: MetaId,
    args: &[(crate::syntax_internal::ArgInfoId, TermId)],
    q_size: crate::syntax_internal::QNameId,
    q_lt: crate::syntax_internal::QNameId,
    ai: crate::syntax_internal::ArgInfoId,
    u: TermId,
) -> TCM<()> {
    // "Clone the meta into a new size meta @y@.  To this end, we swap the
    // target of t for Size."  `TelV tel _ <- telView t; t' = telePi tel size`.
    let t = meta_type(tc, x)?;
    let (tel, _) = crate::telescope::tele_view_up_to_m(tc, usize::MAX, t)?;
    let l0 = tc.st.terms.closed_level(Tier::Scratch, 0);
    let s0 = tc.st.terms.univ_sort(Tier::Scratch, crate::syntax_internal::Univ::UType, l0);
    let size_term = tc.st.terms.def(Tier::Scratch, q_size, &[]);
    let size = Type { sort: s0, term: size_term };
    // `newMeta Instantiable (mvInfo mvar) (mvPriority mvar) (mvPermutation
    // mvar) (HasType _ CmpLeq t')`: the clone lives where `x` does.
    let (info, prio) = {
        let mv = tc.st.meta(x);
        (mv.info.clone(), mv.priority)
    };
    let y = new_meta_with_info(
        tc,
        x,
        info,
        prio,
        Judgement::HasType { cmp: Comparison::CmpLeq, ty: Teletype { tel, ty: size } },
        MetaKind::Normal,
    )?;
    let spine: Vec<Elim> = args.iter().map(|(i, t)| Elim::Apply(*i, *t)).collect();
    let y_args = tc.st.terms.meta_v(Tier::Scratch, y, &spine);
    // `addConstraint (unblockOnMeta y) $ dirToCmp (`ValueCmp` AsSizes) dir
    // yArgs u`.
    let (l, r) = match dir {
        CompareDirection::DirGeq => (u, y_args),
        _ => (y_args, u),
    };
    let lhs = tc.st.terms.promote(l);
    let rhs = tc.st.terms.promote(r);
    let ty0 = crate::conversion::dummy_type(tc);
    crate::constraints::add_constraint(
        tc,
        Blocker::UnblockOnMeta(y),
        crate::monad::state::Constraint::ValueCmp {
            cmp: Comparison::CmpLeq,
            as_kind: crate::monad::state::CompareAsKind::Sizes,
            ty: ty0,
            lhs,
            rhs,
        },
    )?;
    // `v' = Def qSizeLt [Apply $ Arg ai yArgs]`; `catchConstraint c $ cont v'`
    // with `c = dirToCmp (`ValueCmp` (AsTermsOf sizeUniv)) dir xArgs v'`.
    let v2 = tc.st.terms.def(Tier::Scratch, q_lt, &[Elim::Apply(ai, y_args)]);
    let x_args = tc.st.terms.meta_v(Tier::Scratch, x, &spine);
    let su = tc.st.terms.nullary_sort(Tier::Scratch, crate::syntax_internal::NodeTag::SizeUniv);
    let su_ty = crate::check_internal::sort_as_type(tc, su);
    let (cl, cr) = match dir {
        CompareDirection::DirGeq => (v2, x_args),
        _ => (x_args, v2),
    };
    let args2 = args.to_vec();
    crate::constraints::catch_value_constraint(
        tc,
        Comparison::CmpLeq,
        crate::conversion::CompareAs::AsTermsOf(su_ty),
        cl,
        cr,
        move |tc| {
            expand::expand_projected_vars(tc, &args2, v2, move |tc, args, v| {
                assign_after_expansion(tc, x, &args, v)
            })
        },
    )
}

/// The rest of `assign`, after `expandProjectedVars`: the occurs check,
/// `inverseSubst`, linearity, and `assignMeta'`.
fn assign_after_expansion(
    tc: &mut Tc<'_>,
    x: MetaId,
    args: &[(crate::syntax_internal::ArgInfoId, TermId)],
    v: TermId,
) -> TCM<()> {
    // The occurs check, which also prunes.
    let spine: Vec<Elim> = args.iter().map(|(i, t)| Elim::Apply(*i, *t)).collect();
    let vars = crate::free::free_var_map(&mut tc.st.terms, &spine);
    let v = occurs::occurs_check(tc, x, &vars, v)?;

    // `let fvs = freeVarSet v` — of the term upstream's `occursCheck`
    // *returns*, which has every meta it visited instantiated, including the
    // ones it has just pruned (`Occurs.hs:573-577`).  Ours returns its input
    // unchanged, so a free variable that only survives inside a solved (e.g.
    // just-pruned) meta's arguments would make the subset test below fail
    // where upstream's succeeds.  Upstream's check guarantees every free
    // variable of its result is among the spine's (`vars`); when ours passed
    // but that post-condition does not hold of the unrewritten `v`, rebuild
    // `v` the way upstream's traversal would have.  See
    // [`instantiate_full`]'s module header.
    //
    // # Always, not only when the free variables disagree
    //
    // The same post-condition holds for *metas*: upstream's result cannot
    // mention `x`, because `metaCheck` rejected every occurrence it visited
    // and it visited the instantiated term.  The unrewritten `v` can: on
    // `Succeed/Issue234` the occurs check pruned `_39`'s third argument while
    // walking `it (_39 @2 @1 (_43 @2 @1 @0)) @1`, so the occurrence of `_43`
    // under it was dead and passed — and storing the unrewritten term made
    // `_43`'s solution syntactically contain `_43`.  A cyclic meta store is
    // what anything that walks solutions (the termination checker's
    // dependency graph, blockers, `instantiateFull` itself) would loop or
    // misjudge on.  Rebuilding unconditionally is exactly upstream's result;
    // `instantiate_full` returns a node unchanged when nothing under it is
    // solved.
    let v = instantiate_full::instantiate_full(tc, v)?;
    let fvs = crate::free::free_var_set(&mut tc.st.terms, &v);
    // The post-condition itself, checked: an occurrence of `x` that survived
    // instantiation is a store this port must not create.  Refuse rather
    // than assign.
    {
        let mut ms = Vec::new();
        all_metas_in(tc, v, &mut ms);
        if ms.contains(&x) {
            return Err(crate::monad::base::TCErr::NotImplemented(
                "assignment whose solution mentions the meta itself after the \
                 occurs check (a cyclic meta store; MetaVars/Occurs.hs metaCheck)",
            ));
        }
    }
    let n = args.len();
    // `TelV mTel _ <- telViewUpToPath n t` (`MetaVars.hs:1078`): through paths,
    // so an interval argument (an `IApply` in the spine) has a binder.
    let (m_tel, _, _) = meta_tel_up_to_path(tc, x, n)?;

    let no_prune = fvs.clone();

    let mids = match inverse_subst(tc, &m_tel, args)? {
        Ok(ids) => {
            let bound: VarSet = ids.iter().map(|(i, _)| *i as usize).collect();
            if fvs.iter().all(|i| bound.member(i)) {
                Some(ids)
            } else {
                None
            }
        }
        // Proper values in the spine could be *matched on*, so pruning is
        // unsound: an offending variable could be eliminated by the right
        // instantiation.
        // `Left (CantInvert tm) -> Nothing <$ boundary v`.
        Err(InvertError::CantInvert) => {
            boundary::boundary(tc, x, args, v);
            None
        }
        // Not variables, but not eliminable either: pruning is sound.
        Err(InvertError::NeutralArg) | Err(InvertError::ProjVar(_)) => {
            return attempt_pruning(tc, x, args, &no_prune)
        }
    };

    let Some(ids) = mids else {
        let b = unblock_on_any_meta_in(tc, v)?;
        let b = crate::constraints::update_blocker(tc, b)?;
        return pattern_violation(b);
    };

    // Linearity.  If pruning is needed we must unblock on any meta in the rhs,
    // since solving one of them may remove the dependency on the repeated
    // variable.
    let ids = match check_linearity(tc, ids)? {
        Ok(ids) => ids,
        Err(()) => {
            let b = unblock_on_any_meta_in(tc, v)?;
            let b = crate::constraints::update_blocker(tc, b)?;
            return crate::constraints::add_or_unblocker(tc, b, |tc| {
                attempt_pruning(tc, x, args, &no_prune)
            });
        }
    };

    // Check ids is time respecting (`MetaVars.hs:1123-1135`):
    //
    // ```haskell
    // let idvars = map' (second freeVarSet) ids
    // -- earlierThan α v := v "arrives" before α
    // let earlierThan l j = j > l
    // forM_ ids $ \(i,u) -> do
    //   d <- domOfBV i
    //   case getLock (getArgInfo d) of
    //     IsNotLock -> pure ()
    //     IsLock{} -> do
    //     let us = VarSet.unions $ map' snd $ filter (earlierThan i . fst) idvars
    //     -- us Earlier than u
    //     unlessM (addContext mTel $ checkEarlierThan u us) $
    //       patternViolation (unblockOnMeta x)
    // ```
    for &(i, u) in &ids {
        let Some(d) = crate::conversion::elims::dom_of_bv(tc, i) else {
            continue;
        };
        let info = tc.st.terms.arg_info(tc.st.terms.dom(d).info);
        if !matches!(
            agda_syntax::common::LensLock::get_lock(&info.annotation.lock),
            agda_syntax::common::Lock::IsLock(_)
        ) {
            continue;
        }
        let mut us = VarSet::new();
        for &(j, w) in &ids {
            if j > i {
                us = us.union(&crate::free::free_var_set(&mut tc.st.terms, &w));
            }
        }
        let ok = tc.add_context_tele(&m_tel, |tc| crate::lock::check_earlier_than(tc, u, &us))?;
        if !ok {
            return pattern_violation(Blocker::UnblockOnMeta(x));
        }
    }

    let m = tc.env.context.len();
    assign_meta(tc, m, x, n, &ids, v)
}

/// `attemptPruning`.
///
/// **Commits its mutation and then throws.**  That asymmetry is deliberate and
/// is why `try_speculative` does not roll back on `PatternErr`: the pruning
/// must survive into the retry.  See Agda issue #2978.
fn attempt_pruning(
    tc: &mut Tc<'_>,
    x: MetaId,
    args: &[(crate::syntax_internal::ArgInfoId, TermId)],
    no_prune: &VarSet,
) -> TCM<()> {
    let vs: Vec<TermId> = args.iter().map(|(_, t)| *t).collect();
    let r = occurs::prune(tc, x, &vs, &|i| no_prune.member(i))?;
    let success = matches!(
        r,
        occurs::PruneResult::PrunedSomething | occurs::PruneResult::PrunedEverything
    );
    let blocker = if success {
        // Pruning happened: retry right away.
        Blocker::always()
    } else {
        // Nothing we can do until one of the metas in the spine is solved.
        //
        // **This `instantiateFull` is removed here**: it makes
        // type-checking time quadratic for long telescopes.  Upstream writes
        // `unblockOnAnyMetaIn . MetaV x . map Apply <$> instantiateFull args`,
        // which deep-copies and re-traverses the whole spine — including the
        // *sorts* of every telescope entry — purely to find the metas in it.
        // `all_metas_in` finds them by walking the arena with a visited set,
        // touching each node once and building nothing.
        let mv = tc.st.terms.meta_v(Tier::Scratch, x, &spine_of(args));
        unblock_on_any_meta_in(tc, mv)?
    };
    pattern_violation(blocker)
}

fn spine_of(args: &[(crate::syntax_internal::ArgInfoId, TermId)]) -> Vec<Elim> {
    args.iter().map(|(i, t)| Elim::Apply(*i, *t)).collect()
}

/// `checkSolutionSort`, restricted to the case that can be decided without a
/// full `sortOf`.
///
/// Under `--cumulativity` (off by default) upstream also checks the sort of a
/// term-level solution.  With cumulativity off, the only case that matters is
/// `AsTypes` against a `HasType` judgement, and there the solution is a type,
/// so its sort is `univSort` of its own sort.
fn check_solution_sort(
    tc: &mut Tc<'_>,
    x: MetaId,
    args: &[(crate::syntax_internal::ArgInfoId, TermId)],
    v: TermId,
    target: CompareAs,
) -> TCM<()> {
    if target != CompareAs::AsTypes {
        return Ok(());
    }
    let Judgement::HasType { .. } = tc.st.meta(x).judgement else {
        return Ok(());
    };
    // `s' <- sortOf v`.  This used to be a `Term::Sort` match, i.e. only the
    // solutions that are literally a sort; see
    // [`crate::conversion::sorts::sort_of`] on why the `Def`/`Var` arms are
    // what solve `newTypeMeta_`'s sort meta at all.
    // # `None` postpones; it does not skip
    //
    // Upstream's `sortOf v` always answers — for a dependent `Pi` whose
    // `piSort'` is stuck it is the unevaluated `PiSort` (`piSortM`,
    // `Substitute.hs:1981`), which `compareSort` then decides — so
    // `checkSolutionSort` (`MetaVars.hs:901-907`) is never skipped.  This
    // used to `return Ok(())` when [`crate::conversion::sorts::sort_of`]
    // had no answer, i.e. *assign without checking the sort*: `_A : Set :=
    // (n : Nat) → Set (f n)` (sort `Setω` upstream) was accepted
    // (`scripts/soundness-leads-oracle.sh`, `RejSolutionSortDependentPi`).
    // Not answering is this port's gap, so the assignment is refused with a
    // pattern violation, which postpones the comparison: blocked on the
    // solution's metas when it has any, else for ever, and a leftover
    // constraint rejects the declaration.  Over-rejection, never an accept.
    let postpone = |tc: &mut Tc<'_>| -> TCM<()> {
        let vi = crate::reduce::instantiate(tc, v)?;
        let mut ms = Vec::new();
        all_metas_in(tc, vi, &mut ms);
        ms.retain(|m| tc.st.is_open_meta(*m));
        let b = if ms.is_empty() {
            Blocker::never()
        } else {
            Blocker::any(ms.into_iter().map(Blocker::UnblockOnMeta))
        };
        pattern_violation(b)
    };
    // `None` from `sort_of` is a dependent `Pi` whose `piSort'` is stuck, and
    // upstream answers the unevaluated `PiSort` there (`piSortM`), and
    // `checkSolutionSort` compares it with the meta's sort whatever that is:
    // against a sort meta `compareSort` assigns it; against a rigid small sort
    // it goes down `piSortEquals`, which forces the codomain sort
    // non-dependent and solves the sort metas of a speculative `Pi`.  This
    // port used to do the second only for a sort *meta* (`sort_meta_only`,
    // for fear of `piSortEquals` stranding a fresh sort meta, measured on
    // `Succeed/Inference-of-implicit-function-space` through `sort_of`, which
    // still declines), and postponed otherwise.  The postponement kept
    // `?B := {x : _20 f} → _22 f x` from solving `_20`'s sort before the
    // occurs check had to prune `f` out of it, so `λ f {x} → f x` against
    // `?A → ?B` never solved `?B`: stdlib's `Function.Properties` (`Π↔Π`),
    // a wrong reject.  Both measured cases exit 0 with the comparison made.
    // `Agda.Builtin.Cubical.Equiv`'s untyped `θ0 = fill ~E (sys x0) …` is the
    // sort-meta case: its type meta's sort meta is equated with
    // `(i : I) → ~E i`'s `PiSort IUniv (λ i → Set (ℓ (~ i)))`.
    let (sv, sort_meta_only) = match crate::conversion::sorts::sort_of(tc, v)? {
        Some(sv) => (sv, false),
        None => {
            let vi = crate::reduce::whnf(tc, v)?.ignore();
            match tc.st.terms.view(vi) {
                Term::Pi(dom, cod) => {
                    let sa = tc.st.terms.dom(dom).as_type().sort;
                    let sa = *crate::conversion::sorts::reduce_sort(tc, sa)?.value();
                    let sb = crate::syntax_internal::Abs {
                        name: cod.name,
                        kind: cod.kind,
                        body: *crate::conversion::sorts::reduce_sort(tc, cod.body.sort)?.value(),
                    };
                    (tc.st.terms.pi_sort(Tier::Scratch, dom, sa, sb), true)
                }
                _ => return postpone(tc),
            }
        }
    };
    let t = meta_type(tc, x)?;
    let vs: Vec<TermId> = args.iter().map(|(_, u)| *u).collect();
    // `t' <- piApplyM' abort t args` — **`piApplyM'`, which reduces**, not the
    // syntactic [`crate::telescope::pi_apply`].  The meta whose type is
    // `Partial i0 (Set _l)` is a `Def` until the arity-0 primitive unfolds, so
    // the syntactic walk fell straight into `abort` and postponed the whole
    // conversion on `_l` — which is what left `{-# BUILTIN ISONEEMPTY
    // isOneEmpty #-}` unsolved and every `--cubical` file's import cone holed.
    let Some(t2) = crate::telescope::pi_apply_m(tc, t, &vs)? else {
        let b = unblock_on_any_meta_in_ty(tc, t)?;
        let b = crate::constraints::update_blocker(tc, b)?;
        return pattern_violation(b);
    };
    // `s <- shouldBeSort t'`, i.e. `ifIsSort` (`Sort.hs:156`):
    //
    // ```haskell
    // ifIsSort t yes no = do
    //   -- Jesper, 2020-09-06, subtle: do not use @abortIfBlocked@ here
    //   -- since we want to take the yes branch whenever the type is a sort,
    //   -- even if it is blocked.
    //   bt <- reduceB t
    //   case unEl (ignoreBlocking bt) of
    //     Sort s                     -> yes s
    //     _      | Blocked m _ <- bt -> patternViolation m
    //            | otherwise         -> no
    // ```
    //
    // This used to be `abortIfBlocked`, which is what the comment warns
    // against, and the `no` branch returned `Ok(())` where upstream raises
    // `ShouldBeASort`.  Neither difference was observed to matter (a `Sort`
    // node does not whnf to `Blocked` here), but the port is now the code
    // upstream runs rather than a near miss of it.
    let bt = crate::reduce::whnf(tc, t2.term)?;
    if let Term::Sort(s) = tc.st.terms.view(*bt.value()) {
        let _ = sort_meta_only;
        // `traceCall (CheckMetaSolution (getRange mvar) x (sort s) v) $
        // compareSort cmp s' s` (`MetaVars.hs:906`): an error here is at the
        // meta's range.
        let r = tc.call_range_of(tc.st.meta(x).info.range);
        let a = tc.st.terms.sort_term(Tier::Scratch, s);
        return crate::error_pretty::meta_solution_call(tc, x, a, v, r, |tc| {
            crate::conversion::sorts::compare_sort(tc, Comparison::CmpEq, sv, s)
        });
    }
    if let crate::syntax_internal::Blocked::Blocked(b, _) = &bt {
        return pattern_violation(b.clone());
    }
    // `no` = `typeError $ ShouldBeASort t`.  Upstream's error; this port
    // used to return `Ok(())` here and skip the check.
    let ty = tc.st.terms.promote_ty(Type {
        sort: t2.sort,
        term: *bt.value(),
    });
    crate::rules::type_error(tc, crate::monad::base::TypeError::ShouldBeASort(ty))
}

/* -------------------------------------------------------------------------- */
/* inverseSubst                                                               */
/* -------------------------------------------------------------------------- */

/// Why the spine could not be inverted.
#[derive(Clone, Debug)]
pub enum InvertError {
    /// A matchable argument (`Lam`, `Lit`, `MetaV`, a non-eta `Con`): nothing
    /// is sound, not even pruning.
    CantInvert,
    /// A neutral argument: cannot invert, but pruning *is* sound.
    NeutralArg,
    /// A projected variable, which eta-expansion might remove.
    ProjVar(u32),
}

/// A possibly non-deterministic substitution: `(de Bruijn index, term)` pairs.
pub type SubstCand = Vec<(u32, TermId)>;

/// `inverseSubst'`: read the spine as a substitution and invert it.
///
/// The returned list may contain duplicate indices; [`check_linearity`]
/// decides whether that is benign.
pub fn inverse_subst(
    tc: &mut Tc<'_>,
    tel: &Telescope,
    args: &[(crate::syntax_internal::ArgInfoId, TermId)],
) -> TCM<Result<SubstCand, InvertError>> {
    inverse_subst_skip(tc, tel, args, false)
}

/// `inverseSubst' skip`, with `skip` either `const False` (`assign`) or
/// `isFaceConstraint`'s `isEndpoint` (`skip_endpoints`): a constructor
/// argument that is `i0` or `i1` by `intervalView'` is dropped from the
/// substitution instead of failing it.
pub fn inverse_subst_skip(
    tc: &mut Tc<'_>,
    _tel: &Telescope,
    args: &[(crate::syntax_internal::ArgInfoId, TermId)],
    skip_endpoints: bool,
) -> TCM<Result<SubstCand, InvertError>> {
    let n = args.len() as u32;
    // Upstream's `Res`, in *cons order* (oldest first).  Each entry keeps
    // whether its `ArgInfo` is irrelevant, which `cons` reads.
    let mut out: Vec<(bool, u32, TermId)> = Vec::with_capacity(args.len());
    // `terms = map var (downFrom (size args))`: argument `j` becomes the
    // telescope variable `n - 1 - j`.
    //
    // `loop = foldM isVarOrIrrelevant []` visits the arguments **left to
    // right** (`MetaVars.hs:1703`), and so does the nested `loop` over a
    // record constructor's fields.  The worklist is a stack, so both are
    // pushed in reverse.  The order is observable twice over: `cons` keeps
    // the *first* irrelevant entry for an index, and the first argument that
    // cannot be inverted decides between `CantInvert` (no pruning) and
    // `NeutralArg`/`ProjVar` (pruning).
    let mut work: Vec<(crate::syntax_internal::ArgInfoId, TermId, TermId)> =
        Vec::with_capacity(args.len());
    for (j, (info, u)) in args.iter().enumerate().rev() {
        let t = tc.st.terms.var(Tier::Scratch, n - 1 - j as u32, &[]);
        work.push((*info, *u, t));
    }
    // A record-constructor argument expands into its fields, so the worklist
    // grows; iterative, for the usual reason.
    while let Some((info, u, t)) = work.pop() {
        let ai = tc.st.terms.arg_info(info).clone();
        // `isIrrelevant info`: what `cons` and the constructor `fallback`
        // read.  A `DontCare` around the argument does not count there; it
        // only counts for the `_ | irr -> return vars` arm below.
        let ai_irr = agda_syntax::common::is_irrelevant(&ai);
        let irr = ai_irr || matches!(tc.st.terms.view(u), Term::DontCare(_));
        let u = match tc.st.terms.view(u) {
            Term::DontCare(w) => w,
            _ => u,
        };
        match tc.st.terms.view(u) {
            // i := x
            Term::Var(i, es) if es.is_empty() => cons(&mut out, ai_irr, i, t),
            // π i := x: try to eta-expand the projection away.
            Term::Var(i, _) if tc.st.terms.spine(u).iter().all(|e| e.is_proj().is_some()) => {
                return Ok(Err(InvertError::ProjVar(i)))
            }
            // (i, j) := x becomes [i := x .fst, j := x .snd], but only for a
            // fully applied eta-record constructor.
            Term::Con(c, _, _) => {
                let name = tc.st.terms.con_head(c).name;
                let es: Vec<Elim> = tc.st.terms.spine(u).to_vec();
                let fields = record_fields(tc, name);
                // ```haskell
                // Just (_, RecordData{ _recFields = fs })
                //   | length fs == length es
                //   , hasQuantity0 info || all usableQuantity fs  -- #4168b
                //   , irrProj || all isRelevant fs -> …
                // ```
                //
                // (`--irrelevant-projections` is out of scope, so `irrProj`
                // is false.)  Without the last two guards an erased or
                // irrelevant field's projection would be read as a variable
                // the solution may use relevantly.
                let irr_proj = tc.st.pragma_options().irrelevant_projections;
                let usable = |fs: &[Arg<QNameId>]| {
                    (agda_syntax::common::has_quantity0(&ai)
                        || fs.iter().all(|f| agda_syntax::common::usable_quantity(&f.info)))
                        && (irr_proj || fs.iter().all(|f| agda_syntax::common::is_relevant(&f.info)))
                };
                match (fields, crate::conversion::all_apply_elims(&es)) {
                    (Some(fs), Some(vs)) if fs.len() == vs.len() && usable(&fs) => {
                        // `res <- loop $ zipWith aux vs fs; return (res
                        // `append` vars)`, where `append = foldr cons vars`
                        // re-conses the fields' entries oldest first: the
                        // same as consing each onto `vars` as it is visited.
                        // Reversed for the stack.
                        for (k, (vi, vt)) in vs.into_iter().enumerate().rev() {
                            let f = &fs[k];
                            let proj = [Elim::Proj(
                                agda_syntax::common::ProjOrigin::ProjSystem,
                                f.thing,
                            )];
                            let tk = crate::substitute::apply_elims(
                                &mut tc.st.terms,
                                Tier::Scratch,
                                t,
                                &proj,
                            );
                            // `min` the hiding, `max` the modality, as
                            // upstream's `aux` does.
                            let fi = tc.st.terms.arg_info(vi).clone();
                            let mut merged = fi;
                            merged.modality = agda_syntax::common::add_modality(
                                &ai.modality,
                                &f.info.modality,
                            );
                            let mi = tc.st.terms.intern_arg_info(merged);
                            work.push((mi, vt, tk));
                        }
                    }
                    _ => {
                        // `fallback | isIrrelevant info = return vars
                        //           | skip tm = return vars`.
                        if ai_irr
                            || (skip_endpoints
                                && matches!(
                                    crate::conversion::cubical::interval_view(tc, u),
                                    crate::conversion::cubical::IntervalView::IZero
                                        | crate::conversion::cubical::IntervalView::IOne
                                ))
                        {
                            // Dropped.
                        } else {
                            return Ok(Err(InvertError::CantInvert));
                        }
                    }
                }
            }
            // An irrelevant argument that is not an irrefutable pattern is
            // dropped from the substitution.
            _ if irr => {}
            // `primINeg i := x` becomes `i := primINeg x` (a definitional
            // involution).
            Term::Def(q, _) if Some(q) == tc.st.cubical_names().ineg => {
                let es: Vec<Elim> = tc.st.terms.spine(u).to_vec();
                match crate::conversion::all_apply_elims(&es).as_deref() {
                    Some([(_, a)]) => match tc.st.terms.view(*a) {
                        Term::Var(i, inner) if inner.is_empty() => {
                            let info2 = tc
                                .st
                                .terms
                                .intern_arg_info(agda_syntax::common::default_arg_info());
                            let neg =
                                tc.st.terms.def(Tier::Scratch, q, &[Elim::Apply(info2, t)]);
                            cons(&mut out, ai_irr, i, neg);
                        }
                        _ => return Ok(Err(InvertError::NeutralArg)),
                    },
                    _ => return Ok(Err(InvertError::NeutralArg)),
                }
            }
            // Neutral, but prunable.
            Term::Var(..) | Term::Def(..) | Term::Pi(..) | Term::Sort(_) | Term::Level(_) => {
                return Ok(Err(InvertError::NeutralArg))
            }
            // Matchable: nothing is sound.
            Term::Lam(..) | Term::Lit(_) | Term::MetaV(..) => {
                return Ok(Err(InvertError::CantInvert))
            }
            Term::DontCare(_) | Term::Dummy(..) => return impossible(),
        }
    }
    // Upstream's list is newest first, and `checkLinearity`'s `groupOn` sorts
    // it stably, so within one index's group the newest entry leads.
    Ok(Ok(out.into_iter().rev().map(|(_, i, t)| (i, t)).collect()))
}

/// `cons` (`MetaVars.hs`, `inverseSubst'`):
///
/// ```haskell
/// cons a@(Arg ai i, t) vars
///   | isIrrelevant ai = applyUnless (any ((i==) . unArg . fst) vars) (a :) vars
///   | otherwise       = a :  -- adding an relevant entry
///       -- filter out duplicate irrelevants
///       filter (not . (\ a@(Arg info j, t) -> isIrrelevant info && i == j)) vars
/// ```
///
/// An irrelevant entry is added only if its index has no entry yet; a
/// relevant one displaces every irrelevant entry for its index.  The second
/// half used to be missing, so `X x .x` (arguments visited right to left, as
/// they then were) kept both entries for `x` and failed linearity
/// (`Succeed/UnifyWithIrrelevantArgument`).
fn cons(out: &mut Vec<(bool, u32, TermId)>, irrelevant: bool, i: u32, t: TermId) {
    if irrelevant {
        if !out.iter().any(|(_, j, _)| *j == i) {
            out.push((true, i, t));
        }
    } else {
        out.retain(|(irr, j, _)| !(*irr && *j == i));
        out.push((false, i, t));
    }
}

pub(crate) fn record_fields(tc: &Tc<'_>, c: QNameId) -> Option<Vec<Arg<QNameId>>> {
    // `isEtaRecordConstructor`: the constructor's data type must be an eta
    // record.
    let d = tc.st.def_id(c).and_then(|i| tc.st.definition(i))?;
    let Defn::Constructor(cd) = &d.the_def else {
        return None;
    };
    let r = cd.data_name;
    if !crate::conversion::is_eta_record(tc, r) {
        return None;
    }
    let rd = tc.st.def_id(r).and_then(|i| tc.st.definition(i))?;
    match &rd.the_def {
        Defn::Record(rec) => Some(rec.fields.to_vec()),
        _ => None,
    }
}

/// `checkLinearity`: turn a non-deterministic substitution into a proper one,
/// or fail.
///
/// ```haskell
/// checkLinearity ids = do
///   -- see issue #920
///   List1.toList <$> mapM makeLinear (List1.groupOn fst ids)
///   where
///     -- Non-determinism can be healed if type is singleton. [Issue 593]
///     -- (Same as for irrelevance.)
///     makeLinear (p       :| []) = return p
///     makeLinear (p@(i,t) :| _ ) =
///       ifM ((Right True ==) <$> do lift . runBlocked . isSingletonTypeModuloRelevance =<< typeOfBV i)
///         (return p)
///         (throwError ())
/// ```
///
/// `i` is a variable of the *current* context (the spine's), so its type is
/// read there.  `runBlocked` turns a blocked type into `Left`, which is not
/// `Right True`: a pattern violation from the singleton test means "not
/// linear", never a postponement.
pub fn check_linearity(tc: &mut Tc<'_>, mut ids: SubstCand) -> TCM<Result<SubstCand, ()>> {
    // `groupOn fst` = `groupBy … . sortBy (compare `on` fst)`: a stable sort.
    ids.sort_by_key(|(i, _)| *i);
    let mut out: SubstCand = Vec::with_capacity(ids.len());
    let mut i = 0;
    while i < ids.len() {
        let mut j = i + 1;
        while j < ids.len() && ids[j].0 == ids[i].0 {
            j += 1;
        }
        if j - i > 1 {
            let Some(a) = crate::conversion::elims::type_of_bv_shifted(tc, ids[i].0) else {
                return impossible();
            };
            let singleton = crate::monad::base::catch_pattern_err(
                tc,
                |tc| is_singleton_type(tc, true, a, &mut Vec::new()),
                |_, _| Ok(false),
            )?;
            if !singleton {
                return Ok(Err(()));
            }
        }
        out.push(ids[i]);
        i = j;
    }
    Ok(Ok(out))
}

/* -------------------------------------------------------------------------- */
/* assignMeta                                                                 */
/* -------------------------------------------------------------------------- */

/// `assignMeta'`: solve `x = [ids]v`, where `v` lives in a context of length
/// `m` and `ids` is a (now linear) partial substitution.
pub fn assign_meta(
    tc: &mut Tc<'_>,
    m: u32,
    x: MetaId,
    n: usize,
    ids: &SubstCand,
    v: TermId,
) -> TCM<()> {
    // `prependS impossible ivs $ raiseS n`, i.e. a run of `m` entries whose
    // gaps are the placeholder.  Upstream puts `__IMPOSSIBLE__` there and
    // relies on laziness never forcing it; a `Dummy` node is the strict
    // equivalent and is equally never looked at, because the occurs check has
    // already established that `v`'s free variables are all in `ids`.
    let hole = tc
        .st
        .terms
        .dummy(Tier::Scratch, agda_utils::intern("assignMeta:gap"), &[]);
    let mut ivs: Vec<TermId> = vec![hole; m as usize];
    for (i, u) in ids {
        if (*i as usize) < ivs.len() {
            ivs[*i as usize] = *u;
        }
    }
    let tail = crate::substitute::raise_s(&mut tc.st.terms, n as u32);
    let rho = if ivs.is_empty() {
        tail
    } else {
        let run = tc.st.terms.push_subst_run(&ivs);
        tc.st.terms.push_subst(Subst::Cons { terms: run, tail })
    };
    let v2 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, v);

    // The meta's own telescope, from its *type* rather than from `ids`: `ids`
    // may no longer be the complete variable list after pruning.
    //
    // `(telv@(TelV mTel a), bs) <- telViewUpToPathBoundary n t`
    // (`MetaVars.hs:1374`).
    let (m_tel, residual, bs) = meta_tel_up_to_path(tc, x, n)?;
    if m_tel.len() < n {
        // Agda issue 903: the type may not provide enough `Pi`s because it is
        // blocked by a meta.
        let b = unblock_on_any_meta_in_ty(tc, residual)?;
        if b.is_never() {
            return impossible();
        }
        return pattern_violation(b);
    }
    // `v' <- blockOnBoundary telv bs v'` (`MetaVars.hs:1406`).
    let v2 = if bs.is_empty() {
        v2
    } else {
        tc.in_top_context(|tc| {
            tc.add_context_tele(&m_tel, |tc| block_on_boundary(tc, residual, &bs, v2))
        })?
    };
    // "Andreas, 2013-10-25 double check solution before assigning"
    // (`MetaVars.hs:1408-1413`):
    //
    //   whenM (optDoubleCheck <$> pragmaOptions) $ do
    //     m <- lookupLocalMeta x
    //     catchConstraint (CheckMetaInst x) $
    //       addContext mTel $ checkSolutionForMeta x m v' a
    //
    // inside the `inTopContext` of `MetaVars.hs:1367`.
    if tc.st.pragma_options().double_check {
        let r = tc.call_range_of(tc.st.meta(x).info.range);
        tc.in_top_context(|tc| {
            crate::monad::base::catch_pattern_err(
                tc,
                |tc| {
                    tc.add_context_tele(&m_tel, |tc| check_solution_for_meta(tc, x, v2, residual, r))
                },
                |tc, b| {
                    crate::constraints::add_constraint(
                        tc,
                        b,
                        crate::monad::state::Constraint::CheckMetaInst(x),
                    )
                },
            )
        })?;
    }
    let tel = tele_to_args(tc, &m_tel);
    assign_term(tc, x, &tel, v2)
}

/// `checkSolutionForMeta x m v a` (`MetaVars.hs:1451-1468`): check that the
/// instantiation of `x` with `v` is well typed, in the context of the meta's
/// telescope.  The caller enters `traceCall (CheckMetaSolution …)`.
///
/// ```haskell
/// case mvJudgement m of
///   HasType{ jComparison = cmp } -> checkInternal v cmp a
///   IsSort{} -> void $ do
///     s <- shouldBeSort (El __DUMMY_SORT__ v)
///     inferInternal s
/// ```
///
/// with each check under `traceCall (CheckMetaSolution (getRange m) x a v)`
/// (`MetaVars.hs:1461`), resp. `traceCall (CheckMetaSolution (getRange m) x
/// (sort (univSort s)) (Sort s))` (`MetaVars.hs:1467`); `r` is `getRange m`.
fn check_solution_for_meta(
    tc: &mut Tc<'_>,
    x: MetaId,
    v: TermId,
    a: Type,
    r: crate::monad::base::CallRange,
) -> TCM<()> {
    let cmp = match &tc.st.meta(x).judgement {
        crate::monad::base::Judgement::HasType { cmp, .. } => Some(*cmp),
        crate::monad::base::Judgement::IsSort { .. } => None,
    };
    match cmp {
        Some(cmp) => crate::error_pretty::meta_solution_call(tc, x, a.term, v, r, |tc| {
            crate::check_internal::check_internal(tc, v, cmp, a)
        }),
        None => {
            let s = crate::check_internal::solution_sort(tc, v)?;
            // `univSort s = fromMaybe (UnivSort s) (univSort' s)`.
            let us = match crate::conversion::sorts::univ_sort_of(tc, Tier::Scratch, s) {
                Ok(us) => us,
                Err(_) => tc.st.terms.univ_sort_of(Tier::Scratch, s),
            };
            let a = tc.st.terms.sort_term(Tier::Scratch, us);
            let sv = tc.st.terms.sort_term(Tier::Scratch, s);
            crate::error_pretty::meta_solution_call(tc, x, a, sv, r, |tc| {
                crate::check_internal::infer_sort(tc, s).map(|_| ())
            })
        }
    }
}

/// `withFrozenMetas` (`Monad/MetaVars.hs:877-885`): freeze every open meta
/// for the duration of `k`, and afterwards unfreeze exactly those this froze.
///
/// ```haskell
/// withFrozenMetas act = do
///   openMetas <- MapS.keys <$> useR stOpenMetaStore
///   frozenMetas <- freezeMetas openMetas
///   result <- act
///   mapM_ (`updateMetaVar` unfreeze_) frozenMetas
///   return result
/// ```
///
/// As upstream, an error from `k` leaves the metas frozen: it propagates
/// past the unfreeze.
pub fn with_frozen_metas<T>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> TCM<T>) -> TCM<T> {
    let mut froze: Vec<MetaId> = Vec::new();
    // `openMetas`: the open bitset, not every meta of the run.
    let open: Vec<MetaId> = tc.st.open_metas().collect();
    for m in open {
        // `freezeMetas` returns the metas it changed, i.e. those that were
        // `Instantiable` (`Monad/MetaVars.hs:851-866`).
        let mv = tc.st.meta(m);
        if mv.instantiation.is_open() && mv.frozen == crate::monad::base::Frozen::Instantiable {
            tc.st.set_frozen(m, crate::monad::base::Frozen::Frozen);
            froze.push(m);
        }
    }
    let r = k(tc)?;
    for m in froze {
        tc.st.set_frozen(m, crate::monad::base::Frozen::Instantiable);
    }
    Ok(r)
}

/// `blockOnBoundary` (`MetaVars.hs:1420`), in the context of the meta's
/// telescope:
///
/// ```haskell
/// blockOnBoundary (TelV tel t) (Boundary bs) v = addContext tel $
///   blockTerm t $ do
///     neg <- primINeg
///     forM_ bs $ \ (i,(x,y)) -> do
///       let r = var i
///       equalTermOnFace (neg `apply1` r) t x v
///       equalTermOnFace r  t y v
///     return v
/// ```
///
/// A solution of a path-typed meta is a function of the dimension; this is
/// where its endpoints are checked.  `blockTerm` (`MetaVars.hs:152`) is a
/// fresh problem plus `blockTermOnProblem`, as in `conversion::coerce`: if an
/// endpoint comparison is left pending, the meta is solved with a blocked
/// twin, not with `v`.
fn block_on_boundary(
    tc: &mut Tc<'_>,
    t: Type,
    bs: &[(u32, TermId, TermId)],
    v: TermId,
) -> TCM<TermId> {
    let bs = bs.to_vec();
    let pid = crate::constraints::new_problem(tc, |tc| {
        for (i, x, y) in bs {
            let r = tc.st.terms.var(Tier::Scratch, i, &[]);
            let Some(neg_r) = crate::conversion::cubical::interval_unview(
                tc,
                crate::conversion::cubical::IntervalView::INeg(r),
            ) else {
                return Err(crate::monad::base::TCErr::NotImplemented(
                    "a path-typed meta's boundary without primINeg in scope",
                ));
            };
            crate::conversion::cubical::equal_term_on_face(tc, neg_r, t, x, v)?;
            crate::conversion::cubical::equal_term_on_face(tc, r, t, y, v)?;
        }
        Ok(())
    })?;
    block_term_on_problem(tc, t, v, pid)
}

/// `telToArgs`: the argument info and names of a telescope, which is all
/// [`Instantiation`] keeps.
pub fn tele_to_args(tc: &Tc<'_>, tel: &Telescope) -> Vec<Arg<Symbol>> {
    tel.entries
        .iter()
        .map(|e| {
            let info = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
            Arg::new(info, e.name)
        })
        .collect()
}

/* -------------------------------------------------------------------------- */
/* Blocked terms and problems                                                 */
/* -------------------------------------------------------------------------- */

/// `blockTermOnProblem`: a term that is only valid once `pid` is discharged.
pub fn block_term_on_problem(
    tc: &mut Tc<'_>,
    ty: Type,
    v: TermId,
    pid: ProblemId,
) -> TCM<TermId> {
    if crate::constraints::is_problem_solved(tc, pid) {
        return Ok(v);
    }
    // "Andreas, 2012-09-27 do not block on unsolved size constraints":
    // `ifM (return solved `or2M` isSizeProblem pid)` (`MetaVars.hs:561`).
    // `isSizeProblem` is vacuously false off `--sized-types` for a problem
    // that has constraints, which an unsolved one does.
    if crate::sized_types::sized_types_option(tc) && crate::sized_types::is_size_problem(tc, pid) {
        return Ok(v);
    }
    let tel = tc.context_telescope();
    let body = tc.st.terms.promote(v);
    let x = new_meta_with(
        tc,
        Judgement::HasType {
            cmp: Comparison::CmpLeq,
            ty: Teletype { tel: tel.clone(), ty },
        },
        MetaKind::Normal,
        MetaInstantiation::BlockedConst(body),
    )?;
    // `inTopContext $ addConstraint (unblockOnProblem pid) (UnBlock x)`.
    crate::constraints::add_constraint(
        tc,
        Blocker::UnblockOnProblem(pid),
        crate::monad::state::Constraint::UnBlock(x),
    )?;
    let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &tel);
    let xv = tc.st.terms.meta_v(Tier::Scratch, x, &args);
    // ```haskell
    // inst <- isInstantiatedMeta x
    // if inst then instantiate (MetaV x es) else do
    //   (m', v) <- newValueMeta DontRunMetaOccursCheck CmpLeq t
    //   updateMetaVar m' (\mv -> mv { mvTwin = Just x })
    //   cmp <- buildProblemConstraint_ (unblockOnMeta x)
    //            (ValueCmp CmpEq (AsTermsOf t) v (MetaV x es))
    //   listenToMeta (CheckConstraint i cmp) x
    //   return v
    // ```
    //
    // The caller gets a fresh *twin* `m'`, not the blocked meta: "this way
    // blocked terms can be instantiated before they are unblocked".  Handing
    // back `_x` itself exposed the blocked meta to unification, so it could be
    // solved before its `UnBlock` ran, which then found an `InstV` and refused.
    //
    // The link is a *listener* on `x` (`constraints::listen_to_meta`), run by
    // `x`'s instantiation and by nothing else.  It used to be an ordinary
    // constraint asleep on `x`; a wake-up that ignores blockers then compared
    // the twin with the still-blocked `x` and solved `twin := x`, which is
    // exactly the exposure the twin exists to prevent.
    //
    // `DontRunMetaOccursCheck` is the twin's `run_occurs_check = false`.
    if !tc.st.is_open_meta(x) {
        return crate::reduce::instantiate(tc, xv);
    }
    let (m2, v2) = new_value_meta_eta(tc, ty)?;
    dont_run_meta_occurs_check(tc, m2);
    tc.st.set_meta_twin(m2, Some(x));
    if std::env::var_os("RAGDA_BLOCK_DEBUG").is_some() {
        use agda_syntax::common::pretty::render;
        let r = |tc: &Tc<'_>, t: TermId| render(&crate::pretty::raw_term(&tc.st.terms, t));
        eprintln!(
            "[blockTermOnProblem] pid {pid:?} x {x:?} twin {m2:?} v = {} : {} ; twin = {}",
            r(tc, v),
            r(tc, ty.term),
            r(tc, v2)
        );
    }
    let (as_kind, pty) = crate::conversion::promote_as(tc, CompareAs::AsTermsOf(ty));
    let lhs = tc.st.terms.promote(v2);
    let rhs = tc.st.terms.promote(xv);
    crate::constraints::listen_to_meta(
        tc,
        x,
        crate::monad::state::Constraint::ValueCmp {
            cmp: Comparison::CmpEq,
            as_kind,
            ty: pty,
            lhs,
            rhs,
        },
    )?;
    Ok(v2)
}

/// `blockTypeOnProblem`.
pub fn block_type_on_problem(tc: &mut Tc<'_>, ty: Type, pid: ProblemId) -> TCM<Type> {
    let s = tc.st.terms.sort_term(Tier::Scratch, ty.sort);
    let sort_ty = Type { sort: ty.sort, term: s };
    let term = block_term_on_problem(tc, sort_ty, ty.term, pid)?;
    Ok(Type { sort: ty.sort, term })
}

/// `checkMetaInst`: verify (or postpone verifying) that a meta's solution fits
/// its type.
pub fn check_meta_inst(tc: &mut Tc<'_>, m: MetaId) -> TCM<()> {
    match tc.st.meta(m).instantiation {
        MetaInstantiation::BlockedConst(_)
        | MetaInstantiation::PostponedTypeCheckingProblem(_)
        | MetaInstantiation::OpenMeta(_) => {
            crate::constraints::add_constraint(
                tc,
                Blocker::UnblockOnMeta(m),
                crate::monad::state::Constraint::CheckMetaInst(m),
            )
        }
        // `InstV inst -> do` (`MetaVars.hs:1442-1447`):
        //
        //   let n = size (instTel inst)
        //       t = jMetaType $ mvJudgement m
        //   (telv@(TelV tel a),bs) <- telViewUpToPathBoundary n t
        //   catchConstraint (CheckMetaInst x) $ addContext tel $
        //     checkSolutionForMeta x m (instBody inst) a
        //
        // The constraint's one source is `assign`'s double check, so this
        // runs under `--double-check` only.
        MetaInstantiation::InstV(i) => {
            let inst = tc.st.instantiation(i);
            let n = inst.tel.len();
            let body = inst.body.get();
            let (tel, a, _bs) = meta_tel_up_to_path(tc, m, n)?;
            if tel.len() < n {
                // Upstream's `addContext tel` would then check the body under
                // fewer binders than it has; `assign` aborts on this shape
                // (issue 903) before it instantiates.
                return Err(crate::monad::base::TCErr::NotImplemented(
                    "checkMetaInst on a solved meta whose type shows fewer Pis than its \
                     instantiation binds (MetaVars.hs:1442-1447)",
                ));
            }
            crate::monad::base::catch_pattern_err(
                tc,
                |tc| {
                    let r = tc.call_range_of(tc.st.meta(m).info.range);
                    tc.add_context_tele(&tel, |tc| check_solution_for_meta(tc, m, body, a, r))
                },
                |tc, b| {
                    crate::constraints::add_constraint(
                        tc,
                        b,
                        crate::monad::state::Constraint::CheckMetaInst(m),
                    )
                },
            )
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Eta expansion of metas                                                     */
/* -------------------------------------------------------------------------- */

/// `etaExpandMeta [Records] x` (`MetaVars.hs:674`): solve a meta of
/// eta-record type `R pars` by `con (?x₁ Γ) … (?xₙ Γ)`, one fresh meta per
/// field.  Sound by eta: every inhabitant of an eta record *is* the
/// constructor applied to its projections.
///
/// The same `etaExpandMetaTCM` as [`eta_expand_meta_safe`], at the `Records`
/// kind instead of `SingletonRecords`: the only difference upstream is that
/// `Records` expands without asking `isSingletonRecord`.  Its deviations
/// (no `waitFor` listener, unification metas only) apply here too, and each
/// can only leave a meta open.
pub fn eta_expand_meta_records(tc: &mut Tc<'_>, x: MetaId) -> TCM<()> {
    if !tc.st.is_open_meta(x) {
        return Ok(());
    }
    eta_expand_meta_safe_at(tc, x, true)
}

/// `etaExpandBlocked`: eta-expand the metas a reduction is blocked on, if they
/// are of record type, and reduce again.
///
/// ```haskell
/// etaExpandBlocked t@NotBlocked{} = return t
/// etaExpandBlocked t@(Blocked _ v) | Just{} <- isMeta v = return t
/// etaExpandBlocked (Blocked b t)  = do
///   mapM_ (etaExpandMeta [Records]) $ allBlockingMetas b
///   t <- reduceB t
///   case t of
///     Blocked b' _ | b /= b' -> etaExpandBlocked t
///     _                      -> return t
/// ```
pub fn eta_expand_blocked(
    tc: &mut Tc<'_>,
    b: Blocked<TermId>,
) -> TCM<Blocked<TermId>> {
    let mut b = b;
    // Each round solves at least one meta (the blocker changed), so this is
    // bounded by the number of metas; the cap is the belt to the braces.
    for _ in 0..1024 {
        let Blocked::Blocked(blocker, t) = &b else {
            return Ok(b);
        };
        if matches!(tc.st.terms.view(*t), Term::MetaV(..)) {
            return Ok(b);
        }
        let (blocker, t) = (blocker.clone(), *t);
        let mut ms = Vec::new();
        blocker.blocking_metas(&mut ms);
        for m in ms {
            eta_expand_meta_records(tc, m)?;
        }
        let b2 = crate::reduce::whnf(tc, t)?;
        match &b2 {
            Blocked::Blocked(blocker2, _) if *blocker2 != blocker => b = b2,
            _ => return Ok(b2),
        }
    }
    Ok(b)
}

/// Whether a binder is a `NoAbs`, for callers that need the distinction
/// without importing [`AbsKind`].
#[must_use]
pub fn is_no_abs<A>(b: &crate::syntax_internal::Abs<A>) -> bool {
    b.kind == AbsKind::NoAbs
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::monad::context::CxEntry;
    use crate::monad::state::TCState;
    use crate::syntax_internal::{Dom, NamedNameId, Univ};
    use agda_syntax::common::default_arg_info;

    /// A domain `Set₀`, enough to stand as a context entry's type.
    fn a_dom(st: &mut TCState) -> crate::syntax_internal::DomId {
        let info = st.terms.intern_arg_info(default_arg_info());
        let l = st.terms.closed_level(Tier::Persistent, 0);
        let s = st.terms.univ_sort(Tier::Persistent, Univ::UType, l);
        let value = st.terms.sort_term(Tier::Persistent, s);
        st.terms.alloc_dom(
            Tier::Persistent,
            Dom {
                info,
                name: NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(s),
                value,
            },
        )
    }

    /// `newSortMeta`'s two branches (`MetaVars.hs:195`), told apart by the one
    /// thing that distinguishes them: the spine.
    ///
    /// This is the **must-fail** for the third reader of
    /// `hasUniversePolymorphism`, and it is here rather than in
    /// `scripts/universe-polymorphism-oracle.sh` because that oracle cannot
    /// reach it. Getting a sort meta to want a context variable under the flag
    /// needs a sort that *mentions* one, that needs a `Level` variable in
    /// scope, and writing `Set ℓ` to bind one trips the **first** reader
    /// before the sort meta is ever made. Upstream only reaches it across a
    /// module boundary — `~/agda/test/Fail/Issue202`, whose own golden is
    /// `[CoInfectiveImport]` — which a one-body-one-file harness cannot
    /// express. So the branch is pinned here, on the state.
    ///
    /// Delete the `has_universe_polymorphism()` test in
    /// [`super::new_sort_meta`] and the second half fails: the spine comes
    /// back with an entry, and a sort meta that can name a context variable is
    /// exactly what upstream's `idP 0` exists to prevent.
    #[test]
    fn without_universe_polymorphism_a_sort_meta_has_an_empty_spine() {
        for polymorphic in [true, false] {
            let mut st = TCState::new();
            st.set_pragma_options(crate::monad::options::PragmaOptions {
                universe_polymorphism: polymorphic,
                ..Default::default()
            });
            let d = a_dom(&mut st);
            let mut tc = Tc::new(&mut st);
            let s = tc.add_context(
                CxEntry {
                    name: Symbol::from_index(0),
                    dom: d,
                },
                |tc| {
                    assert_eq!(tc.env.context.len(), 1, "the context must have a variable");
                    new_sort_meta(tc).unwrap()
                },
            );
            let Sort::MetaS(m, args) = tc.st.terms.view_sort(s) else {
                panic!("new_sort_meta must produce a MetaS");
            };
            let tel = meta_teletype(&tc, m).tel;
            if polymorphic {
                assert_eq!(args.len(), 1, "newSortMetaCtx applies getContextArgs");
                assert_eq!(tel.len(), 1, "and abstracts the context");
            } else {
                assert!(args.is_empty(), "`MetaS x []`: the spine must be empty");
                assert!(
                    tel.is_empty(),
                    "`idP 0`: the meta must live in the empty context"
                );
            }
        }
    }
}

