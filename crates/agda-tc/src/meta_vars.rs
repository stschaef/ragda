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
//! The spine classification is upstream's `isVarOrIrrelevant` and is tabulated
//! in `docs/TYPECHECKER-DESIGN.md` §3.5; [`InvertError`] is its failure side.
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

pub mod occurs;

/* -------------------------------------------------------------------------- */
/* Queries                                                                    */
/* -------------------------------------------------------------------------- */

/// `jMetaType`, still in [`Teletype`] form.
///
/// **Do not force this unless you need a real `Type`.**  `Teletype::force` is
/// the quadratic operation Mikan's meta-type change exists to avoid; every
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
/// This is the Mikan meta-type win in its usual shape: upstream computes the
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
    let (tel, body, _) = meta_tel_up_to_boundary(tc, m, n)?;
    Ok((tel, body))
}

/// `telViewUpToPathBoundary n (jMetaType …)`: [`meta_tel_up_to`] that also
/// peels **path types**, reporting the endpoints of each one it peels.
///
/// A meta of type `A i0 ≡ B` applied with an `IApply` elimination has one
/// more argument than its type has `Pi`s; the syntactic and the `Pi`-only
/// view both stopped short, `assign` then saw "not enough Pis", and the
/// constraint `B i =?= ?B ctx i` was never solved (the cubical Prelude's
/// `compPathP-filler`).
pub fn meta_tel_up_to_boundary(
    tc: &mut Tc<'_>,
    m: MetaId,
    n: usize,
) -> TCM<(Telescope, Type, crate::telescope::boundary::Boundary)> {
    let tt = meta_teletype(tc, m);
    if tt.tel.len() >= n {
        let (tel, ty) = meta_tel_up_to(tc, m, n)?;
        return Ok((tel, ty, crate::telescope::boundary::Boundary::default()));
    }
    // Fewer pending quantifiers than asked for: the extra `Pi`s (or paths)
    // are inside the body and have to be peeled off.  The meta's type is
    // closed, so it is viewed in the top context.
    // `telViewUpToPathBoundary n t`, whose `telViewUpTo'` **reduces** before it
    // looks for the next `Pi` — the syntactic view reported "not enough Pis"
    // for a meta whose type is a cubical `Partial φ A`, and `assign_meta`
    // turned that into `Impossible`.
    let ty = tt.force(&mut tc.st.terms, Tier::Scratch);
    tc.in_top_context(|tc| {
        crate::telescope::boundary::tel_view_up_to_path_boundary(tc, Some(n), ty)
    })
}

/// `isInstantiatedMeta'`: the solution, if there is one.
pub fn is_instantiated_meta(tc: &mut Tc<'_>, m: MetaId) -> TCM<Option<TermId>> {
    let MetaInstantiation::InstV(_) = tc.st.meta(m).instantiation else {
        return Ok(None);
    };
    let t = tc.st.terms.meta_v(Tier::Scratch, m, &[]);
    Ok(Some(crate::reduce::instantiate(tc, t)?))
}

/// `isBlockedTerm`.
#[must_use]
pub fn is_blocked_term(tc: &Tc<'_>, m: MetaId) -> bool {
    matches!(
        tc.st.meta(m).instantiation,
        MetaInstantiation::BlockedConst(_)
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
pub fn all_metas_in(tc: &Tc<'_>, root: TermId, out: &mut Vec<MetaId>) {
    let mut seen: FxHashSet<u32> = FxHashSet::default();
    let mut stack: Vec<Item> = vec![Item::T(root)];
    walk(tc, &mut stack, &mut seen, out);
}

/// As [`all_metas_in`], for a [`Type`] (both components).
pub fn all_metas_in_ty(tc: &Tc<'_>, ty: Type, out: &mut Vec<MetaId>) {
    let mut seen: FxHashSet<u32> = FxHashSet::default();
    let mut stack: Vec<Item> = vec![Item::T(ty.term), Item::S(ty.sort)];
    walk(tc, &mut stack, &mut seen, out);
}

fn walk(tc: &Tc<'_>, stack: &mut Vec<Item>, seen: &mut FxHashSet<u32>, out: &mut Vec<MetaId>) {
    while let Some(it) = stack.pop() {
        // The visited set is keyed on the raw handle, which is exactly the
        // §3.5 "visited set" win: upstream has no term identity and so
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
                    Term::MetaV(m, _) => out.push(m),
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
                    Term::Var(..) | Term::Def(..) | Term::Con(..) | Term::Dummy(..) => {}
                }
                for e in tc.st.terms.spine(t) {
                    push_elim(stack, *e);
                }
            }
            Item::S(s) => {
                match tc.st.terms.sort(s) {
                    Sort::Univ(_, l) => stack.push(Item::L(l)),
                    Sort::MetaS(m, _) => out.push(m),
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
/// context, the body is `ty`.  This is Mikan's "meta types stored as
/// `(Telescope, Type)`" and it is free here because [`Judgement`] already has
/// that shape: no `telePi_` is built, so the quadratic `PiSort` chain that
/// `telePi_` produces for a long context never exists.
pub fn new_meta_with(
    tc: &mut Tc<'_>,
    judgement: Judgement,
    kind: MetaKind,
    inst: MetaInstantiation,
) -> TCM<MetaId> {
    let context = tc.intern_context();
    let info = MetaInfo {
        context,
        checkpoint: tc.env.current_checkpoint,
        scope: crate::monad::base::ScopeId(0),
        range: tc.env.cold.range,
        modality: tc.env.cold.modality.clone(),
        // `miGeneralizable = defaultArg gen` where `gen <- viewTC
        // eGeneralizeMetas` (`Monad/MetaVars.hs createMetaInfo'`).  Upstream
        // stores the whole `Arg DoGeneralize`; here the `ArgInfo` half lives in
        // the generalisation pass's own table (see [`crate::generalize`]) and
        // only the "is it a candidate at all" bit is per-meta.
        generalizable: tc.env.cold.generalize_metas != crate::generalize::DoGeneralize::NoGeneralize,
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
    Ok(tc
        .st
        .new_meta(agda_syntax::top_level_module_name::ModuleNameHash::NONE, mv))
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
/// and `ipBoundary` are not carried — `Cmd_make_case` and the cubical
/// boundary display are the only readers and neither is ported — so what is
/// stored is exactly `ipMeta`.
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
    Ok((m, t))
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
/// `etaExpandMetaSafe` is not ported (see the module header on
/// [`eta_expand_meta_records`]); it is a completeness aid, and omitting it can
/// only postpone.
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
    let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &tel);
    let t = tc.st.terms.meta_v(Tier::Scratch, m, &args);
    // `addAwakeConstraint alwaysUnblock (FindInstance r x Nothing)`.
    crate::constraints::add_constraint(
        tc,
        Blocker::always(),
        crate::monad::state::Constraint::FindInstance {
            meta: m,
            candidates: None,
        },
    )?;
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
    let ty = crate::conversion::levels::level_type_pub(tc);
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

/// `assignTerm`: record the solution and wake everything blocked on it.
///
/// The `tel` is upstream's `instTel`: the *names and argument info* of the
/// parameters the body abstracts over, not a telescope of types.  See
/// [`Instantiation`] for why the solution is not a closed lambda.
pub fn assign_term(tc: &mut Tc<'_>, m: MetaId, tel: &[Arg<Symbol>], v: TermId) -> TCM<()> {
    if crate::monad::base::debug_constraints_enabled() {
        eprintln!(
            "[assign] {m:?} := {}",
            agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, v))
        );
    }
    if tc.st.meta(m).frozen == Frozen::Frozen {
        return impossible();
    }
    if !tc.env.flags.assign_metas() {
        return impossible();
    }
    let body: Persistent<TermId> = tc.st.terms.promote(v);
    let id = tc.st.push_instantiation(Instantiation {
        tel: tel.to_vec().into_boxed_slice(),
        body,
    });
    tc.st.set_instantiation(m, MetaInstantiation::InstV(id));
    crate::constraints::wakeup_constraints(tc, m)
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

/// `assign dir x args v target`: Miller pattern unification.
pub fn assign(
    tc: &mut Tc<'_>,
    dir: CompareDirection,
    x: MetaId,
    args: &[(crate::syntax_internal::ArgInfoId, TermId)],
    v: TermId,
    target: CompareAs,
) -> TCM<()> {
    let args = args.to_vec();
    assign_wrapper(tc, move |tc| {
        crate::constraints::add_or_unblocker(tc, Blocker::UnblockOnMeta(x), move |tc| {
            assign_go(tc, dir, x, &args, v, target)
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
        (tc.st.terms.term(v), &tc.st.meta(x).judgement)
    {
        crate::conversion::sorts::has_bigger_sort(tc, s)?;
    }

    if crate::monad::base::debug_constraints_enabled() {
        eprintln!("[assign-target] {x:?} as {target:?}");
    }
    check_solution_sort(tc, x, args, v, target)?;

    // Frozen metas are never instantiated.
    if tc.st.meta(x).frozen == Frozen::Frozen {
        return pattern_violation(Blocker::never());
    }
    if is_blocked_term(tc, x) {
        return pattern_violation(Blocker::UnblockOnMeta(x));
    }

    // The occurs check, which also prunes.
    let spine: Vec<Elim> = args.iter().map(|(i, t)| Elim::Apply(*i, *t)).collect();
    let vars = crate::free::free_var_map(&tc.st.terms, &spine);
    let v = match occurs::occurs_check(tc, x, &vars, v) {
        Ok(v) => v,
        Err(e) => {
            if crate::monad::base::debug_constraints_enabled() {
                eprintln!("[assign-occurs] {x:?}: {e:?}");
            }
            return Err(e);
        }
    };

    let fvs = crate::free::free_var_set(&tc.st.terms, &v);
    let n = args.len();
    let (m_tel, _) = meta_tel_up_to(tc, x, n)?;

    let no_prune = fvs.clone();

    let mut v = v;
    let mids = match inverse_subst(tc, &m_tel, args)? {
        Ok(ids) => {
            let bound: VarSet = ids.iter().map(|(i, _)| *i as usize).collect();
            if fvs.iter().all(|i| bound.member(i)) {
                Some(ids)
            } else {
                // The occurs check's reducing pass exists to remove a
                // forbidden variable that reduction erases, but its
                // non-reducing pass does not look inside every sort (a
                // `PiSort`'s domain), so a solution like `Set (piSort (P y p)
                // …)` for a meta that cannot see `p` passes it unreduced and
                // fails here.  One normalisation, re-tested, is what upstream's
                // `YesUnfold` traversal would have produced
                // (`Cubical.Foundations.Prelude`'s `ΠQ : … → x ≡ y → _`).
                let vn = crate::reduce::normalise(tc, v)?;
                let fvn = crate::free::free_var_set(&tc.st.terms, &vn);
                if vn != v && fvn.iter().all(|i| bound.member(i)) {
                    v = vn;
                    Some(ids)
                } else {
                    None
                }
            }
        }
        // Proper values in the spine could be *matched on*, so pruning is
        // unsound: an offending variable could be eliminated by the right
        // instantiation.
        Err(InvertError::CantInvert) => None,
        // Not variables, but not eliminable either: pruning is sound.
        Err(InvertError::NeutralArg) | Err(InvertError::ProjVar(_)) => {
            return attempt_pruning(tc, x, args, &no_prune)
        }
    };

    let Some(ids) = mids else {
        if crate::monad::base::debug_constraints_enabled() {
            eprintln!(
                "[assign-fvs] {x:?}: solution {} has variables outside the spine {fvs:?}",
                agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, v))
            );
        }
        let b = unblock_on_any_meta_in(tc, v)?;
        let b = crate::constraints::update_blocker(tc, b)?;
        if crate::monad::base::debug_constraints_enabled() {
            eprintln!("[assign-fvs] {x:?}: blocking on {b:?}");
        }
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

    let m = tc.env.context.len();
    assign_meta(tc, m, x, n, &ids, v)
}

/// `attemptPruning`.
///
/// **Commits its mutation and then throws.**  That asymmetry is deliberate and
/// is why `try_speculative` does not roll back on `PatternErr`: the pruning
/// must survive into the retry.  See §2.3 and Agda issue #2978.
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
        // **This is the `instantiateFull` that Mikan removed** (commit
        // `b168a06b` "perf: remove instantiateFull in killArgs", fixing "a
        // pretty bad case of quadratic type-checking time for long
        // telescopes").  Upstream writes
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
    let Some(sv) = crate::conversion::sorts::sort_of(tc, v)? else {
        return Ok(());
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
    let t2 = crate::conversion::elims::abort_if_blocked(tc, t2)?;
    let Term::Sort(s) = tc.st.terms.term(t2.term) else {
        // `shouldBeSort` failure: the meta's type is not a sort, so there is
        // nothing to check here.
        return Ok(());
    };
    if crate::monad::base::debug_constraints_enabled() {
        eprintln!("[solution-sort] {x:?}: {:?} vs {:?}", tc.st.terms.sort(sv), tc.st.terms.sort(s));
        let r = crate::conversion::sorts::compare_sort(tc, Comparison::CmpEq, sv, s);
        if let Err(e) = &r {
            eprintln!("[solution-sort] {x:?} failed: {e:?}");
        }
        return r;
    }
    crate::conversion::sorts::compare_sort(tc, Comparison::CmpEq, sv, s)
}

/* -------------------------------------------------------------------------- */
/* inverseSubst                                                               */
/* -------------------------------------------------------------------------- */

/// Why the spine could not be inverted.  §3.5's table, failure column.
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
    _tel: &Telescope,
    args: &[(crate::syntax_internal::ArgInfoId, TermId)],
) -> TCM<Result<SubstCand, InvertError>> {
    let n = args.len() as u32;
    let mut out: SubstCand = Vec::with_capacity(args.len());
    // `terms = map var (downFrom (size args))`: argument `j` becomes the
    // telescope variable `n - 1 - j`.
    let mut work: Vec<(crate::syntax_internal::ArgInfoId, TermId, TermId)> =
        Vec::with_capacity(args.len());
    for (j, (info, u)) in args.iter().enumerate() {
        let t = tc.st.terms.var(Tier::Scratch, n - 1 - j as u32, &[]);
        work.push((*info, *u, t));
    }
    // A record-constructor argument expands into its fields, so the worklist
    // grows; iterative, for the usual reason.
    while let Some((info, u, t)) = work.pop() {
        let ai = tc.st.terms.arg_info(info).clone();
        let irr = agda_syntax::common::is_irrelevant(&ai)
            || matches!(tc.st.terms.term(u), Term::DontCare(_));
        let u = match tc.st.terms.term(u) {
            Term::DontCare(w) => w,
            _ => u,
        };
        match tc.st.terms.term(u) {
            // i := x
            Term::Var(i, es) if es.is_empty() => cons(&mut out, irr, i, t),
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
                match (fields, crate::conversion::all_apply_elims(&es)) {
                    (Some(fs), Some(vs)) if fs.len() == vs.len() => {
                        for (k, (vi, vt)) in vs.into_iter().enumerate() {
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
                        if irr {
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
                    Some([(_, a)]) => match tc.st.terms.term(*a) {
                        Term::Var(i, inner) if inner.is_empty() => {
                            let info2 = tc
                                .st
                                .terms
                                .intern_arg_info(agda_syntax::common::default_arg_info());
                            let neg =
                                tc.st.terms.def(Tier::Scratch, q, &[Elim::Apply(info2, t)]);
                            cons(&mut out, irr, i, neg);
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
    Ok(Ok(out))
}

/// `cons`: add an entry, keeping at most one irrelevant entry per index and
/// letting a relevant entry displace irrelevant ones.
fn cons(out: &mut SubstCand, irrelevant: bool, i: u32, t: TermId) {
    if irrelevant {
        if !out.iter().any(|(j, _)| *j == i) {
            out.push((i, t));
        }
    } else {
        out.push((i, t));
    }
}

fn record_fields(tc: &Tc<'_>, c: QNameId) -> Option<Vec<Arg<QNameId>>> {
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
/// # What is deferred
///
/// Non-determinism is benign when the variable's type is a singleton
/// (Agda issue 593), which needs `isSingletonType` from `Records.hs`.  Without
/// it a repeated variable always fails, which makes the unifier prune where
/// upstream would solve: sound, less complete.
pub fn check_linearity(tc: &mut Tc<'_>, mut ids: SubstCand) -> TCM<Result<SubstCand, ()>> {
    let _ = &tc;
    ids.sort_by_key(|(i, _)| *i);
    let mut out: SubstCand = Vec::with_capacity(ids.len());
    let mut i = 0;
    while i < ids.len() {
        let mut j = i + 1;
        while j < ids.len() && ids[j].0 == ids[i].0 {
            j += 1;
        }
        if j - i > 1 {
            return Ok(Err(()));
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
    let (m_tel, residual, bs) = meta_tel_up_to_boundary(tc, x, n)?;
    if m_tel.len() < n {
        // Agda issue 903: the type may not provide enough `Pi`s because it is
        // blocked by a meta.
        let b = unblock_on_any_meta_in_ty(tc, residual)?;
        if b.is_never() {
            return impossible();
        }
        return pattern_violation(b);
    }
    let v2 = block_on_boundary(tc, &m_tel, residual, &bs, v2)?;
    let tel = tele_to_args(tc, &m_tel);
    assign_term(tc, x, &tel, v2)
}

/// `blockOnBoundary`: a solution for a meta whose type ends in paths must
/// agree with each path's endpoints, so it is blocked on those comparisons.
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
/// # Deviation from the Haskell original
///
/// Upstream adds `tel` on top of the *current* context; the meta's type is
/// closed, so the comparison is made in the top context extended by `tel`,
/// which keeps the blocked meta's own telescope exactly `tel` and the
/// solution closed over it.
fn block_on_boundary(
    tc: &mut Tc<'_>,
    tel: &Telescope,
    t: Type,
    bs: &crate::telescope::boundary::Boundary,
    v: TermId,
) -> TCM<TermId> {
    if bs.is_empty() {
        return Ok(v);
    }
    let bs = bs.clone();
    tc.in_top_context(|tc| {
        tc.add_context_tele(tel, |tc| {
            let pid = crate::constraints::new_problem(tc, |tc| {
                for (i, (x, y)) in &bs.entries {
                    let r = tc.st.terms.var(Tier::Scratch, *i, &[]);
                    let nr = crate::primitive::cubical::base::ineg(tc, r)?;
                    crate::conversion::cubical::equal_term_on_face(tc, nr, t, *x, v)?;
                    crate::conversion::cubical::equal_term_on_face(tc, r, t, *y, v)?;
                }
                Ok(())
            })?;
            block_term_on_problem(tc, t, v, pid)
        })
    })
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
    let tel = tc.context_telescope();
    // `BlockedConst $ abstract tel v`: the meta lives in the empty context at
    // type `telePi_ tel t` and is returned applied to the context, so its body
    // must be the *closed* `λ tel → v`.  Storing the open `v` made the unblocked
    // value `v` applied to the whole context -- harmless only in an empty
    // context, which is where every blocked term used to be made.
    let closed = crate::telescope::tele_lam(&mut tc.st.terms, Tier::Scratch, &tel, v);
    let body = tc.st.terms.promote(closed);
    let x = new_meta_with(
        tc,
        Judgement::HasType {
            cmp: Comparison::CmpLeq,
            ty: Teletype { tel: tel.clone(), ty },
        },
        MetaKind::Normal,
        MetaInstantiation::BlockedConst(body),
    )?;
    crate::constraints::add_constraint(
        tc,
        Blocker::UnblockOnProblem(pid),
        crate::monad::state::Constraint::UnBlock(x),
    )?;
    let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &tel);
    let blocked = tc.st.terms.meta_v(Tier::Scratch, x, &args);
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
    // "We don't return the blocked term instead create a fresh metavariable
    // that we compare against the blocked term once it's unblocked. This way
    // blocked terms can be instantiated before they are unblocked, thus making
    // constraint solving a bit more robust against instantiation order."
    //
    // The listener is an ordinary constraint blocked on `x` (see
    // `monad::state::Constraints`), and it belongs to **no** problem, as
    // `buildProblemConstraint_`'s empty problem set says: it must not keep the
    // enclosing problem open.
    //
    // # Deviation from the Haskell original
    //
    // `DontRunMetaOccursCheck` is not reproduced: this port always runs the
    // occurs check, which can only reject a solution upstream would accept
    // (Agda issue 585), never the reverse.
    if let MetaInstantiation::InstV(_) = tc.st.meta(x).instantiation {
        return crate::reduce::instantiate(tc, blocked);
    }
    let (m2, v2) = new_value_meta(tc, ty)?;
    tc.st.set_meta_twin(m2, Some(x));
    let (as_kind, pty) = crate::conversion::promote_as(tc, crate::conversion::CompareAs::AsTermsOf(ty));
    let lhs = tc.st.terms.promote(v2);
    let rhs = tc.st.terms.promote(blocked);
    let saved = tc.env.active_problems.take();
    let r = crate::constraints::add_constraint(
        tc,
        Blocker::UnblockOnMeta(x),
        crate::monad::state::Constraint::ValueCmp {
            cmp: Comparison::CmpEq,
            as_kind,
            ty: pty,
            lhs,
            rhs,
        },
    );
    tc.env.active_problems = saved;
    r?;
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
        // `--double-check` is off by default, and re-checking the solution
        // needs `CheckInternal.hs`.
        MetaInstantiation::InstV(_) => Ok(()),
    }
}

/* -------------------------------------------------------------------------- */
/* Eta expansion of metas                                                     */
/* -------------------------------------------------------------------------- */

/// `etaExpandMeta [Records] x`.
///
/// # What is deferred
///
/// Expanding `?x : R pars` into `con (?x₁ …) … (?xₙ …)` needs the record
/// machinery of `Rules/Record.hs` (instantiating `recTel` at the parameters,
/// and creating one meta per field in the meta's own context).  This is a
/// completeness aid: `assignE`'s caller already has a correct `Nothing`
/// branch — postpone on `unblockOnMeta x` — and that is what happens with this
/// stubbed.  Nothing unsound follows; a projected meta simply waits.
pub fn eta_expand_meta_records(tc: &mut Tc<'_>, x: MetaId) -> TCM<()> {
    let _ = (tc, x);
    Ok(())
}

/// `etaExpandBlocked`: eta-expand the meta a reduction is blocked on, if it is
/// of record type.
///
/// Stubbed with [`eta_expand_meta_records`]; returns its argument.
pub fn eta_expand_blocked(
    tc: &mut Tc<'_>,
    b: Blocked<TermId>,
) -> TCM<Blocked<TermId>> {
    let _ = tc;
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
            let Sort::MetaS(m, args) = tc.st.terms.sort(s) else {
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

