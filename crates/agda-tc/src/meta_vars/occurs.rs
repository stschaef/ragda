//! `Agda.TypeChecking.MetaVars.Occurs`: the occurs check and pruning.
//!
//! # Deviation from the Haskell original
//!
//! ## The check is an explicit machine, and it does not rewrite
//!
//! Upstream's `occurs` is a `ReaderT OccursCxt TCM` traversal that *returns a
//! rewritten term*.  Two changes:
//!
//! * **Iterative.**  Under `YesUnfold` the traversal reduces as it goes, so its
//!   depth is the depth of a *normal form* — exactly the case §6.1 and trap 5
//!   say must not be a Rust recursion.  The walk is an explicit stack over
//!   terms, sorts, levels and domains.
//! * **It returns its input unchanged on success.**  Upstream rewrites for two
//!   reasons: to re-wrap irrelevant subterms in `DontCare`, and to replace a
//!   forbidden variable of singleton type by its unique inhabitant.  The first
//!   is a no-op on the way out (the wrapper is already there); the second needs
//!   `isSingletonType` from `Records.hs`, which is not in this wave.  Returning
//!   the input **preserves sharing exactly** — a rewriting traversal rebuilds
//!   every node on every path and is precisely the hazard the pretty-printer
//!   port was OOM-killed by.
//!
//!   Under `YesUnfold` the check succeeds on the *reduct*, and
//!   [`occurs_check`] then returns the normal form rather than the input, so
//!   that a forbidden variable which reduction erases does not survive into
//!   the solution (and into `assign`'s `fvs ⊆ boundVars` test).  The
//!   non-reducing pass, the common case, still returns its input unchanged.
//!
//! ## The two Rust-specific wins §3.5 asks for
//!
//! * **Visited set.**  Arena ids give terms an identity that upstream does not
//!   have, so a shared subterm already cleared at the same `FlexRig`/modality
//!   is skipped.  Without it the check re-traverses a dag once per path.
//! * **`loose` pruning.**  The arena caches, per node, `1 +` the largest free
//!   de Bruijn index.  When that bound is below the number of binders we have
//!   stepped under, the subterm *cannot mention* any variable of the ambient
//!   context, so the whole `VarMap` lookup is switched off for the subtree
//!   ([`OccCtx::vars_ok`]).  The meta and definition checks still run.
//!
//! ## `killArgs` does no `instantiateFull`
//!
//! Mikan `b168a06b76` ("perf: remove instantiateFull in killArgs") measured
//! this as "a pretty bad case of quadratic type-checking time for long
//! telescopes": `instantiateFull` re-traversed the whole prefix of the
//! telescope — including the *sorts* of every entry, themselves metas — to
//! decide a single prune.  Here [`kill_args`] reads the meta's type straight
//! out of its [`crate::telescope::Teletype`], which already *is* the
//! `(Telescope, Type)` pair `telView` would have produced, so there is nothing
//! to instantiate and nothing to re-traverse.

use crate::monad::base::{impossible, pattern_violation, Frozen, Judgement, Tc, TCErr, TCM};
use crate::monad::state::Defn;
use crate::syntax_internal::{
    Abs, AbsKind, Blocker, Dom, DomId, Elim, LevelId, QNameId, Sort, SortId, Telescope, Term,
    TermId, Tier, Type,
};
use crate::telescope::Teletype;
use agda_syntax::common::{Arg, MetaId, Modality};
use agda_utils::VarSet;
use rustc_hash::FxHashSet;

/* -------------------------------------------------------------------------- */
/* The occurs context                                                         */
/* -------------------------------------------------------------------------- */

/// `UnfoldStrategy`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Unfold {
    NoUnfold,
    YesUnfold,
}

/// The `FlexRig` of the current position, with no meta set attached.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Rig {
    Flexible,
    WeaklyRigid,
    Unguarded,
    StronglyRigid,
}

impl Rig {
    /// `composeFlexRig WeaklyRigid`.
    fn weakly(self) -> Rig {
        match self {
            Rig::Flexible => Rig::Flexible,
            _ => Rig::WeaklyRigid,
        }
    }
    fn is_flexible(self) -> bool {
        self == Rig::Flexible
    }
}

/// `OccursCxt`, minus the parts this wave does not use.
#[derive(Clone, Debug)]
struct OccCtx {
    unfold: Unfold,
    rig: Rig,
    /// Number of binders stepped under since the check started.
    locals: u32,
    modality: Modality,
    /// The `loose`-pruning flag: the subtree cannot mention an ambient
    /// variable, so the variable check is off.  See the module header.
    vars_ok: bool,
}

impl OccCtx {
    fn same(&self, other: &OccCtx) -> bool {
        self.unfold == other.unfold
            && self.rig == other.rig
            && self.locals == other.locals
            && self.vars_ok == other.vars_ok
            && agda_syntax::common::same_modality(&self.modality, &other.modality)
    }
}

/// One item of the walk.
#[derive(Clone, Copy)]
enum Item {
    T(TermId),
    S(SortId),
    L(LevelId),
    D(DomId),
    E(Elim),
}

fn item_key(i: Item) -> u64 {
    match i {
        Item::T(t) => u64::from(t.raw()),
        Item::S(s) => u64::from(s.raw()) | 1 << 32,
        Item::L(l) => u64::from(l.raw()) | 2 << 32,
        Item::D(d) => u64::from(d.0) | 3 << 32,
        Item::E(Elim::Apply(i, t)) => {
            (u64::from(t.raw()) | 4 << 32) ^ (u64::from(i.0) << 40)
        }
        Item::E(Elim::Proj(_, q)) => u64::from(q.0) | 5 << 32,
        Item::E(Elim::IApply(x, y, r)) => {
            (u64::from(x.raw()) ^ (u64::from(y.raw()) << 12) ^ (u64::from(r.raw()) << 24))
                | 6 << 32
        }
    }
}

/// The machine: a context arena, a job stack and a visited set.
struct Occ<'v> {
    meta: MetaId,
    xs: &'v crate::free::VarMap,
    ctxs: Vec<OccCtx>,
    jobs: Vec<(Item, u32)>,
    seen: FxHashSet<(u64, u32)>,
    /// Definitions already checked for an occurrence of `meta`.
    checked_defs: FxHashSet<QNameId>,
    /// Blockers met on the way; combined into the failure if there is one.
    /// This replaces upstream's per-node `addOrUnblocker`.
    pending: Blocker,
}

impl Occ<'_> {
    fn intern(&mut self, c: OccCtx) -> u32 {
        if let Some(i) = self.ctxs.iter().position(|d| d.same(&c)) {
            return i as u32;
        }
        self.ctxs.push(c);
        (self.ctxs.len() - 1) as u32
    }
    fn ctx(&self, i: u32) -> OccCtx {
        self.ctxs[i as usize].clone()
    }
    fn push(&mut self, it: Item, c: u32) {
        self.jobs.push((it, c));
    }
}

/* -------------------------------------------------------------------------- */
/* occursCheck                                                                */
/* -------------------------------------------------------------------------- */

/// `occursCheck m xs v`: when assigning `m xs := v`, check that `m` does not
/// occur in `v` and that `v`'s free variables are contained in `xs`.
///
/// Two passes, as upstream: first without unfolding definitions (treating
/// their arguments as flexible), then — only if that was *inconclusive*, i.e.
/// threw `PatternErr` — again with full unfolding.
pub fn occurs_check(
    tc: &mut Tc<'_>,
    m: MetaId,
    xs: &crate::free::VarMap,
    v: TermId,
) -> TCM<TermId> {
    let irrelevant_meta =
        agda_syntax::common::is_irrelevant(&tc.st.meta(m).info.modality);
    let modality = tc.st.meta(m).info.modality.clone();
    match run(tc, m, xs, v, Unfold::NoUnfold, modality.clone()) {
        Ok(()) => Ok(v),
        Err(TCErr::PatternErr(_)) if !irrelevant_meta => {
            match run(tc, m, xs, v, Unfold::YesUnfold, modality) {
                // Upstream's `occurs` under `YesUnfold` returns the term it
                // rebuilt while reducing at every node, i.e. the reduct in
                // which the forbidden variables that reduction erases are
                // gone.  Returning `v` itself (see the module header) made
                // `assign`'s `fvs ⊆ boundVars` test fail on exactly those
                // variables — `?A =?= B (refl {x = x} i)` with `i` not in
                // `?A`'s scope was postponed forever instead of solved with
                // `B x`.  This pass only runs after the non-reducing one has
                // failed, so the normalisation is paid only where it is
                // needed, and `assign` re-checks the free variables of what
                // is returned.
                Ok(()) => crate::reduce::normalise(tc, v),
                Err(e) => Err(e),
            }
        }
        Err(e) => Err(e),
    }
}

fn run(
    tc: &mut Tc<'_>,
    m: MetaId,
    xs: &crate::free::VarMap,
    v: TermId,
    unfold: Unfold,
    modality: Modality,
) -> TCM<()> {
    let root = OccCtx {
        unfold,
        rig: Rig::StronglyRigid,
        locals: 0,
        modality,
        vars_ok: false,
    };
    let mut o = Occ {
        meta: m,
        xs,
        ctxs: vec![root],
        jobs: vec![(Item::T(v), 0)],
        seen: FxHashSet::default(),
        checked_defs: FxHashSet::default(),
        pending: Blocker::never(),
    };
    match drive(tc, &mut o) {
        // `never` is `either`'s unit, so this is "add whatever we learned".
        Err(TCErr::PatternErr(b)) => Err(TCErr::PatternErr(b.either(o.pending))),
        other => other,
    }
}

fn drive(tc: &mut Tc<'_>, o: &mut Occ<'_>) -> TCM<()> {
    while let Some((it, ci)) = o.jobs.pop() {
        if !o.seen.insert((item_key(it), ci)) {
            continue;
        }
        step(tc, o, it, ci)?;
    }
    Ok(())
}

fn step(tc: &mut Tc<'_>, o: &mut Occ<'_>, it: Item, ci: u32) -> TCM<()> {
    let c = o.ctx(ci);
    match it {
        Item::E(Elim::Proj(..)) => Ok(()),
        Item::E(Elim::Apply(info, t)) => {
            let md = tc.st.terms.arg_info(info).modality.clone();
            let c2 = OccCtx {
                modality: agda_syntax::common::compose_modality(&md, &c.modality),
                ..c
            };
            let ci2 = o.intern(c2);
            o.push(Item::T(t), ci2);
            Ok(())
        }
        Item::E(Elim::IApply(x, y, r)) => {
            o.push(Item::T(x), ci);
            o.push(Item::T(y), ci);
            o.push(Item::T(r), ci);
            Ok(())
        }
        Item::D(d) => {
            let dom: Dom = *tc.st.terms.dom(d);
            o.push(Item::T(dom.value), ci);
            if let Some(s) = dom.sort {
                o.push(Item::S(s), ci);
            }
            Ok(())
        }
        Item::L(l) => {
            for p in tc.st.terms.level_plus(l).to_vec() {
                o.push(Item::T(p.atom), ci);
            }
            Ok(())
        }
        Item::S(s) => step_sort(tc, o, s, ci, &c),
        Item::T(t) => step_term(tc, o, t, ci, &c),
    }
}

/// `unfoldB`.
fn unfold_b(tc: &mut Tc<'_>, c: &OccCtx, t: TermId) -> TCM<(TermId, Blocker)> {
    if c.unfold == Unfold::YesUnfold && !agda_syntax::common::is_irrelevant(&c.modality) {
        let b = crate::reduce::whnf(tc, t)?;
        Ok((*b.value(), b.blocker()))
    } else {
        Ok((crate::reduce::instantiate(tc, t)?, Blocker::never()))
    }
}

fn step_term(
    tc: &mut Tc<'_>,
    o: &mut Occ<'_>,
    t0: TermId,
    _ci: u32,
    c: &OccCtx,
) -> TCM<()> {
    let (t, blocker) = unfold_b(tc, c, t0)?;
    let is_meta = matches!(tc.st.terms.term(t), Term::MetaV(..));

    // `flexIfBlocked`: a blocked term becomes flexible (except a bare meta,
    // which must stay rigid so that pruning fires), and we remember what
    // blocked it.
    let mut c = c.clone();
    if !blocker.is_never() {
        o.pending = o.pending.clone().either(blocker);
        if !is_meta {
            c.rig = Rig::Flexible;
        }
    }
    // The `loose` win: a subterm whose free-variable bound is at or below the
    // binder depth cannot mention any ambient variable.
    if !c.vars_ok && tc.st.terms.loose(t) <= c.locals {
        c.vars_ok = true;
    }
    let ci = o.intern(c.clone());

    match tc.st.terms.term(t) {
        Term::Var(i, _) => {
            if !variable_check(o, &c, i) {
                return abort_var(tc, &c, o.meta, i);
            }
            let weak = o.intern(OccCtx {
                rig: c.rig.weakly(),
                ..c.clone()
            });
            for e in tc.st.terms.spine(t).to_vec() {
                o.push(Item::E(e), weak);
            }
            Ok(())
        }
        Term::Lam(info, f) => {
            let md = tc.st.terms.arg_info(info).modality.clone();
            let under = o.intern(OccCtx {
                locals: c.locals + 1,
                modality: agda_syntax::common::compose_modality(&md, &c.modality),
                ..c.clone()
            });
            o.push(Item::T(body_of(f)), under);
            Ok(())
        }
        Term::Level(l) => {
            o.push(Item::L(l), ci);
            Ok(())
        }
        Term::Lit(_) | Term::Dummy(..) => Ok(()),
        Term::DontCare(u) => {
            let mut md = c.modality.clone();
            md.relevance = agda_syntax::common::irrelevant();
            let irr = o.intern(OccCtx {
                modality: md,
                ..c.clone()
            });
            o.push(Item::T(u), irr);
            Ok(())
        }
        Term::Def(d, _) => {
            definition_check(tc, o, &c, d)?;
            meta_occurs_qname(tc, o, d)?;
            let inner = if is_data_or_record(tc, d) {
                // A data or record type constructor propagates strong
                // occurrences, since e.g. `x = List x` is unsolvable.
                ci
            } else {
                o.intern(match c.unfold {
                    Unfold::NoUnfold => OccCtx {
                        rig: Rig::Flexible,
                        ..c.clone()
                    },
                    Unfold::YesUnfold => OccCtx {
                        rig: c.rig.weakly(),
                        ..c.clone()
                    },
                })
            };
            for e in tc.st.terms.spine(t).to_vec() {
                o.push(Item::E(e), inner);
            }
            Ok(())
        }
        Term::Con(ch, _, _) => {
            let name = tc.st.terms.con_head(ch).name;
            definition_check(tc, o, &c, name)?;
            let es = tc.st.terms.spine(t).to_vec();
            // `conArgs`: without unfolding, a path constructor's `IApply`
            // arguments are flexible, since `c es i0` can reduce.
            let inner = if c.unfold == Unfold::NoUnfold
                && es.iter().any(|e| matches!(e, Elim::IApply(..)))
            {
                o.intern(OccCtx {
                    rig: Rig::Flexible,
                    ..c.clone()
                })
            } else {
                ci
            };
            for e in es {
                o.push(Item::E(e), inner);
            }
            Ok(())
        }
        Term::Pi(d, b) => {
            let md = tc.st.terms.arg_info(tc.st.terms.dom(d).info).modality.clone();
            o.push(Item::D(d), ci);
            let under = o.intern(OccCtx {
                locals: c.locals + 1,
                modality: agda_syntax::common::compose_modality(&md, &c.modality),
                ..c.clone()
            });
            let body = b.body;
            o.push(Item::T(body.term), under);
            o.push(Item::S(body.sort), under);
            Ok(())
        }
        Term::Sort(s) => {
            let mut md = c.modality.clone();
            md.relevance = agda_syntax::common::shape_irrelevant();
            let sh = o.intern(OccCtx {
                modality: md,
                ..c.clone()
            });
            o.push(Item::S(s), sh);
            Ok(())
        }
        Term::MetaV(m2, _) => {
            meta_check(tc, o, &c, m2)?;
            let es = tc.st.terms.spine(t).to_vec();
            let flex = o.intern(OccCtx {
                rig: Rig::Flexible,
                ..c.clone()
            });
            meta_args(tc, o, &c, m2, &es, flex)
        }
    }
}

fn body_of(f: Abs<TermId>) -> TermId {
    f.body
}

/// The arguments of a meta, with the prune-on-failure retry.
///
/// This is the one place the machine nests: the sub-check must be *caught*, and
/// the nesting depth is the depth of meta-in-meta nesting, which is bounded by
/// the meta chain rather than by a normal form.
fn meta_args(
    tc: &mut Tc<'_>,
    o: &mut Occ<'_>,
    c: &OccCtx,
    m2: MetaId,
    es: &[Elim],
    flex: u32,
) -> TCM<()> {
    let mut sub = Occ {
        meta: o.meta,
        xs: o.xs,
        ctxs: o.ctxs.clone(),
        jobs: es.iter().map(|e| (Item::E(*e), flex)).collect(),
        seen: std::mem::take(&mut o.seen),
        checked_defs: std::mem::take(&mut o.checked_defs),
        pending: Blocker::never(),
    };
    let r = drive(tc, &mut sub);
    o.seen = std::mem::take(&mut sub.seen);
    o.checked_defs = std::mem::take(&mut sub.checked_defs);
    o.pending = o.pending.clone().either(sub.pending);
    match r {
        Ok(()) => Ok(()),
        // On a pattern violation, try to remove the offending flexible
        // occurrences — but not if we are already in a flexible context, and
        // not if the meta is projected (Agda issue 1070).
        Err(TCErr::PatternErr(e)) if !c.rig.is_flexible() => {
            let Some(vs) = crate::conversion::all_apply_elims(es) else {
                return Err(TCErr::PatternErr(e));
            };
            let vs: Vec<TermId> = vs.into_iter().map(|(_, t)| t).collect();
            let allowed = allowed_vars(o, c);
            let r = prune(tc, m2, &vs, &allowed)?;
            if r == PruneResult::PrunedEverything {
                // Restart the check on the pruned term.
                let mv = tc.st.terms.meta_v(Tier::Scratch, m2, es);
                let t = crate::reduce::instantiate(tc, mv)?;
                let ci = o.intern(c.clone());
                o.push(Item::T(t), ci);
                Ok(())
            } else {
                Err(TCErr::PatternErr(e))
            }
        }
        Err(e) => Err(e),
    }
}

/// `allowedVars`.
fn allowed_vars(o: &Occ<'_>, c: &OccCtx) -> impl Fn(usize) -> bool + use<> {
    let locals = c.locals as usize;
    let allowed: FxHashSet<u32> = o.xs.iter().map(|(i, _)| *i).collect();
    move |i: usize| i < locals || allowed.contains(&((i - locals) as u32))
}

/// `variableCheck`.
fn variable_check(o: &Occ<'_>, c: &OccCtx, i: u32) -> bool {
    if i < c.locals {
        // Bound here.  Upstream also checks the *binder's* modality against
        // the current one; that table is not kept here (see the module
        // header), and omitting it only ever accepts more.
        return true;
    }
    if c.vars_ok {
        return true;
    }
    match o.xs.lookup(i - c.locals) {
        None => false,
        Some(occ) => {
            agda_syntax::common::more_usable_modality(&occ.modality, &c.modality)
        }
    }
}

/// `abort neverUnblock (MetaCannotDependOn …)`.
///
/// Hard when the position is strongly rigid and relevant — the constraint is
/// genuinely unsolvable — and a soft `PatternErr` otherwise.
fn abort_var(tc: &Tc<'_>, c: &OccCtx, m: MetaId, i: u32) -> TCM<()> {
    let hard = !agda_syntax::common::is_irrelevant(&c.modality)
        && c.rig == Rig::StronglyRigid;
    if hard {
        Err(TCErr::TypeError(Box::new(
            crate::monad::base::TypeErrorData {
                call: tc.env.call.clone(),
                range: tc.env.cold.range,
                context: crate::monad::context::ContextId::EMPTY,
                checkpoint: tc.env.current_checkpoint,
                kind: crate::monad::base::TypeError::GenericError(
                    format!(
                        "the metavariable {m:?} cannot depend on the variable {i}"
                    )
                    .into_boxed_str(),
                ),
            },
        )))
    } else {
        pattern_violation(Blocker::never())
    }
}

/// `unfold`, at a sort.
///
/// Upstream's `instance Occurs Sort` opens with `unfold s`, which is
/// `instantiate` under `NoUnfold` and `reduce` under `YesUnfold`.  The sort
/// walker below had neither, and that omission is not merely a missed
/// simplification: it is a non-termination bug.  A *solved* `MetaS` reaching
/// `meta_check` takes its "meta is already solved" arm, which blocks on that
/// meta; `update_blocker` then rewrites a blocker naming a solved meta to
/// `alwaysUnblock`; and `TCState::add_constraint` files an always-blocked
/// constraint on the **awake** queue, which the enclosing
/// `solve_awake_constraints` drains straight back into the same violation.
/// The loop makes no progress and allocates a fresh constraint, a fresh
/// closure and fresh scratch nodes on every turn.
///
/// Measured on `test/Succeed/Issue3859b.agda` before this call existed:
/// 1.79 M `meta_check` failures, every one of them the already-solved arm,
/// every one reached from the sort walker, 0 from the term walker (the term
/// walker calls `unfold_b`, which is why it never saw one).
fn unfold_sort(tc: &mut Tc<'_>, c: &OccCtx, s: SortId) -> TCM<SortId> {
    match c.unfold {
        Unfold::NoUnfold => crate::reduce::instantiate_sort(tc, s),
        Unfold::YesUnfold => Ok(*crate::conversion::sorts::reduce_sort(tc, s)?.value()),
    }
}

fn step_sort(
    tc: &mut Tc<'_>,
    o: &mut Occ<'_>,
    s: SortId,
    ci: u32,
    c: &OccCtx,
) -> TCM<()> {
    let s = unfold_sort(tc, c, s)?;
    match tc.st.terms.sort(s) {
        Sort::Univ(_, l) => {
            o.push(Item::L(l), ci);
            Ok(())
        }
        Sort::PiSort(d, s1, cod) => {
            o.push(Item::D(d), ci);
            o.push(Item::S(s1), ci);
            let under = o.intern(OccCtx {
                locals: c.locals + 1,
                ..c.clone()
            });
            o.push(Item::S(cod.body), under);
            Ok(())
        }
        Sort::FunSort(a, b) => {
            o.push(Item::S(a), ci);
            o.push(Item::S(b), ci);
            Ok(())
        }
        Sort::UnivSort(a) => {
            o.push(Item::S(a), ci);
            Ok(())
        }
        Sort::MetaS(m2, _) => {
            meta_check(tc, o, c, m2)?;
            let es = tc.st.terms.sort_spine(s).to_vec();
            let flex = o.intern(OccCtx {
                rig: Rig::Flexible,
                ..c.clone()
            });
            meta_args(tc, o, c, m2, &es, flex)
        }
        Sort::DefS(d, _) => {
            definition_check(tc, o, c, d)?;
            for e in tc.st.terms.sort_spine(s).to_vec() {
                o.push(Item::E(e), ci);
            }
            Ok(())
        }
        Sort::Inf(..)
        | Sort::SizeUniv
        | Sort::LockUniv
        | Sort::LevelUniv
        | Sort::IntervalUniv
        | Sort::DummyS(_) => Ok(()),
    }
}

/// `definitionCheck`: a name declared in an irrelevant or erased context
/// cannot be used here.
fn definition_check(tc: &mut Tc<'_>, o: &Occ<'_>, c: &OccCtx, d: QNameId) -> TCM<()> {
    let _ = (o, c);
    if tc.st.def_id(d).is_none() {
        // Agda #5492: the definition is not in scope, which should not happen
        // but does; bail out softly.
        return pattern_violation(Blocker::always());
    }
    // The modality of a *definition* is not represented in `Definition` yet
    // (it is `defArgInfo` upstream), so the irrelevance/erasure part of this
    // check is deferred with the modality machinery.
    Ok(())
}

fn is_data_or_record(tc: &Tc<'_>, d: QNameId) -> bool {
    matches!(
        tc.st.def_id(d).and_then(|i| tc.st.definition(i)).map(|x| &x.the_def),
        Some(Defn::Datatype(_)) | Some(Defn::Record(_))
    )
}

/// `metaCheck`: the meta we are solving must not occur, and a meta in an
/// unusable modality is promoted rather than rejected.
fn meta_check(tc: &mut Tc<'_>, o: &Occ<'_>, c: &OccCtx, m2: MetaId) -> TCM<()> {
    if m2 == o.meta {
        // Not a hard error: `? (Q A) = Q (? A)` can be solved by the identity
        // (Agda issue 795), so this only postpones.
        return pattern_violation(Blocker::never());
    }
    let mmod = tc.st.meta(m2).info.modality.clone();
    let mut want = mmod.clone();
    want.relevance = c.modality.relevance.clone();
    want.quantity = c.modality.quantity.clone();
    if agda_syntax::common::more_usable_modality(&mmod, &want) {
        return Ok(());
    }
    let fail = |_tc: &mut Tc<'_>| pattern_violation::<()>(Blocker::UnblockOnMeta(m2));
    if tc.st.meta(m2).frozen == Frozen::Frozen {
        return fail(tc);
    }
    if !tc.st.meta(m2).instantiation.is_open() {
        return fail(tc);
    }
    if !tc.env.flags.assign_metas() {
        return fail(tc);
    }
    if c.rig.is_flexible() || c.rig == Rig::Unguarded {
        return fail(tc);
    }
    // Promote the meta to the required modality.  Journaled, as §2.3 requires.
    tc.st.set_meta_modality(m2, want);
    crate::constraints::wakeup_constraints(tc, m2)
}

/// `metaOccurs m d`: does the meta occur in the definition's own body?
fn meta_occurs_qname(tc: &mut Tc<'_>, o: &mut Occ<'_>, d: QNameId) -> TCM<()> {
    if !o.checked_defs.insert(d) {
        return Ok(());
    }
    let Some(def) = tc.st.def_id(d).and_then(|i| tc.st.definition(i)) else {
        return Ok(());
    };
    let mut roots: Vec<TermId> = vec![def.ty.get().term];
    if let Defn::Function(fd) = &def.the_def {
        for cl in fd.clauses.iter() {
            if let Some(b) = cl.body {
                roots.push(b);
            }
        }
    }
    for r in roots {
        let mut ms = Vec::new();
        crate::meta_vars::all_metas_in(tc, r, &mut ms);
        if ms.contains(&o.meta) {
            return pattern_violation(Blocker::never());
        }
    }
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* Pruning                                                                    */
/* -------------------------------------------------------------------------- */

/// `PruneResult`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PruneResult {
    /// The kill list is empty or all `False`.
    NothingToPrune,
    /// No kill is possible (type dependencies, or the meta is frozen).
    PrunedNothing,
    /// Some prescribed kills were carried out.
    PrunedSomething,
    /// All prescribed kills were carried out.
    PrunedEverything,
}

/// `prune m' vs xs`: try to remove every argument of `vs` whose free variables
/// are not contained in `xs`.
pub fn prune(
    tc: &mut Tc<'_>,
    m2: MetaId,
    vs: &[TermId],
    allowed: &dyn Fn(usize) -> bool,
) -> TCM<PruneResult> {
    let mut kills = Vec::with_capacity(vs.len());
    for v in vs {
        match has_bad_rigid(tc, allowed, *v)? {
            // Agda issue 1147: a matchable argument means we cannot prune at
            // all, because the offending variables could be removed by
            // reduction for a suitable instantiation.
            None => return Ok(PruneResult::PrunedNothing),
            Some(b) => kills.push(b),
        }
    }
    kill_args(tc, &kills, m2)
}

/// `hasBadRigid xs v`.
///
/// `Ok(None)` is upstream's exception: the argument is matchable.
fn has_bad_rigid(
    tc: &mut Tc<'_>,
    allowed: &dyn Fn(usize) -> bool,
    t: TermId,
) -> TCM<Option<bool>> {
    let mut t = t;
    loop {
        let tb = crate::reduce::whnf(tc, t)?;
        let u = *tb.value();
        return Ok(match tc.st.terms.term(u) {
            Term::Var(x, _) => Some(!allowed(x as usize)),
            // Agda issue 1153: a lambda has to be considered matchable.
            Term::Lam(..) => None,
            Term::DontCare(w) => {
                t = w;
                continue;
            }
            Term::Def(f, _) => {
                if !is_neutral(tc, &tb, f) {
                    None
                } else {
                    let es: Vec<Elim> = tc.st.terms.spine(u).to_vec();
                    Some(rigid_vars_not_contained_in_elims(tc, &es, allowed)?)
                }
            }
            Term::Pi(..) | Term::Level(_) | Term::Sort(_) => {
                Some(any_rigid_term(tc, u, allowed)?)
            }
            // A constructor can be eliminated by pattern matching, so the
            // variables under it are not rigid — except under an eta record,
            // where there is nothing to match on.
            Term::Con(c, _, _) => {
                let name = tc.st.terms.con_head(c).name;
                if is_eta_con(tc, name) {
                    let es: Vec<Elim> = tc.st.terms.spine(u).to_vec();
                    let Some(args) = crate::conversion::all_apply_elims(&es) else {
                        return Ok(None);
                    };
                    let mut all = true;
                    for (_, a) in args {
                        match has_bad_rigid(tc, allowed, a)? {
                            None => return Ok(None),
                            Some(b) => all = all && b,
                        }
                    }
                    Some(all)
                } else {
                    None
                }
            }
            // Matchable / potentially matchable.
            Term::Lit(_) | Term::MetaV(..) => None,
            Term::Dummy(..) => Some(false),
        });
    }
}

fn is_eta_con(tc: &Tc<'_>, c: QNameId) -> bool {
    match tc.st.def_id(c).and_then(|i| tc.st.definition(i)) {
        Some(d) => match &d.the_def {
            Defn::Constructor(cd) => crate::conversion::is_eta_record(tc, cd.data_name),
            _ => false,
        },
        None => false,
    }
}

/// `isNeutral`: is `Def f es` finally stuck?
fn is_neutral(tc: &Tc<'_>, b: &crate::syntax_internal::Blocked<TermId>, f: QNameId) -> bool {
    use crate::syntax_internal::{Blocked, NotBlocked};
    let Some(def) = tc.st.def_id(f).and_then(|i| tc.st.definition(i)) else {
        return false;
    };
    if !def.matchable.is_empty() {
        return false;
    }
    match &def.the_def {
        Defn::AbstractDefn(_) | Defn::Axiom { .. } | Defn::Datatype(_) | Defn::Record(_) => true,
        Defn::Function(_) => matches!(
            b,
            Blocked::NotBlocked(NotBlocked::StuckOn(_), _)
                | Blocked::NotBlocked(NotBlocked::AbsurdMatch, _)
        ),
        _ => false,
    }
}

/// `rigidVarsNotContainedIn`, over a spine.
fn rigid_vars_not_contained_in_elims(
    tc: &mut Tc<'_>,
    es: &[Elim],
    allowed: &dyn Fn(usize) -> bool,
) -> TCM<bool> {
    for e in es {
        match e {
            Elim::Apply(i, t) => {
                // Irrelevant arguments are definitionally equal to anything,
                // so their variables are not "definitely rigid".
                if agda_syntax::common::is_irrelevant(tc.st.terms.arg_info(*i)) {
                    continue;
                }
                if any_rigid_term(tc, *t, allowed)? {
                    return Ok(true);
                }
            }
            Elim::Proj(..) => {}
            Elim::IApply(x, y, r) => {
                for t in [x, y, r] {
                    if any_rigid_term(tc, *t, allowed)? {
                        return Ok(true);
                    }
                }
            }
        }
    }
    Ok(false)
}

/// `anyRigid`: is some *definitely rigid* variable forbidden?
///
/// Iterative, and it reduces as it goes (Agda issue 1386 — a forbidden
/// variable in a dead subterm must not block pruning), so its depth is again a
/// normal-form property.
fn any_rigid_term(
    tc: &mut Tc<'_>,
    root: TermId,
    allowed: &dyn Fn(usize) -> bool,
) -> TCM<bool> {
    enum J {
        T(TermId, u32),
        S(SortId, u32),
        L(LevelId, u32),
        D(DomId, u32),
    }
    fn push_elim_j(jobs: &mut Vec<J>, tc: &Tc<'_>, e: Elim, depth: u32) {
        match e {
            Elim::Apply(i, t) => {
                // Irrelevant arguments are definitionally equal to anything, so
                // their variables are not "definitely rigid".
                if !agda_syntax::common::is_irrelevant(tc.st.terms.arg_info(i)) {
                    jobs.push(J::T(t, depth));
                }
            }
            Elim::Proj(..) => {}
            Elim::IApply(x, y, r) => {
                jobs.push(J::T(x, depth));
                jobs.push(J::T(y, depth));
                jobs.push(J::T(r, depth));
            }
        }
    }
    let mut jobs: Vec<J> = vec![J::T(root, 0)];
    let mut seen: FxHashSet<(u64, u32)> = FxHashSet::default();
    while let Some(j) = jobs.pop() {
        let key = match &j {
            J::T(t, d) => (u64::from(t.raw()), *d),
            J::S(s, d) => (u64::from(s.raw()) | 1 << 32, *d),
            J::L(l, d) => (u64::from(l.raw()) | 2 << 32, *d),
            J::D(x, d) => (u64::from(x.0) | 3 << 32, *d),
        };
        if !seen.insert(key) {
            continue;
        }
        match j {
            J::T(t, depth) => {
                let tb = crate::reduce::whnf(tc, t)?;
                let u = *tb.value();
                let blocked = matches!(tb, crate::syntax_internal::Blocked::Blocked(..));
                match tc.st.terms.term(u) {
                    Term::Var(i, _) => {
                        // Forbidden iff free in the ambient context and not
                        // allowed there; see the level/index conversion note.
                        if i >= depth && !allowed((i - depth) as usize) {
                            return Ok(true);
                        }
                        for e in tc.st.terms.spine(u).to_vec() {
                            push_elim_j(&mut jobs, tc, e, depth);
                        }
                    }
                    Term::Lam(_, b) => jobs.push(J::T(b.body, depth + 1)),
                    Term::Lit(_) | Term::MetaV(..) | Term::DontCare(_) | Term::Dummy(..) => {}
                    Term::Def(_, _) => {
                        // If the definition is blocked by a meta its arguments
                        // may be in flexible positions; if it is incomplete,
                        // arguments can disappear when more clauses arrive.
                        let incomplete = matches!(
                            tb,
                            crate::syntax_internal::Blocked::NotBlocked(
                                crate::syntax_internal::NotBlocked::MissingClauses(_),
                                _
                            )
                        );
                        if !blocked && !incomplete {
                            for e in tc.st.terms.spine(u).to_vec() {
                                push_elim_j(&mut jobs, tc, e, depth);
                            }
                        }
                    }
                    Term::Con(..) => {
                        for e in tc.st.terms.spine(u).to_vec() {
                            push_elim_j(&mut jobs, tc, e, depth);
                        }
                    }
                    Term::Pi(d, b) => {
                        jobs.push(J::D(d, depth));
                        jobs.push(J::T(b.body.term, depth + 1));
                        jobs.push(J::S(b.body.sort, depth + 1));
                    }
                    Term::Sort(s) => jobs.push(J::S(s, depth)),
                    Term::Level(l) => jobs.push(J::L(l, depth)),
                }
            }
            J::S(s, depth) => match tc.st.terms.sort(s) {
                Sort::Univ(_, l) => jobs.push(J::L(l, depth)),
                Sort::UnivSort(a) => jobs.push(J::S(a, depth)),
                // Upstream's `AnyRigid Sort` stops at every other sort.
                _ => {}
            },
            J::L(l, depth) => {
                for p in tc.st.terms.level_plus(l).to_vec() {
                    jobs.push(J::T(p.atom, depth));
                }
            }
            J::D(d, depth) => {
                let dom = *tc.st.terms.dom(d);
                if !agda_syntax::common::is_irrelevant(tc.st.terms.arg_info(dom.info)) {
                    jobs.push(J::T(dom.value, depth));
                    if let Some(s) = dom.sort {
                        jobs.push(J::S(s, depth));
                    }
                }
            }
        }
    }
    Ok(false)
}

/* -------------------------------------------------------------------------- */
/* killArgs                                                                   */
/* -------------------------------------------------------------------------- */

/// `killArgs [k1..kn] x`: prune argument `i` of `x` when `ki`.
///
/// **No `instantiateFull`.**  See the module header: the meta's type is
/// already a `(Telescope, Type)` pair, so the `telView` upstream needs
/// `instantiateFull` for is a field read.
pub fn kill_args(tc: &mut Tc<'_>, kills: &[bool], m: MetaId) -> TCM<PruneResult> {
    if !kills.iter().any(|b| *b) {
        return Ok(PruneResult::NothingToPrune);
    }
    if tc.st.meta(m).frozen == Frozen::Frozen || !tc.env.flags.assign_metas() {
        return Ok(PruneResult::PrunedNothing);
    }
    let tt: Teletype = crate::meta_vars::meta_teletype(tc, m);
    // The pending telescope is the `telView` of the meta's type, for free.
    // If the caller wants to kill more arguments than there are pending
    // quantifiers, the extra `Pi`s have to be peeled off the body.
    let (mut tel, mut body) = (tt.tel.clone(), tt.ty);
    if tel.len() < kills.len() {
        let extra = kills.len() - tel.len();
        let (more, rest) = crate::telescope::tele_view_up_to(&mut tc.st.terms, extra, body);
        tel.entries.extend(more.entries);
        body = rest;
    }

    let n = tel.len();
    let mut padded: Vec<bool> = kills.to_vec();
    padded.resize(n, false);

    let (kills2, a2) = killed_type(tc, &tel, &padded, body)?;
    if !kills2.iter().any(|(_, b)| *b) {
        return Ok(PruneResult::PrunedNothing);
    }
    let tel_for_ctx = tel.clone();
    tc.add_context_tele(&tel_for_ctx, |tc| perform_kill(tc, &kills2, m, a2))?;

    // Successful only if at least the prescribed kills were carried out.
    let all = kills
        .iter()
        .zip(kills2.iter())
        .all(|(k, (_, k2))| !*k || *k2);
    Ok(if all {
        PruneResult::PrunedEverything
    } else {
        PruneResult::PrunedSomething
    })
}

/// `killedType`: which of the prescribed kills can actually be carried out
/// without leaving an unbound variable, and the pruned type.
fn killed_type(
    tc: &mut Tc<'_>,
    tel: &Telescope,
    kills: &[bool],
    b: Type,
) -> TCM<(Vec<(crate::syntax_internal::ArgInfoId, bool)>, Type)> {
    let n = tel.len();
    // Entry `j` of the telescope is de Bruijn index `n - 1 - j` relative to
    // the body.
    let mut tokill = VarSet::new();
    for (j, k) in kills.iter().enumerate().take(n) {
        if *k {
            tokill.insert(n - 1 - j);
        }
    }
    let (tokill, b) = really_not_free_in(tc, tokill, b)?;
    // Walk the telescope right to left, building the pruned type.
    let doms: Vec<(agda_utils::Symbol, DomId)> = tel
        .entries
        .iter()
        .map(|e| (e.name, e.dom))
        .rev()
        .collect();
    let (killed, b) = go(tc, &doms, tokill, b)?;
    let out = tel
        .entries
        .iter()
        .enumerate()
        .map(|(j, e)| {
            let info = tc.st.terms.dom(e.dom).info;
            (info, killed.member(n - 1 - j))
        })
        .collect();
    return Ok((out, b));

    fn go(
        tc: &mut Tc<'_>,
        doms: &[(agda_utils::Symbol, DomId)],
        xs: VarSet,
        b: Type,
    ) -> TCM<(VarSet, Type)> {
        let Some(((name, dom), rest)) = doms.split_first() else {
            // Everything left must already have been dropped.
            return Ok((xs, b));
        };
        if xs.member(0) {
            // `x ∈ xs` and we know `x ∉ FV(B)`, so drop it.
            let ys = xs.strengthen(1);
            let rho = crate::substitute::strengthen_s(
                &mut tc.st.terms,
                1,
                crate::syntax_internal::SubstId::ID,
            );
            let b2 =
                crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, b);
            let (ys, b3) = go(tc, rest, ys, b2)?;
            let mut out = ys.weaken(1);
            out.insert(0);
            Ok((out, b3))
        } else {
            let xs2 = xs.strengthen(1);
            let a = tc.st.terms.dom(*dom).as_type();
            let (ys, a2) = really_not_free_in(tc, xs2, a)?;
            let d = *tc.st.terms.dom(*dom);
            let dom2 = tc.st.terms.alloc_dom(
                Tier::Scratch,
                Dom {
                    sort: Some(a2.sort),
                    value: a2.term,
                    ..d
                },
            );
            let cod = Abs {
                name: *name,
                kind: if crate::free::is_binder_used(
                    &tc.st.terms,
                    &Abs {
                        name: *name,
                        kind: AbsKind::Abs,
                        body: b,
                    },
                ) {
                    AbsKind::Abs
                } else {
                    AbsKind::NoAbs
                },
                body: b,
            };
            let pi_term = tc.st.terms.pi(Tier::Scratch, dom2, cod);
            let pi_sort = tc.st.terms.pi_sort(
                Tier::Scratch,
                dom2,
                a2.sort,
                Abs {
                    name: *name,
                    kind: AbsKind::Abs,
                    body: b.sort,
                },
            );
            let b2 = Type {
                sort: pi_sort,
                term: pi_term,
            };
            let (zs, b3) = go(tc, rest, ys, b2)?;
            Ok((zs.weaken(1), b3))
        }
    }
}

/// `reallyNotFreeIn`.
///
/// # What is deferred
///
/// Upstream, when a variable of `xs` occurs only *non-rigidly*, calls
/// `forceNotFree` (`Free/Reduce.hs`) to reduce the offending occurrences away.
/// That module is not in this wave, so this keeps only the variables that do
/// not occur at all — strictly fewer kills than upstream, never more.  The
/// Mikan property that matters is still held: nothing here re-traverses the
/// telescope, so there is no quadratic behaviour to avoid.
fn really_not_free_in(tc: &mut Tc<'_>, xs: VarSet, a: Type) -> TCM<(VarSet, Type)> {
    if xs.is_empty() {
        return Ok((xs, a));
    }
    let fvs = crate::free::free_var_map(&tc.st.terms, &a);
    let anywhere = crate::free::all_vars(&fvs);
    Ok((xs.difference(&anywhere), a))
}

/// `performKill`: solve the old meta with a fresh, smaller one.
///
/// This is why pruning interacts with §3.2's instantiation chains: the old
/// meta is *solved* (with `MetaV m' vars`), not edited.
fn perform_kill(
    tc: &mut Tc<'_>,
    kills: &[(crate::syntax_internal::ArgInfoId, bool)],
    m: MetaId,
    a: Type,
) -> TCM<()> {
    if tc.st.meta(m).frozen == Frozen::Frozen {
        return impossible();
    }
    let n = kills.len();
    // Keep the new meta's type in `(Telescope, Type)` form: the kept arguments
    // are exactly the pending quantifiers, so this is Mikan's meta-type
    // representation preserved across a prune rather than re-flattened into an
    // iterated `Pi` that the next `killArgs` would have to take apart again.
    let kept = kills.iter().filter(|(_, k)| !*k).count();
    let (tel, body) = crate::telescope::tele_view_up_to(&mut tc.st.terms, kept, a);
    let tt = Teletype { tel, ty: body };
    let judgement = match &tc.st.meta(m).judgement {
        Judgement::HasType { cmp, .. } => Judgement::HasType {
            cmp: *cmp,
            ty: tt,
        },
        Judgement::IsSort { .. } => Judgement::IsSort { ty: tt },
    };
    let kind = tc.st.meta(m).kind;
    let m2 = crate::meta_vars::new_meta_with(
        tc,
        judgement,
        kind,
        crate::monad::base::MetaInstantiation::OpenMeta(kind),
    )?;
    // The arguments of the new meta, in left-to-right order: entry `j` is de
    // Bruijn index `n - 1 - j`.
    let vars: Vec<Elim> = kills
        .iter()
        .enumerate()
        .filter(|(_, (_, k))| !*k)
        .map(|(j, (info, _))| {
            let v = tc.st.terms.var(Tier::Scratch, (n - 1 - j) as u32, &[]);
            Elim::Apply(*info, v)
        })
        .collect();
    let u = tc.st.terms.meta_v(Tier::Scratch, m2, &vars);
    let tel: Vec<Arg<agda_utils::Symbol>> = kills
        .iter()
        .map(|(info, _)| {
            Arg::new(tc.st.terms.arg_info(*info).clone(), agda_utils::intern("v"))
        })
        .collect();
    crate::meta_vars::assign_term(tc, m, &tel, u)
}

