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
//!   depth is the depth of a *normal form* — exactly the case that
//!   must not be a Rust recursion.  The walk is an explicit stack over
//!   terms, sorts, levels and domains.
//! * **It returns its input unchanged on success.**  Upstream rewrites for two
//!   reasons: to re-wrap irrelevant subterms in `DontCare`, and to replace a
//!   forbidden variable of singleton type by its unique inhabitant.  The first
//!   is a no-op on the way out (the wrapper is already there); the second is
//!   recorded during the walk ([`Occ::singletons`]) and applied afterwards as
//!   one substitution, the identity when nothing was recorded.  Returning
//!   the input **preserves sharing exactly** — a rewriting traversal rebuilds
//!   every node on every path and is precisely the hazard the pretty-printer
//!   port was OOM-killed by.
//!
//!   Under `YesUnfold` the check succeeds on the *reduct*, so
//!   [`occurs_check`] hands back the normal form on that pass (upstream's
//!   rebuilt term reduces every node it visits).  Returning the unreduced
//!   term left a variable that reduction erases in the solution, and
//!   `assign`'s `fvs ⊆ boundVars` test then parked a solvable constraint
//!   (`Cubical.Foundations.Prelude`'s `JDep`).
//!
//! ## The two Rust-specific wins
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
//! Upstream's `instantiateFull` here makes type-checking time quadratic for
//! long telescopes: it re-traverses the whole prefix of the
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
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Unfold {
    NoUnfold,
    YesUnfold,
}

/// The `FlexRig` of the current position, with no meta set attached.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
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
    /// `occLocalModalities`: the modalities of the `locals` binders stepped
    /// under, innermost first, as a node of [`Occ::lmods`] (0 is the empty
    /// list).  `underBinder mod` pushes; `variableCheck` reads.
    lmods: u32,
}

/// [`OccCtx`] minus its modality: the key of [`Occ::ctx_ids`].
type CtxKey = (Unfold, Rig, u32, bool, u32);

impl OccCtx {
    fn key(&self) -> CtxKey {
        (self.unfold, self.rig, self.locals, self.vars_ok, self.lmods)
    }
    fn same(&self, other: &OccCtx) -> bool {
        self.unfold == other.unfold
            && self.rig == other.rig
            && self.locals == other.locals
            && self.vars_ok == other.vars_ok
            && self.lmods == other.lmods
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

/// The visited-set key of an item: exact, not a hash.
///
/// This used to be a `u64` packed by shifting and xor-ing the ids together.
/// That is a *hash*, and the visited set treated it as an identity: the
/// `IApply` arm xor-ed three 32-bit ids at overlapping offsets, and the
/// `Apply` arm shifted large `ArgInfo` ids off the top, so two different
/// items could share a key and the second would be skipped as "already
/// checked" without ever being looked at -- a missed forbidden variable, or
/// a missed occurrence of the meta itself.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Key {
    T(u32),
    S(u32),
    L(u32),
    D(u32),
    Apply(u32, u32),
    Proj(u32),
    IApply(u32, u32, u32),
}

fn item_key(i: Item) -> Key {
    match i {
        Item::T(t) => Key::T(t.raw()),
        Item::S(s) => Key::S(s.raw()),
        Item::L(l) => Key::L(l.raw()),
        Item::D(d) => Key::D(d.0),
        Item::E(Elim::Apply(i, t)) => Key::Apply(i.0, t.raw()),
        Item::E(Elim::Proj(_, q)) => Key::Proj(q.0),
        Item::E(Elim::IApply(x, y, r)) => Key::IApply(x.raw(), y.raw(), r.raw()),
    }
}

/// The machine: a context arena, a job stack and a visited set.
struct Occ<'v> {
    meta: MetaId,
    xs: &'v crate::free::VarMap,
    ctxs: Vec<OccCtx>,
    /// An index of [`Occ::ctxs`] by every field but the modality, so that
    /// [`Occ::intern`] compares modalities only among the few contexts that
    /// agree on the rest.  A linear search of `ctxs` made each intern O(n)
    /// in the contexts seen so far, and an occurs check over a large term
    /// quadratic (cubical `ZCohomology.Groups.Torus`).
    ctx_ids: rustc_hash::FxHashMap<CtxKey, smallvec::SmallVec<[u32; 2]>>,
    /// `YesUnfold` only: the unblocked `reduceB` of each handle the walk has
    /// reduced, with its `Underapplied` flag.  The visited set is keyed by
    /// context as well, so a subterm met under several contexts was reduced
    /// once per context; the reduct does not depend on it (the walk does not
    /// extend the type-checking context under binders, and a later meta
    /// solution cannot change an unblocked head, which is why blocked
    /// results are not kept).  [`occurs_check`] seeds its normal form with
    /// these reducts.
    whnfs: rustc_hash::FxHashMap<u32, (TermId, bool)>,
    jobs: Vec<(Item, u32)>,
    seen: FxHashSet<(Key, u32)>,
    /// Every entry this machine added to `seen`, so that a sub-check that
    /// fails can take its entries back out again; see [`meta_args`].
    seen_log: Vec<(Key, u32)>,
    /// Definitions already checked for an occurrence of `meta`.
    checked_defs: FxHashSet<QNameId>,
    /// Blockers met on the way; combined into the failure if there is one.
    /// This replaces upstream's per-node `addOrUnblocker`.
    pending: Blocker,
    /// Offending variables of singleton type, as *ambient* de Bruijn indices
    /// (relative to the context the check runs in), with their unique
    /// inhabitant in that context.  Upstream's `Var` case rewrites such an
    /// occurrence to `sv `applyE` es` on the spot (`Occurs.hs:520-540`);
    /// this machine does not rewrite (see the module header), so
    /// [`occurs_check`] substitutes them into the term afterwards.
    singletons: Vec<(u32, TermId)>,
    /// A projection-like application was reduced away on the walk
    /// (`reduceProjectionLike`, `Occurs.hs:504`): the solution is rebuilt.
    pl_reduced: bool,
    /// The cons cells of every `occLocalModalities` list in [`OccCtx::lmods`]:
    /// `(binder modality, tail)`.  Node 0 is the empty list.
    lmods: Vec<(Modality, u32)>,
    /// Hash-consing of [`Occ::lmods`], so that equal lists are equal nodes
    /// and [`Occ::intern`] still finds a context it has seen.
    lmod_ids: std::collections::BTreeMap<(u32, Modality), u32>,
}

impl Occ<'_> {
    /// `underBinder mod` (`Occurs.hs:421-423`): one more local, whose
    /// modality is `md`.  `occModality` is untouched.
    fn under_binder(&mut self, c: &OccCtx, md: Modality) -> OccCtx {
        let key = (c.lmods, md);
        let node = match self.lmod_ids.get(&key) {
            Some(n) => *n,
            None => {
                self.lmods.push((key.1.clone(), key.0));
                let n = (self.lmods.len() - 1) as u32;
                self.lmod_ids.insert(key, n);
                n
            }
        };
        OccCtx {
            locals: c.locals + 1,
            lmods: node,
            ..c.clone()
        }
    }
    /// `indexWithDefault __IMPOSSIBLE__ localMods i`.
    fn local_modality(&self, c: &OccCtx, i: u32) -> Option<&Modality> {
        let mut n = c.lmods;
        for _ in 0..i {
            if n == 0 {
                return None;
            }
            n = self.lmods[n as usize].1;
        }
        (n != 0).then(|| &self.lmods[n as usize].0)
    }
    fn intern(&mut self, c: OccCtx) -> u32 {
        let key = c.key();
        if let Some(is) = self.ctx_ids.get(&key) {
            if let Some(&i) = is.iter().find(|&&i| self.ctxs[i as usize].same(&c)) {
                return i;
            }
        }
        self.ctxs.push(c);
        let i = (self.ctxs.len() - 1) as u32;
        self.ctx_ids.entry(key).or_default().push(i);
        i
    }
    fn ctx(&self, i: u32) -> OccCtx {
        self.ctxs[i as usize].clone()
    }
    fn push(&mut self, it: Item, c: u32) {
        self.jobs.push((it, c));
    }
    /// Schedule a spine so that it is *visited* left to right.
    ///
    /// `jobs` is a stack, so items are pushed in reverse.  Upstream's
    /// `occurs` is a `traverse`, left to right, and the order is observable:
    /// pruning commits as it goes, so `_▻_ (_Γ x) (_σ x)` with
    /// `_σ : (x : U) → Env (_Γ x) → U` can prune `x` from `_σ` only after
    /// `_Γ` has been pruned (`Succeed/Issue383b`), and the first failure
    /// decides between a hard error and a pattern violation.
    fn push_spine(&mut self, es: &[Elim], c: u32) {
        for e in es.iter().rev() {
            self.jobs.push((Item::E(*e), c));
        }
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
        // Upstream's traversal returns the term it rebuilt, and every node
        // of it went through `reduceProjectionLike` (`Occurs.hs:504`): a
        // solution `F ⟅ c ⟆` for a projection-like `_⟅_⟆ = F-ob` is stored
        // as `F .F-ob c`.  The walk here does not rebuild, so the reduction
        // is redone over the term, only when the walk met one.
        Ok((sg, pl, _)) => {
            let v = if pl {
                crate::meta_vars::instantiate_full::reduce_projection_like_full(tc, v)?
            } else {
                v
            };
            Ok(replace_singletons(tc, &sg, v))
        }
        Err(TCErr::PatternErr(b)) if !irrelevant_meta => {
            if std::env::var_os("RAGDA_ASSIGN_DEBUG").is_some() {
                eprintln!("occurs: {m:?} NoUnfold pass failed ({b:?}); unfolding");
            }
            match run(tc, m, xs, v, Unfold::YesUnfold, modality) {
                // Upstream's `YesUnfold` traversal returns the term it
                // rebuilt, every node reduced on the way (`unfoldB` at each
                // `occurs`), and `assign` reads `freeVarSet` off *that*
                // (`MetaVars.hs:1071`).  The walk here does not rebuild, so the
                // reduct is recomputed: a variable the reduction erases
                // (`B (refl {x = a} @ i)` is `B a`) must not survive into the
                // solution or the free-variable test.  Only on this pass: the
                // `NoUnfold` traversal rebuilds nothing but instantiations.
                //
                // `normalise` leaves a `Sort` node as it is; upstream's
                // `Sort s -> Sort <$> occurs_ s` opens with `unfold s`, i.e.
                // `reduce`.  A type meta solved by `Set (piSort …)` needs it:
                // the unreduced `piSort` still mentions the Pi's own domain
                // variable (`Prelude`'s `J2`, `ΠQ : … → _`).
                //
                // The normal form starts from the reducts the walk has just
                // computed ([`Occ::whnfs`]): the same `whnf`, hence the same
                // term, without reducing every node a second time.
                Ok((sg, _, whnfs)) => {
                    let seed: rustc_hash::FxHashMap<u32, TermId> =
                        whnfs.into_iter().map(|(k, (r, _))| (k, r)).collect();
                    let n = crate::reduce::normalise_seeded(tc, v, seed)?;
                    let n = replace_singletons(tc, &sg, n);
                    match tc.st.terms.view(n) {
                        Term::Sort(s) => {
                            let s = *crate::conversion::sorts::reduce_sort(tc, s)?.value();
                            Ok(tc.st.terms.sort_term(Tier::Scratch, s))
                        }
                        _ => Ok(n),
                    }
                }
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
) -> TCM<(Vec<(u32, TermId)>, bool, rustc_hash::FxHashMap<u32, (TermId, bool)>)> {
    let root = OccCtx {
        unfold,
        rig: Rig::StronglyRigid,
        locals: 0,
        modality,
        vars_ok: false,
        lmods: 0,
    };
    let root_key = root.key();
    let mut o = Occ {
        meta: m,
        xs,
        ctxs: vec![root],
        ctx_ids: std::iter::once((root_key, smallvec::smallvec![0])).collect(),
        whnfs: rustc_hash::FxHashMap::default(),
        jobs: vec![(Item::T(v), 0)],
        seen: FxHashSet::default(),
        seen_log: Vec::new(),
        checked_defs: FxHashSet::default(),
        lmods: vec![(agda_syntax::common::unit_modality(), 0)],
        lmod_ids: std::collections::BTreeMap::new(),
        pending: Blocker::never(),
        singletons: Vec::new(),
        pl_reduced: false,
    };
    match drive(tc, &mut o) {
        Ok(()) => Ok((o.singletons, o.pl_reduced, o.whnfs)),
        // `never` is `either`'s unit, so this is "add whatever we learned".
        Err(TCErr::PatternErr(b)) => Err(TCErr::PatternErr(b.either(o.pending))),
        Err(e) => Err(e),
    }
}

/// The rewriting half of upstream's `Var` case that [`step_term`] defers:
/// every ambient variable `j` recorded in `sg` is replaced by its singleton
/// inhabitant, by `[x0, …, x(j-1), sv, …] ++# raiseS (max+1)`.  The
/// identity when nothing was recorded.
fn replace_singletons(tc: &mut Tc<'_>, sg: &[(u32, TermId)], v: TermId) -> TermId {
    let Some(max) = sg.iter().map(|(j, _)| *j).max() else {
        return v;
    };
    let mut us: Vec<TermId> =
        (0..=max).map(|k| tc.st.terms.var(Tier::Scratch, k, &[])).collect();
    for &(j, sv) in sg {
        us[j as usize] = sv;
    }
    let mut rho = crate::substitute::raise_s(&mut tc.st.terms, max + 1);
    for u in us.into_iter().rev() {
        rho = crate::substitute::cons_s(&mut tc.st.terms, u, rho);
    }
    crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, v)
}

fn drive(tc: &mut Tc<'_>, o: &mut Occ<'_>) -> TCM<()> {
    while let Some((it, ci)) = o.jobs.pop() {
        let key = (item_key(it), ci);
        if !o.seen.insert(key) {
            continue;
        }
        o.seen_log.push(key);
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
        // Pushed in reverse so that `x`, `y`, `r` are *visited* in that order;
        // see [`Occ::push_spine`].
        Item::E(Elim::IApply(x, y, r)) => {
            o.push(Item::T(r), ci);
            o.push(Item::T(y), ci);
            o.push(Item::T(x), ci);
            Ok(())
        }
        // `El <$> occurs_ s <*> occurs v`: the sort is visited first.
        Item::D(d) => {
            let dom: Dom = *tc.st.terms.dom(d);
            o.push(Item::T(dom.value), ci);
            if let Some(s) = dom.sort {
                o.push(Item::S(s), ci);
            }
            Ok(())
        }
        Item::L(l) => {
            for p in tc.st.terms.level_plus(l).to_vec().into_iter().rev() {
                o.push(Item::T(p.atom), ci);
            }
            Ok(())
        }
        Item::S(s) => step_sort(tc, o, s, ci, &c),
        Item::T(t) => step_term(tc, o, t, ci, &c),
    }
}

/// `unfoldB`.
/// The third component is `NotBlocked{blockingStatus = Underapplied} <- vb`.
fn unfold_b(
    tc: &mut Tc<'_>,
    whnfs: &mut rustc_hash::FxHashMap<u32, (TermId, bool)>,
    c: &OccCtx,
    t: TermId,
) -> TCM<(TermId, Blocker, bool)> {
    if c.unfold == Unfold::YesUnfold && !agda_syntax::common::is_irrelevant(&c.modality) {
        // See [`Occ::whnfs`].
        if let Some(&(v, underapplied)) = whnfs.get(&t.raw()) {
            return Ok((v, Blocker::never(), underapplied));
        }
        let r = unfold_b_whnf(tc, t)?;
        if r.1.is_never() {
            whnfs.insert(t.raw(), (r.0, r.2));
        }
        Ok(r)
    } else {
        Ok((crate::reduce::instantiate(tc, t)?, Blocker::never(), false))
    }
}

/// [`unfold_b`]'s `YesUnfold` arm: `reduceB`.
fn unfold_b_whnf(tc: &mut Tc<'_>, t: TermId) -> TCM<(TermId, Blocker, bool)> {
    {
        let b = crate::reduce::whnf(tc, t)?;
        let (v, blocker) = (*b.value(), b.blocker());
        let underapplied = matches!(
            b,
            crate::syntax_internal::Blocked::NotBlocked(crate::syntax_internal::NotBlocked::Underapplied, _)
        );
        // `reduceB` of a `Level` is not inert upstream (`Reduce.hs:633`, `:514`,
        // `Level l -> fmap levelTm <$> reduceB' l` under `LevelReductions`):
        //
        // ```haskell
        // reduceB' (Max m as) = fmap (levelMax m) . blockAny <$> traverse reduceB' as
        // ```
        //
        // so `_x ⊔ _y` is blocked on *any* of `_x`, `_y` (`blockAny`,
        // `Reduce.hs:143`), whereas this port's `whnf` leaves a level as an
        // inert head.  `flexIfBlocked` then records that blocker, and it is
        // what keeps `_x := _x ⊔ _y` (an occurs failure) awake on `_y`.
        // Without it the blocker was whichever metas the walk happened to
        // visit before reaching `_x`, so the left-to-right order lost `_y`
        // and `_y := _x` never re-woke the constraint (the merged
        // `AccLevelSimplifyGen`, `AccLevelOccursBlockAny`).
        if blocker.is_never() {
            if let Term::Level(l) = tc.st.terms.view(v) {
                let mut bs: Vec<Blocker> = Vec::new();
                for p in tc.st.terms.level_plus(l).to_vec() {
                    if let crate::syntax_internal::Blocked::Blocked(b, _) =
                        crate::reduce::whnf(tc, p.atom)?
                    {
                        bs.push(b);
                    }
                }
                return Ok((v, Blocker::any(bs), false));
            }
        }
        Ok((v, blocker, underapplied))
    }
}

fn step_term(
    tc: &mut Tc<'_>,
    o: &mut Occ<'_>,
    t0: TermId,
    _ci: u32,
    c: &OccCtx,
) -> TCM<()> {
    let (t, blocker, underapplied) = unfold_b(tc, &mut o.whnfs, c, t0)?;
    // `v <- reduceProjectionLike $ ignoreBlocking vb` (`Occurs.hs:504`), on
    // both passes: the walk goes on in the reduct, and so does the
    // solution (see [`occurs_check`]).
    let t = match crate::projection_like::reduce_projection_like_step(tc, t)? {
        Some(r) => {
            o.pl_reduced = true;
            r
        }
        None => t,
    };
    let is_meta = matches!(tc.st.terms.view(t), Term::MetaV(..));

    // `flexIfBlocked` (`Occurs.hs:442-452`):
    //
    // ```haskell
    // | MetaV{} <- ignoreBlocking vb -> ret $ addOrUnblocker block act
    // | block /= neverUnblock -> ret $ flexibly $ addOrUnblocker block act
    // -- Re #3594, do not fail hard when Underapplied:
    // -- the occurrence could be computed away after eta expansion.
    // | NotBlocked{blockingStatus = Underapplied} <- vb -> ret $ flexibly act
    // | otherwise -> ret act
    // ```
    //
    // A blocked term becomes flexible (except a bare meta, which must stay
    // rigid so that pruning fires), and we remember what blocked it.  An
    // *underapplied* one -- a copattern-defined `emb x y ?m .snd .fst` still
    // waiting for the argument its clauses match on -- is flexible too.
    // Without that last branch the meta argument of such a head was
    // weakly rigid, so `metaCheck` promoted it and the walk went on into the
    // rest of the (unfolding) term, where upstream aborts at once with
    // "occurrence is flexible" (cubical
    // `Data.IterativeSets.UnorderedPair.Base`: the walk unfolded the
    // embedding proofs until it ran out of memory).
    let mut c = c.clone();
    if !blocker.is_never() {
        o.pending = o.pending.clone().either(blocker);
        if !is_meta {
            c.rig = Rig::Flexible;
        }
    } else if underapplied && !is_meta {
        c.rig = Rig::Flexible;
    }
    // The `loose` win: a subterm whose free-variable bound is at or below the
    // binder depth cannot mention any ambient variable.
    if !c.vars_ok && tc.st.terms.loose(t) <= c.locals {
        c.vars_ok = true;
    }
    let ci = o.intern(c.clone());

    match tc.st.terms.view(t) {
        Term::Var(i, _) => {
            if !variable_check(o, &c, i) {
                // ```haskell
                // -- if the offending variable is of singleton type,
                // -- eta-expand it away
                // t <-  typeOfBV i
                // isST <- typeLevelReductions $ isSingletonType t
                // case isST of
                //   Nothing -> … patternViolation' / abort MetaCannotDependOn
                //   (Just sv) -> return $ sv `applyE` es
                // ```
                // (`MetaVars/Occurs.hs:520-540`.)  As upstream, the spine
                // `es` is not checked after the replacement; `assign`'s
                // free-variable test still sees whatever it mentions.
                //
                // A *bound* variable fails only on its binder's modality.
                // `allowedVars` holds it (`i < n`), so upstream ends in the
                // soft `patternViolation' neverUnblock … "Disallowed var"`
                // unless `typeOfBV i` is a singleton.  That `typeOfBV` reads
                // the ambient context, which the walk has not extended under
                // its binders, so it is not this variable's type; the
                // singleton replacement is not taken here, and the outcome is
                // the pattern violation, the more cautious of the two.
                if i < c.locals {
                    return pattern_violation(Blocker::never());
                }
                let j = i - c.locals;
                if let Some(&(_, _)) = o.singletons.iter().find(|(k, _)| *k == j) {
                    return Ok(());
                }
                let Some(a) = crate::conversion::elims::type_of_bv_shifted(tc, j) else {
                    return impossible();
                };
                return match crate::meta_vars::singleton_inhabitant(tc, a)? {
                    Some(sv) => {
                        o.singletons.push((j, sv));
                        Ok(())
                    }
                    // "#4480: Only hard fail if the variable is not in
                    // scope. Wrong modality/relevance could potentially be
                    // salvaged by eta expansion": `ifM (($ i) <$>
                    // allowedVars) (patternViolation' neverUnblock …)
                    // (strongly $ abort neverUnblock $ MetaCannotDependOn …)`
                    // (`MetaVars/Occurs.hs:534-537`).
                    None if o.xs.lookup(j).is_some() => pattern_violation(Blocker::never()),
                    None => abort_var(tc, &c, o.meta, i),
                };
            }
            let weak = o.intern(OccCtx {
                rig: c.rig.weakly(),
                ..c.clone()
            });
            let es = tc.st.terms.spine(t).to_vec();
            o.push_spine(&es, weak);
            Ok(())
        }
        Term::Lam(info, f) => {
            // `Lam h f -> Lam h <$> occursInAbs (getModality h) f`, where
            // `underBinder mod` only *records* the binder's modality for the
            // bound variable (`occLocalModalities`) and leaves `occModality`
            // alone (`Occurs.hs:420-423`, `:738`).  The body of `λ .x → u` is
            // a relevant position: `unfoldB` must still reduce in it under
            // `YesUnfold`, and a forbidden variable in it is still a hard
            // `MetaCannotDependOn` when strongly rigid.  Composing the
            // binder's modality made the body of every `Partial` system
            // irrelevant, so `ua`'s `Glue` system kept an unreduced
            // `typ (a , _m x)` and the walk pruned `_m` where upstream's
            // reduct no longer mentions it (cubical `Structures.Function`).
            //
            // As for `Pi`: a `NoAbs` body is not under a binder.
            let under = match f.kind {
                AbsKind::Abs => {
                    let md = tc.st.terms.arg_info(info).modality.clone();
                    let u = o.under_binder(&c, md);
                    o.intern(u)
                }
                AbsKind::NoAbs => ci,
            };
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
            let inner = def_args_ctx(tc, o, &c, d, ci);
            let es = tc.st.terms.spine(t).to_vec();
            o.push_spine(&es, inner);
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
            o.push_spine(&es, inner);
            Ok(())
        }
        Term::Pi(d, b) => {
            // `occursInAbs (getModality a) b`: as for `Lam`, the domain's
            // modality is the bound variable's, not the codomain's position.
            //
            // A `NoAbs` codomain lives in the *outer* scope (`Abs`'s doc):
            // there is no binder to step under.  Counting one anyway read the
            // codomain's `@k` as `@(k-1)` of the outer context, so `X → Y`
            // (with `Y = @1`) was checked as mentioning `@0` and rejected as
            // "the metavariable cannot depend on the variable" -- the
            // `Σ (X → Y) P` in the `ua` of `Cubical.Foundations.Univalence`.
            let under = match b.kind {
                AbsKind::Abs => {
                    let md = tc.st.terms.arg_info(tc.st.terms.dom(d).info).modality.clone();
                    let u = o.under_binder(&c, md);
                    o.intern(u)
                }
                AbsKind::NoAbs => ci,
            };
            let body = b.body;
            // `Pi <$> occurs a <*> occursInAbs … b`, and `El <$> occurs_ s
            // <*> occurs v` under the binder: domain, then the codomain's
            // sort, then its term.  Pushed in reverse.
            o.push(Item::T(body.term), under);
            o.push(Item::S(body.sort), under);
            o.push(Item::D(d), ci);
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

/// `occDef`'s context for the arguments of `Def d` (`Occurs.hs:583-588`):
/// a data or record type constructor propagates strong occurrences, since
/// e.g. `x = List x` is unsolvable; any other definition's arguments are
/// `defArgs` -- flexible without unfolding, weakly rigid with.
fn def_args_ctx(tc: &Tc<'_>, o: &mut Occ<'_>, c: &OccCtx, d: QNameId, ci: u32) -> u32 {
    if is_data_or_record(tc, d) {
        return ci;
    }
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
        // Taken, not cloned: `o` is not read while `sub` runs, and all three
        // come back below whatever the outcome.
        ctxs: std::mem::take(&mut o.ctxs),
        ctx_ids: std::mem::take(&mut o.ctx_ids),
        whnfs: std::mem::take(&mut o.whnfs),
        lmods: std::mem::take(&mut o.lmods),
        lmod_ids: std::mem::take(&mut o.lmod_ids),
        // A stack: reversed so the arguments are visited left to right.
        jobs: es.iter().rev().map(|e| (Item::E(*e), flex)).collect(),
        seen: std::mem::take(&mut o.seen),
        seen_log: Vec::new(),
        checked_defs: std::mem::take(&mut o.checked_defs),
        pending: Blocker::never(),
        singletons: Vec::new(),
        pl_reduced: false,
    };
    let r = drive(tc, &mut sub);
    // The visited set means "checked and *cleared* in this context".  A
    // sub-check that failed cleared nothing: the item that failed, and every
    // item popped before its children were reached, would otherwise be
    // skipped when the same subterm turns up again -- in particular in the
    // restart after a successful prune below, which is upstream's
    // `occurs v'` on the re-instantiated meta (`Occurs.hs:576-577`) and must
    // see the whole term.  Missing that let an occurrence of the meta being
    // solved survive into its own solution.
    if r.is_err() {
        for k in sub.seen_log.drain(..) {
            sub.seen.remove(&k);
        }
    } else {
        o.seen_log.append(&mut sub.seen_log);
    }
    o.seen = std::mem::take(&mut sub.seen);
    // Context indices interned by the sub-check are keys in `seen`; keep the
    // arena they index, or a later `intern` would reuse an index for a
    // different context and alias two keys.
    o.ctxs = std::mem::take(&mut sub.ctxs);
    o.ctx_ids = std::mem::take(&mut sub.ctx_ids);
    o.whnfs = std::mem::take(&mut sub.whnfs);
    o.lmods = std::mem::take(&mut sub.lmods);
    o.lmod_ids = std::mem::take(&mut sub.lmod_ids);
    o.checked_defs = std::mem::take(&mut sub.checked_defs);
    o.pending = o.pending.clone().either(sub.pending);
    // Kept even when the sub-check failed: replacing a variable of singleton
    // type by its unique inhabitant is a definitional identity wherever it
    // is done.
    o.singletons.append(&mut sub.singletons);
    o.pl_reduced |= sub.pl_reduced;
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
        // Bound here: "check if they are usable in current modality",
        // `indexWithDefault __IMPOSSIBLE__ localMods i `moreUsableModality`
        // currentMod` (`Occurs.hs:441-446`).
        return match o.local_modality(c, i) {
            Some(md) => agda_syntax::common::more_usable_modality(md, &c.modality),
            // `__IMPOSSIBLE__`: refuse to allow it.
            None => false,
        };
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

/// `strongly $ abort neverUnblock $ MetaCannotDependOn …`
/// (`MetaVars/Occurs.hs:537`).
///
/// `abort` (`:384`) is hard when the position is strongly rigid and relevant
/// (the constraint is genuinely unsolvable) and a soft `PatternErr`
/// otherwise.  The call site wraps it in `strongly` (`:347`), which turns a
/// `WeaklyRigid` or `Unguarded` position into `StronglyRigid` and leaves
/// `Flexible` alone: an out-of-scope variable under a definition's arguments
/// is a hard error once the `YesUnfold` pass has made them weakly rigid
/// (`defArgs`).  Without `strongly` that case was postponed for ever, so a
/// macro's `catchTC` alternative never ran: `Cubical.Structures.Auto`'s
/// `tryConstant` on `λ X → Transp[ X ]` left `_A = Transp[ X ]` as an
/// unsolved constraint where agda moves on to `tryTransp`
/// (`Cubical.Structures.Queue`).
fn abort_var(tc: &Tc<'_>, c: &OccCtx, m: MetaId, i: u32) -> TCM<()> {
    if std::env::var_os("RAGDA_ASSIGN_DEBUG").is_some() {
        eprintln!("occurs: {m:?} cannot depend on var {i} (rig {:?}, unfold {:?})", c.rig, c.unfold);
    }
    // `strongly`: `WeaklyRigid -> StronglyRigid; Unguarded -> StronglyRigid;
    // ctx -> ctx`.
    let hard = !agda_syntax::common::is_irrelevant(&c.modality)
        && matches!(
            c.rig,
            Rig::StronglyRigid | Rig::WeaklyRigid | Rig::Unguarded
        );
    if hard {
        Err(TCErr::TypeError(Box::new(
            crate::monad::base::TypeErrorData {
                call: tc.env.call.clone(),
                range: tc.error_cold_range(),
                context: crate::monad::context::ContextId::EMPTY,
                checkpoint: tc.env.current_checkpoint,
                site: 0,
                kind: crate::monad::base::TypeError::MetaCannotDependOn(m, i),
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
    match tc.st.terms.view_sort(s) {
        Sort::Univ(_, l) => {
            o.push(Item::L(l), ci);
            Ok(())
        }
        // Visited `a`, `s1`, `s2` (resp. `a`, `b`) left to right: pushed in
        // reverse.
        //
        // Every component of a `PiSort`, `FunSort` and `UnivSort` is
        // *flexible* (`Occurs.hs:665-671`, `:684`): these sorts compute, so a
        // forbidden variable in them can vanish, and is never grounds for a
        // hard `MetaCannotDependOn` nor (from a flexible position) for
        // pruning.  Upstream visits `s1` before the domain.
        Sort::PiSort(d, s1, cod) => {
            let flex = o.intern(OccCtx {
                rig: Rig::Flexible,
                ..c.clone()
            });
            let fc = OccCtx {
                rig: Rig::Flexible,
                ..c.clone()
            };
            let under = match cod.kind {
                AbsKind::Abs => {
                    let md = tc.st.terms.arg_info(tc.st.terms.dom(d).info).modality.clone();
                    let u = o.under_binder(&fc, md);
                    o.intern(u)
                }
                AbsKind::NoAbs => flex,
            };
            o.push(Item::S(cod.body), under);
            o.push(Item::D(d), flex);
            o.push(Item::S(s1), flex);
            Ok(())
        }
        Sort::FunSort(a, b) => {
            let flex = o.intern(OccCtx {
                rig: Rig::Flexible,
                ..c.clone()
            });
            o.push(Item::S(b), flex);
            o.push(Item::S(a), flex);
            Ok(())
        }
        Sort::UnivSort(a) => {
            let flex = o.intern(OccCtx {
                rig: Rig::Flexible,
                ..c.clone()
            });
            o.push(Item::S(a), flex);
            Ok(())
        }
        Sort::MetaS(m2, _) => {
            meta_check(tc, o, c, m2)?;
            let es = tc.st.terms.view_sort_spine(s).to_vec();
            let flex = o.intern(OccCtx {
                rig: Rig::Flexible,
                ..c.clone()
            });
            meta_args(tc, o, c, m2, &es, flex)
        }
        // `DefS x es -> do Def x es <- occurs (Def x es)` (`Occurs.hs:687`):
        // exactly the term `Def` case, `metaOccurs` and `defArgs` included.
        Sort::DefS(d, _) => {
            definition_check(tc, o, c, d)?;
            meta_occurs_qname(tc, o, d)?;
            let inner = def_args_ctx(tc, o, c, d, ci);
            let es = tc.st.terms.view_sort_spine(s).to_vec();
            o.push_spine(&es, inner);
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
    // `isDataOrRecordType d`, i.e. `getConstInfo`: an `abstract` type hidden
    // here is an `AbstractDefn`, neither.
    tc.st
        .def_id(d)
        .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
        .is_some_and(|x| matches!(&x.the_def, Defn::Datatype(_) | Defn::Record(_)))
}

/// `metaCheck`: the meta we are solving must not occur, and a meta in an
/// unusable modality is promoted rather than rejected.
fn meta_check(tc: &mut Tc<'_>, o: &Occ<'_>, c: &OccCtx, m2: MetaId) -> TCM<()> {
    if m2 == o.meta {
        if std::env::var_os("RAGDA_ASSIGN_DEBUG").is_some() {
            eprintln!("occurs: {m2:?} occurs in its own solution");
        }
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
    if std::env::var_os("RAGDA_ASSIGN_DEBUG").is_some() {
        eprintln!("occurs: meta {m2:?} ({:?}) unusable at {:?}, rig {:?}", mmod.quantity, want.quantity, c.rig);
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
    // `whenM (pure (isFlexible cxt) `and2M` (not . optFirstOrder <$>
    // pragmaOptions)) $ fail "occurrence is flexible"` (`Occurs.hs:282`,
    // issue #6759): under `--lossy-unification` a flexible occurrence is
    // promoted too.
    if c.rig.is_flexible() && !tc.st.pragma_options().first_order {
        return fail(tc);
    }
    // `when (isUnguarded cxt) $ fail "occurrence is unguarded"`.
    if c.rig == Rig::Unguarded {
        return fail(tc);
    }
    // Promote the meta to the required modality.  Journaled, as every meta-store write is.
    tc.st.set_meta_modality(m2, want);
    // `etaExpandListeners m; wakeupConstraints m` (`Occurs.hs:293`).
    crate::meta_vars::eta_expand_listeners(tc, m2)?;
    crate::constraints::wakeup_constraints(tc, m2)
}

/// `defNeedsChecking d` (`Occurs.hs:144`): `d` is in the set
/// `initOccursCheck` starts from -- the names of the current mutual block,
/// or none under `DontRunMetaOccursCheck` -- and has not been tallied yet.
fn def_needs_checking(tc: &Tc<'_>, o: &Occ<'_>, d: QNameId) -> bool {
    // `initOccursCheck m mv`: `if miMetaOccursCheck (mvInfo mv) ==
    // DontRunMetaOccursCheck then return Set.empty` (`Occurs.hs:122-128`).
    if tc.env.cold.dont_check_def_occurrences
        || !tc.st.meta(o.meta).info.run_occurs_check
        || o.checked_defs.contains(&d)
    {
        return false;
    }
    match tc.env.cold.mutual_block {
        Some(mb) => tc.st.mutual_block(mb).contains(&d),
        None => false,
    }
}

/// `metaOccurs m d` for `instance Occurs QName` (`Occurs.hs:609-628`): when
/// `d` needs checking, tally it and look for `m` in its definition --
/// a function's clause bodies (`metaOccurs m Function{funClauses}`), nothing
/// else (`Datatype`/`Record` defer to their constructors, whose
/// `metaOccurs` is `return ()`).  The bodies are walked by `instance Occurs
/// Term`'s `metaOccurs` (`:592-604`): every node instantiated first, a
/// `Def` recursing into its definition when that needs checking too, an
/// occurrence of `m` a `patternViolation' neverUnblock`, and any other meta
/// `addOrUnblocker (unblockOnMeta m')` around its arguments.
///
/// The definition's *type* is not looked at: upstream does not.  Reading it
/// too made a where-function whose inferred type mentions the meta (1lab
/// `Σ-assoc`'s `fib`, solved by `fib .fst`) an occurs failure blocked on the
/// meta itself, i.e. a constraint that never woke.
fn meta_occurs_qname(tc: &mut Tc<'_>, o: &mut Occ<'_>, d: QNameId) -> TCM<()> {
    let mut defs: Vec<QNameId> = vec![d];
    let mut blockers: Vec<Blocker> = Vec::new();
    while let Some(d) = defs.pop() {
        if !def_needs_checking(tc, o, d) {
            continue;
        }
        // `tallyDef d`.
        o.checked_defs.insert(d);
        let bodies: Vec<TermId> = match tc.st.def_id(d).and_then(|i| tc.st.definition(i)) {
            Some(def) => match &def.the_def {
                Defn::Function(fd) => fd.clauses.iter().filter_map(|cl| cl.body).collect(),
                _ => Vec::new(),
            },
            None => Vec::new(),
        };
        for b in bodies {
            if let Err(e) = meta_occurs_term(tc, o, b, &mut defs, &mut blockers) {
                return Err(match e {
                    TCErr::PatternErr(b0) => {
                        TCErr::PatternErr(blockers.into_iter().fold(b0, |acc, b| acc.either(b)))
                    }
                    e => e,
                });
            }
        }
    }
    Ok(())
}

/// The term walk of [`meta_occurs_qname`], iterative.  Definitions to look
/// into are pushed on `defs`; the metas met on the way go to `blockers`
/// (upstream's per-node `addOrUnblocker`, here as one union over the walk).
fn meta_occurs_term(
    tc: &mut Tc<'_>,
    o: &Occ<'_>,
    root: TermId,
    defs: &mut Vec<QNameId>,
    blockers: &mut Vec<Blocker>,
) -> TCM<()> {
    let mut stack: Vec<Item> = vec![Item::T(root)];
    let mut seen: FxHashSet<Key> = FxHashSet::default();
    while let Some(it) = stack.pop() {
        if !seen.insert(item_key(it)) {
            continue;
        }
        match it {
            Item::E(Elim::Apply(_, t)) => stack.push(Item::T(t)),
            Item::E(Elim::Proj(..)) => {}
            Item::E(Elim::IApply(x, y, r)) => {
                stack.push(Item::T(x));
                stack.push(Item::T(y));
                stack.push(Item::T(r));
            }
            Item::D(d) => {
                let dom: Dom = *tc.st.terms.dom(d);
                stack.push(Item::T(dom.value));
                if let Some(s) = dom.sort {
                    stack.push(Item::S(s));
                }
            }
            Item::L(l) => {
                for p in tc.st.terms.level_plus(l).to_vec() {
                    stack.push(Item::T(p.atom));
                }
            }
            Item::S(s) => {
                let s = crate::reduce::instantiate_sort(tc, s)?;
                match tc.st.terms.view_sort(s) {
                    Sort::Univ(_, l) => stack.push(Item::L(l)),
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
                    Sort::MetaS(m2, _) => {
                        if m2 == o.meta {
                            return pattern_violation(Blocker::never());
                        }
                        blockers.push(Blocker::UnblockOnMeta(m2));
                        for e in tc.st.terms.view_sort_spine(s).to_vec() {
                            stack.push(Item::E(e));
                        }
                    }
                    Sort::DefS(d, _) => {
                        defs.push(d);
                        for e in tc.st.terms.view_sort_spine(s).to_vec() {
                            stack.push(Item::E(e));
                        }
                    }
                    _ => {}
                }
            }
            Item::T(t) => {
                let t = crate::reduce::instantiate(tc, t)?;
                match tc.st.terms.view(t) {
                    Term::MetaV(m2, _) => {
                        if m2 == o.meta {
                            return pattern_violation(Blocker::never());
                        }
                        blockers.push(Blocker::UnblockOnMeta(m2));
                    }
                    Term::Def(d, _) => defs.push(d),
                    Term::Lam(_, b) => stack.push(Item::T(b.body)),
                    Term::Pi(d, cod) => {
                        stack.push(Item::D(d));
                        stack.push(Item::T(cod.body.term));
                        stack.push(Item::S(cod.body.sort));
                    }
                    Term::Sort(s) => stack.push(Item::S(s)),
                    Term::Level(l) => stack.push(Item::L(l)),
                    Term::DontCare(u) => stack.push(Item::T(u)),
                    Term::Var(..) | Term::Con(..) | Term::Lit(_) | Term::Dummy(..) => {}
                }
                for e in tc.st.terms.spine(t).to_vec() {
                    stack.push(Item::E(e));
                }
            }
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
    // `mapM (hasBadRigid xs) vs` is a pure query — weak-head reductions whose
    // only output is one `Bool` per argument — so the scratch its reductions
    // build is reclaimed before `killArgs`, which does allocate state (a new
    // meta).  On `Succeed/Issue8263` eleven calls built 5.6 million nodes
    // here.  The whnf cache only stores promoted (persistent) values.
    // A reduction may still extend long-lived state (a checkpoint, under a
    // binder): see `TCState::truncate_query_scratch`.
    let (mark, stamp) = tc.st.query_mark();
    let kills = prune_kills(tc, vs, allowed);
    tc.st.truncate_query_scratch(&mark, stamp);
    match kills? {
        Some(kills) => kill_args(tc, &kills, m2),
        None => Ok(PruneResult::PrunedNothing),
    }
}

/// The kill list of [`prune`]; `None` when some argument is matchable.
fn prune_kills(
    tc: &mut Tc<'_>,
    vs: &[TermId],
    allowed: &dyn Fn(usize) -> bool,
) -> TCM<Option<Vec<bool>>> {
    let mut kills = Vec::with_capacity(vs.len());
    for v in vs {
        match has_bad_rigid(tc, allowed, *v)? {
            // Agda issue 1147: a matchable argument means we cannot prune at
            // all, because the offending variables could be removed by
            // reduction for a suitable instantiation.
            None => return Ok(None),
            Some(b) => kills.push(b),
        }
    }
    Ok(Some(kills))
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
        return Ok(match tc.st.terms.view(u) {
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
    let Some(def) = tc.st.def_id(f).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i)) else {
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
                match tc.st.terms.view(u) {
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
                    Term::Lam(_, b) => jobs.push(J::T(b.body, if b.kind == AbsKind::Abs { depth + 1 } else { depth })),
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
                        jobs.push(J::T(b.body.term, if b.kind == AbsKind::Abs { depth + 1 } else { depth }));
                        jobs.push(J::S(b.body.sort, if b.kind == AbsKind::Abs { depth + 1 } else { depth }));
                    }
                    Term::Sort(s) => jobs.push(J::S(s, depth)),
                    Term::Level(l) => jobs.push(J::L(l, depth)),
                }
            }
            J::S(s, depth) => match tc.st.terms.view_sort(s) {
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
            // `mkPi ((name, a) <$ arg) b`, whose `mkAbs` is
            //
            // ```haskell
            // mkAbs x v | 0 `freeIn` v = Abs x v
            //           | otherwise    = NoAbs x (raise (-1) v)
            // ```
            //
            // — the `NoAbs` body is **strengthened**: a `NoAbs` body is not
            // under the binder (`free::Walker::abs` reads it at the outer
            // depth).  This used to keep `b` as it was, so every other free
            // variable of `b` was read one index too high, the invariant
            // `xs ∩ FV(B) = Ø` broke on the next step, and the strengthening
            // in the `x ∈ xs` arm panicked in `lookupS` (exit 134 on
            // `test/Succeed/Issue4005`).  Reading too high could also have
            // *killed* a variable the type still used.  (The same fix landed
            // independently on the main line; this is the merged comment.)
            let used = crate::free::is_binder_used(
                &mut tc.st.terms,
                &Abs {
                    name: *name,
                    kind: AbsKind::Abs,
                    body: b,
                },
            );
            let cod = if used {
                Abs {
                    name: *name,
                    kind: AbsKind::Abs,
                    body: b,
                }
            } else {
                let rho = crate::substitute::strengthen_s(
                    &mut tc.st.terms,
                    1,
                    crate::syntax_internal::SubstId::ID,
                );
                Abs {
                    name: *name,
                    kind: AbsKind::NoAbs,
                    body: crate::substitute::apply_subst_type(
                        &mut tc.st.terms,
                        Tier::Scratch,
                        rho,
                        b,
                    ),
                }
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

/// `reallyNotFreeIn` (`MetaVars/Occurs.hs:1083`):
///
/// ```haskell
/// reallyNotFreeIn xs a = do
///   let fvs      = freeVarMap a
///       anywhere = allVars fvs
///       rigid    = VarSet.union (stronglyRigidVars fvs) (unguardedVars fvs)
///       nonrigid = VarSet.difference anywhere rigid
///       hasNo    = VarSet.disjoint xs
///   if hasNo nonrigid
///     then return (VarSet.difference xs rigid, a)
///     else do
///       -- If there are non-rigid occurrences we need to reduce to see if
///       -- we can get rid of them (#3177).
///       (fvs, a) <- liftReduce $ forceNotFree (VarSet.difference xs rigid) a
///       let xs = nonFreeVars fvs
///       return (xs, a)
/// ```
///
/// The `forceNotFree` arm is what lets `_Y : (x y : A) → Phantom x` drop `x`
/// (`Phantom x` reduces to `A`), so `Succeed/Issue3177`'s `Z y z == rigid (Y x
/// y)` prunes `Y` and solves; without it the constraint stayed stuck.  It
/// only ever *removes* an occurrence by reduction, never invents one, so the
/// type it returns is the reduct of the input and any kill it allows is one
/// the reduct does not mention.
fn really_not_free_in(tc: &mut Tc<'_>, xs: VarSet, a: Type) -> TCM<(VarSet, Type)> {
    if xs.is_empty() {
        return Ok((xs, a));
    }
    let fvs = crate::free::free_var_map(&mut tc.st.terms, &a);
    let anywhere = crate::free::all_vars(&fvs);
    if xs.iter().all(|i| !anywhere.member(i)) {
        return Ok((xs, a));
    }
    // Upstream reads the meta's type through `instantiateFull` before
    // `killedType` ever sees it (`Occurs.hs:988`); this port skips that whole
    // pass (see the module header) and so must not let a
    // *solved* meta keep a variable alive.  `_B : (y : A) → _L (_P y)` with
    // `_P` just pruned to `λ _ → _P'` does not mention `y` at all, and
    // refusing to kill `y` there left `Succeed/Issue333`'s level constraint
    // stuck.  The instantiation is paid only when a variable we want to kill
    // is actually in the way.
    let a = super::instantiate_full::instantiate_full_type(tc, a)?;
    let fvs = crate::free::free_var_map(&mut tc.st.terms, &a);
    let anywhere = crate::free::all_vars(&fvs);
    let rigid = crate::free::strongly_rigid_vars(&fvs).union(&crate::free::unguarded_vars(&fvs));
    let nonrigid = anywhere.difference(&rigid);
    if xs.disjoint(&nonrigid) {
        // "No non-rigid occurrences.  We can't do anything about the rigid
        // occurrences so drop those and leave `a` untouched."
        return Ok((xs.difference(&rigid), a));
    }
    let (mxs, a) = crate::free::reduce::force_not_free_type(tc, &xs.difference(&rigid), a)?;
    // `nonFreeVars`: the variables `forceNotFree` reports `NotFree`.
    let keep = VarSet::from_list(mxs.iter().filter_map(|(x, f)| {
        matches!(f, crate::free::reduce::IsFree::NotFree).then_some(*x as usize)
    }));
    Ok((keep, a))
}

/// `performKill`: solve the old meta with a fresh, smaller one.
///
/// This is why pruning interacts with instantiation chains: the old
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
    // are exactly the pending quantifiers, so this is the `Teletype` meta-type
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
    // `m' <- newMeta Instantiable (mvInfo mv) (mvPriority mv)
    //          (composeP perm oldPerm) judg` (`Occurs.hs` `performKill`).
    //
    // # The old meta's `MetaInfo`, not the current context's
    //
    // This used to make the new meta in the *current* environment —
    // which here is `add_context_tele(tel)` on top of whatever context the
    // pruning was triggered from, so the pruned meta claimed a context its
    // telescope had nothing to do with.  Instance search reads a meta's
    // candidates from that context (`meta_type_in_context`), and once
    // `expandProjectedVars` started pruning inside the eta-expanded `Δ` an
    // instance-typed pruned meta no longer saw the instance variable it was
    // made for (`Succeed/Issue8621`, `[InstanceNoCandidate]`).
    //
    // `newMeta` makes an *ordinary* open meta (`Open`, not `OpenInstance`),
    // whatever the old one was: the old meta keeps its own `FindInstance`
    // constraint, and solving it solves the new meta through `m := m' vs`.
    let old = tc.st.meta(m).clone();
    let kind = match old.kind {
        crate::monad::base::MetaKind::Sort => crate::monad::base::MetaKind::Sort,
        _ => crate::monad::base::MetaKind::Normal,
    };
    let m2 = crate::meta_vars::new_meta_with_info(tc, m, old.info.clone(), old.priority, judgement, kind)?;
    // `composeP perm oldPerm`: the kept argument positions, read through the
    // old meta's own permutation if it has one.  Only `canGeneralize` reads
    // it (a pruned meta is never the identity, as upstream).
    let old_perm: Option<Box<[u32]>> = tc.st.meta_aux(old.aux).and_then(|a| a.permutation.clone());
    let kept: Vec<u32> = kills
        .iter()
        .enumerate()
        .filter(|(_, (_, k))| !*k)
        .map(|(j, _)| match &old_perm {
            Some(p) => p.get(j).copied().unwrap_or(j as u32),
            None => j as u32,
        })
        .collect();
    tc.st.set_meta_aux(
        m2,
        crate::monad::state::MetaAux {
            permutation: Some(kept.into_boxed_slice()),
            // `newMeta … (mvInfo mv)`: the old meta's `miNameSuggestion`.
            name_suggestion: tc.st.meta_aux(old.aux).and_then(|a| a.name_suggestion),
        },
    );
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

