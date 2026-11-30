//! Lazy substitution: the `Deferred` node, `defer`, `force`, `materialise`.
//!
//! Upstream's `applySubst` returns a thunk: `applySubstTerm`
//! (`TypeChecking/Substitute.hs:904-946`) builds the head and the spine
//! strictly and leaves each argument as `applySubst rho t`.  A `Deferred`
//! node is that thunk, in the scratch tier; [`Terms::force`] is `seq`.
//!
//! # Modes
//!
//! `RAGDA_SUBST` selects a [`SubstMode`] once per process.  The default is
//! [`SubstMode::Lazy`].  Under `RAGDA_SUBST=eager`, [`defer`] *is* [`apply_subst_term`] and no
//! `Deferred` node ever exists, so every reader behaves exactly as before the
//! mechanism existed.  The lazy modes are the twin inside one binary.

use super::{apply_elims, apply_subst_sort, apply_subst_level,
            drop_s, empty_s, identity_below, lift_s, raise_s, strengthen_s};
use crate::syntax_internal::arena::{loose_join, LOOSE_UNKNOWN};
use crate::syntax_internal::{
    Abs, AbsKind, Dom, DummyKind, Elim, NodeTag, Sort, SortId, Subst, SubstId, SubstLookup, Term,
    TermId, Terms, Tier, Type,
};
use rustc_hash::FxHashMap;

/// How substitution behaves; see the module documentation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SubstMode {
    /// `defer` substitutes eagerly; no `Deferred` node exists.
    Eager,
    /// `defer` builds `Deferred` nodes and composes a substitution applied
    /// to an unforced one.
    Lazy,
    /// As `Lazy`, but a substitution applied to an unforced deferred node
    /// forces it one layer instead of composing: upstream's own behaviour.
    LazyForce,
}

impl SubstMode {
    /// `RAGDA_SUBST=eager|lazy|lazy-force`, read once; anything else (and
    /// unset) is [`SubstMode::Lazy`], upstream's behaviour.
    pub fn from_env() -> SubstMode {
        static M: std::sync::OnceLock<SubstMode> = std::sync::OnceLock::new();
        *M.get_or_init(|| match std::env::var("RAGDA_SUBST").as_deref() {
            Ok("eager") => SubstMode::Eager,
            Ok("lazy-force") => SubstMode::LazyForce,
            _ => SubstMode::Lazy,
        })
    }

    #[inline]
    pub fn is_lazy(self) -> bool {
        self != SubstMode::Eager
    }
}

/// `RAGDA_LAZY_STATS=1` with `--features agda-tc/subst-stats`: counts of
/// the lazy machinery's work, printed by [`stats::print`] at exit.  Without
/// the feature the counters are not touched.
pub mod stats {
    #[cfg_attr(not(feature = "subst-stats"), allow(unused_imports))]
    use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
    pub static DEFERRED: AtomicU64 = AtomicU64::new(0);
    pub static FORCES: AtomicU64 = AtomicU64::new(0);
    pub static FORCE_DEEP_CALLS: AtomicU64 = AtomicU64::new(0);
    pub static FORCE_DEEP_VISITS: AtomicU64 = AtomicU64::new(0);
    pub static MATERIALISE_CALLS: AtomicU64 = AtomicU64::new(0);
    pub static MATERIALISE_SUBSTS: AtomicU64 = AtomicU64::new(0);
    pub static MATERIALISE_REBUILDS: AtomicU64 = AtomicU64::new(0);
    /// Counts only under `--features agda-tc/subst-stats`: an atomic add on
    /// every defer and force is measurable.
    #[inline(always)]
    pub fn bump(c: &AtomicU64) {
        #[cfg(feature = "subst-stats")]
        c.fetch_add(1, Relaxed);
        #[cfg(not(feature = "subst-stats"))]
        let _ = c;
    }
    pub fn print() {
        if std::env::var_os("RAGDA_LAZY_STATS").is_none() {
            return;
        }
        let g = |c: &AtomicU64| c.load(Relaxed);
        eprintln!(
            "[lazy-stats] deferred={} forces={} force_deep_calls={} force_deep_visits={} \
             materialise_calls={} materialise_substs={} materialise_rebuilds={}",
            g(&DEFERRED), g(&FORCES), g(&FORCE_DEEP_CALLS), g(&FORCE_DEEP_VISITS),
            g(&MATERIALISE_CALLS), g(&MATERIALISE_SUBSTS), g(&MATERIALISE_REBUILDS)
        );
    }
}

/* -------------------------------------------------------------------------- */
/* defer                                                                      */
/* -------------------------------------------------------------------------- */

/// The lazy `applySubst rho t`, in the scratch tier.
///
/// Keeps every O(1) short-circuit of [`apply_subst_term`]; a `Var i []` is
/// looked up at once; a substitution applied to an unforced deferred node is
/// composed into it, so a deferred node's body is never itself an unforced
/// deferred node.
pub fn defer(terms: &mut Terms, rho: SubstId, t: TermId) -> TermId {
    if !terms.subst_mode.is_lazy() {
        return super::apply_subst_term_eager(terms, Tier::Scratch, rho, t);
    }
    let mut rho = rho;
    let mut t = t;
    loop {
        if rho == SubstId::ID {
            return t;
        }
        let loose = terms.loose(t);
        if loose == 0 || loose <= identity_below(terms, rho) {
            return t;
        }
        let n = terms.raw_node(t.raw());
        if n.tag == NodeTag::Deferred {
            if n.c != 0 {
                t = TermId::from_raw(n.c);
                continue;
            }
            if terms.subst_mode == SubstMode::LazyForce {
                t = terms.force(t);
                continue;
            }
            // `applySubst rho (applySubst inner body)
            //    = applySubst (composeS rho inner) body` (Substitute.hs:901).
            let inner = SubstId(n.b);
            rho = compose_lazy(terms, rho, inner);
            t = TermId::from_raw(n.a);
            continue;
        }
        if n.tag == NodeTag::Var && n.len == 0 {
            return lookup_or_suspend(terms, rho, n.a);
        }
        // One deferred node per `(body, rho)`: a Haskell thunk is one heap
        // object however many parents hold it, and eager substitution maps
        // one input node to one output node.  Without this a shared
        // subterm is deferred once per parent, forced once per parent, and
        // walked once per parent by everything that keeps a visited set.
        //
        // One probe of the memo, not a lookup and then an insert: the table
        // is large and its probe was most of `defer`'s own cost.  The map
        // is taken out of the arena for the allocation, which never reads it.
        let mut memo = std::mem::take(&mut terms.defer_memo);
        let d = match memo.entry((t.raw(), rho.0)) {
            std::collections::hash_map::Entry::Occupied(e) => TermId::from_raw(*e.get()),
            std::collections::hash_map::Entry::Vacant(e) => {
                stats::bump(&stats::DEFERRED);
                let bound = subst_loose_bound(terms, rho, loose);
                let d = terms.alloc_deferred(t, rho, bound);
                e.insert(d.raw());
                terms.defer_log.push((d.raw() & !crate::syntax_internal::SCRATCH_BIT, t.raw(), rho.0));
                d
            }
        };
        terms.defer_memo = memo;
        return d;
    }
}

/// The lazy `applySubst rho s` at a sort, for the lazy sort positions: a
/// `Pi` codomain's sort and a domain's sort.
/// Upstream's `El`'s sort is a lazy field (`Syntax/Internal.hs:439`)
/// and `applySubst rho (El s t) = applySubst rho s `El` applySubst rho t`
/// (`Substitute.hs:965`) leaves it a thunk; `Dom`'s instance forces only the
/// `El` (`$$!`, `Substitute.hs:1240-1247`).  Here the thunk is a `Deferred`
/// node over the sort, forced on read through
/// [`Terms::force_sort`] / [`Terms::view_sort`].  Forcing is the strict
/// [`apply_subst_sort`], so a forced sort is exactly what the eager
/// substitution builds.  The same short-circuits as [`defer`]; a deferred
/// sort is composed into, never wrapped.
pub fn defer_sort(terms: &mut Terms, rho: SubstId, s: SortId) -> SortId {
    if !terms.subst_mode.is_lazy() {
        return apply_subst_sort(terms, Tier::Scratch, rho, s);
    }
    let mut rho = rho;
    let mut s = s;
    loop {
        if rho == SubstId::ID {
            return s;
        }
        let loose = terms.loose_sort(s);
        if loose == 0 || loose <= identity_below(terms, rho) {
            return s;
        }
        let n = terms.raw_node(s.raw());
        if n.tag == NodeTag::Deferred {
            if n.c != 0 {
                s = SortId::from_raw(n.c);
                continue;
            }
            if terms.subst_mode == SubstMode::LazyForce {
                s = terms.force_sort(s);
                continue;
            }
            rho = compose_lazy(terms, rho, SubstId(n.b));
            s = SortId::from_raw(n.a);
            continue;
        }
        // One deferred node per `(body, rho)`, as [`defer`].  Sort and
        // term handles index one node array, so the keys cannot collide.
        let mut memo = std::mem::take(&mut terms.defer_memo);
        let d = match memo.entry((s.raw(), rho.0)) {
            std::collections::hash_map::Entry::Occupied(e) => *e.get(),
            std::collections::hash_map::Entry::Vacant(e) => {
                stats::bump(&stats::DEFERRED);
                let bound = subst_loose_bound(terms, rho, loose);
                let d = terms.alloc_deferred(TermId::from_raw(s.raw()), rho, bound);
                e.insert(d.raw());
                terms.defer_log.push((d.raw() & !crate::syntax_internal::SCRATCH_BIT, s.raw(), rho.0));
                d.raw()
            }
        };
        terms.defer_memo = memo;
        return SortId::from_raw(d);
    }
}

/// `lookupS rho i`, with the pending shift deferred rather than applied.
/// Demands the entry: panics where upstream's `lookupS` is `throwImpossible`
/// (a strengthening over a variable that occurs).
pub fn lookup_lazy(terms: &mut Terms, rho: SubstId, i: u32) -> TermId {
    match lookup_lazy_opt(terms, rho, i) {
        Some(t) => t,
        None => panic!("lookupS: strengthening applied to a term with free variables"),
    }
}

/// `lookupS rho i` where the entry must **not** be demanded: composing
/// over a `Lift`, or substituting into a run entry that is a bare variable.
///
/// Upstream builds these as lazy values (`lookupS rho 0 :# ...`,
/// `Substitute.hs` `composeS`), so `lookupS (Strengthen err n rho) i` with
/// `i < n` is an error only if the entry is ever read, and it is not read
/// when the term under the substitution does not mention that variable.
/// Looking it up at once turned exactly that case into a panic
/// (`Cubical.Data.Nat.Coprime`: a strengthening composed over `Lift 1 s`
/// whose body never mentions variable 0; eager mode applies the lift to
/// the body first and never looks the variable up).  So a failing lookup
/// is suspended as the deferred node `Deferred { rho, Var i }`, which
/// panics as before if it is forced.
pub fn lookup_or_suspend(terms: &mut Terms, rho: SubstId, i: u32) -> TermId {
    if let Some(t) = lookup_lazy_opt(terms, rho, i) {
        return t;
    }
    let v = terms.var(Tier::Scratch, i, &[]);
    let bound = subst_loose_bound(terms, rho, i.saturating_add(1));
    terms.alloc_deferred(v, rho, bound)
}

/// [`lookup_lazy`], `None` where the lookup meets a strengthening over
/// variable `i` ([`Terms::try_lookup_subst`]).
pub fn lookup_lazy_opt(terms: &mut Terms, rho: SubstId, i: u32) -> Option<TermId> {
    Some(match terms.try_lookup_subst(rho, i)? {
        SubstLookup::Var(j) => terms.var(Tier::Scratch, j, &[]),
        SubstLookup::Term { term, shift } => {
            if shift == 0 {
                term
            } else {
                let w = raise_s(terms, shift);
                defer(terms, w, term)
            }
        }
        SubstLookup::Composed { compose, i, shift } => {
            let Subst::Compose { outer, inner } = terms.subst(compose) else {
                unreachable!("SubstLookup::Composed names a composition")
            };
            let u = agda_utils::stack::ensure_sufficient_stack(|| lookup_lazy_opt(terms, inner, i))?;
            let v = defer(terms, outer, u);
            if shift == 0 {
                v
            } else {
                let w = raise_s(terms, shift);
                defer(terms, w, v)
            }
        }
    })
}

/// `composeS rho sgm` as a flat chain (no [`Subst::Compose`] at its top
/// layers), the run entries deferred: what an eager traversal wants, since
/// it looks every variable up and a lookup through a composition
/// substitutes again per occurrence.  [`compose_lazy`] is the O(1) version
/// for `defer`.
#[inline(never)]
pub fn compose_flat(terms: &mut Terms, rho: SubstId, sgm: SubstId) -> SubstId {
    agda_utils::stack::ensure_sufficient_stack(|| match (terms.subst(rho), terms.subst(sgm)) {
        (_, Subst::IdS) => rho,
        (Subst::IdS, _) => flatten(terms, sgm),
        (_, Subst::EmptyS) => empty_s(terms),
        (_, Subst::Wk { n, tail }) => {
            let dropped = drop_s(terms, n, rho);
            compose_flat(terms, dropped, tail)
        }
        (_, Subst::Cons { terms: run, tail }) => {
            let us: Vec<TermId> = terms.subst_run(run).to_vec();
            let us: Vec<TermId> = us.into_iter().map(|u| defer(terms, rho, u)).collect();
            let tail = compose_flat(terms, rho, tail);
            let run = terms.push_subst_run(&us);
            terms.push_subst(Subst::Cons { terms: run, tail })
        }
        (_, Subst::Lift { n: 0, tail }) => compose_flat(terms, rho, tail),
        (_, Subst::Lift { n, tail }) => {
            let head = lookup_or_suspend(terms, rho, 0);
            let dropped = drop_s(terms, 1, rho);
            let inner_sgm = lift_s(terms, n - 1, tail);
            let rest = compose_flat(terms, dropped, inner_sgm);
            super::cons_s(terms, head, rest)
        }
        (_, Subst::Strengthen { n, tail }) => {
            let inner = compose_flat(terms, rho, tail);
            strengthen_s(terms, n, inner)
        }
        // `rho . (outer . inner) = (rho . outer) . inner`.
        (_, Subst::Compose { outer, inner }) => {
            let ro = compose_flat(terms, rho, outer);
            compose_flat(terms, ro, inner)
        }
    })
}

/// The same substitution with no [`Subst::Compose`] on top (see
/// [`compose_flat`]).
#[inline]
pub fn flatten(terms: &mut Terms, s: SubstId) -> SubstId {
    // A composition is always scratch.
    if s.0 & crate::syntax_internal::SCRATCH_BIT == 0 {
        return s;
    }
    match terms.subst(s) {
        Subst::Compose { outer, inner } => compose_flat(terms, outer, inner),
        _ => s,
    }
}

/// `composeS rho sgm` with the terms of `sgm`'s runs substituted lazily:
/// `applySubst (compose_lazy rho sgm) = applySubst rho . applySubst sgm`.
/// The eager [`super::compose_subst`], one `apply_subst_term` swapped for
/// [`defer`] and one `lookup` for [`lookup_lazy`].
pub fn compose_lazy(terms: &mut Terms, rho: SubstId, sgm: SubstId) -> SubstId {
    agda_utils::stack::ensure_sufficient_stack(|| match (terms.subst(rho), terms.subst(sgm)) {
        (_, Subst::IdS) => rho,
        (Subst::IdS, _) => sgm,
        (_, Subst::EmptyS) => empty_s(terms),
        (_, Subst::Wk { n, tail }) => {
            let dropped = drop_s(terms, n, rho);
            compose_lazy(terms, dropped, tail)
        }
        (_, Subst::Lift { n: 0, tail }) => compose_lazy(terms, rho, tail),
        // A run, a lift or a composition: compose in O(1), as upstream's
        // lazily built `:#` cells do.  Walking the run here (one `defer` per
        // entry, recursively through deferred entries) was most of lazy
        // mode's cost (PathSplit 16.1G instructions against eager's 7.0G).
        (_, Subst::Cons { .. }) | (_, Subst::Lift { .. }) | (_, Subst::Compose { .. }) => {
            terms.push_subst(Subst::Compose { outer: rho, inner: sgm })
        }
        (_, Subst::Strengthen { n, tail }) => {
            let inner = compose_lazy(terms, rho, tail);
            strengthen_s(terms, n, inner)
        }
    })
}

/// A sound upper bound on the free-variable bound of `applySubst rho t` for
/// a `t` whose bound is `k`, in O(1): `max(C, k + S)` from the
/// substitution's summary ([`Terms::subst_info`]).  Coarser than
/// [`subst_loose_bound_exact`] (it ignores which run entries lie below
/// `k`), which only costs skipped short-circuits; the exact walk at every
/// `defer` was most of lazy mode's cost.
pub fn subst_loose_bound(terms: &mut Terms, rho: SubstId, k: u32) -> u32 {
    if k == 0 {
        return 0;
    }
    if k == LOOSE_UNKNOWN {
        return LOOSE_UNKNOWN;
    }
    let (c, s) = terms.subst_info(rho);
    let ks = k as i64 + s as i64;
    let kv = if ks <= 0 {
        0
    } else if ks >= LOOSE_UNKNOWN as i64 {
        LOOSE_UNKNOWN
    } else {
        ks as u32
    };
    loose_join(c, kv)
}

/// `1 + max { largest free variable of lookupS rho i | i < k }`, exactly
/// as far as the run entries' own bounds go: a walk of up to `k` entries.
pub fn subst_loose_bound_exact(terms: &Terms, rho: SubstId, k: u32) -> u32 {
    // `Compose outer inner`: bound(outer, bound(inner, k)).  Iterative: a
    // frame per composition met, holding the walk it interrupted (its
    // shift and accumulator) and, once the inner walk is done, the outer
    // substitution still to walk.
    enum Frame {
        Inner { outer: SubstId, shift: u32, acc: u32 },
        Outer { shift: u32, acc: u32 },
    }
    let shifted = |l: u32, shift: u32| -> u32 {
        if l == 0 {
            0
        } else if l == LOOSE_UNKNOWN {
            LOOSE_UNKNOWN
        } else {
            l.checked_add(shift).filter(|&x| x != LOOSE_UNKNOWN).unwrap_or(LOOSE_UNKNOWN)
        }
    };
    let mut frames: smallvec::SmallVec<[Frame; 4]> = smallvec::SmallVec::new();
    let (mut rho, mut k) = (rho, k);
    let mut shift: u32 = 0;
    let mut acc: u32 = 0;
    loop {
        // One walk; `r` is its result.
        let r = 'walk: loop {
            if k == LOOSE_UNKNOWN {
                break 'walk LOOSE_UNKNOWN;
            }
            if k == 0 {
                break 'walk acc;
            }
            match terms.subst(rho) {
                // Variables `i < k` map to `Var (shift + i)`.
                Subst::IdS => break 'walk loose_join(acc, shifted(k, shift)),
                Subst::EmptyS => break 'walk acc,
                Subst::Cons { terms: run, tail } => {
                    let m = (run.len).min(k) as usize;
                    for &u in &terms.subst_run(run)[..m] {
                        acc = loose_join(acc, shifted(terms.loose(u), shift));
                    }
                    if k <= run.len {
                        break 'walk acc;
                    }
                    k -= run.len;
                    rho = tail;
                }
                Subst::Wk { n, tail } => {
                    shift = shift.saturating_add(n);
                    rho = tail;
                }
                Subst::Lift { n, tail } => {
                    acc = loose_join(acc, shifted(n.min(k), shift));
                    if k <= n {
                        break 'walk acc;
                    }
                    k -= n;
                    shift = shift.saturating_add(n);
                    rho = tail;
                }
                Subst::Strengthen { n, tail } => {
                    if k <= n {
                        break 'walk acc;
                    }
                    k -= n;
                    rho = tail;
                }
                Subst::Compose { outer, inner } => {
                    frames.push(Frame::Inner { outer, shift, acc });
                    rho = inner;
                    shift = 0;
                    acc = 0;
                }
            }
        };
        // Resume the interrupted walks.
        let mut r = r;
        loop {
            match frames.pop() {
                None => return r,
                Some(Frame::Inner { outer, shift: s, acc: a }) => {
                    frames.push(Frame::Outer { shift: s, acc: a });
                    rho = outer;
                    k = r;
                    shift = 0;
                    acc = 0;
                    break;
                }
                Some(Frame::Outer { shift: s, acc: a }) => {
                    r = loose_join(a, shifted(r, s));
                }
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* force                                                                      */
/* -------------------------------------------------------------------------- */

impl Terms {
    /// The substitution mode this arena runs in.
    pub fn subst_mode(&self) -> SubstMode {
        self.subst_mode
    }

    /// Tests: run this arena in a given mode, whatever `RAGDA_SUBST` says.
    pub fn set_subst_mode(&mut self, m: SubstMode) {
        self.subst_mode = m;
    }

    /// Force one layer: a handle that is not a `Deferred` node and
    /// denotes the same term.  Its children may still be deferred.  The
    /// result is memoised in the node.
    #[inline(always)]
    pub fn force(&mut self, t: TermId) -> TermId {
        // Eager mode, or older than every deferred node: one compare, no
        // node read (`Terms::lazy_floor`).
        if self.below_lazy_floor(t.raw()) {
            return t;
        }
        let n = self.raw_node(t.raw());
        if n.tag != NodeTag::Deferred {
            return t;
        }
        if n.c != 0 {
            return TermId::from_raw(n.c);
        }
        self.force_slow(t, SubstId(n.b), TermId::from_raw(n.a))
    }

    #[inline(never)]
    fn force_slow(&mut self, t: TermId, rho: SubstId, body: TermId) -> TermId {
        stats::bump(&stats::FORCES);
        // A deferred sort: the strict sort substitution, kept as an
        // indirection rather than in place.  A composed substitution is
        // flattened first, as every eager traversal does.
        if self.raw_node(body.raw()).tag.is_sort() {
            let rho = flatten(self, rho);
            let r = apply_subst_sort(self, Tier::Scratch, rho, SortId::from_raw(body.raw()));
            let r = TermId::from_raw(r.raw());
            self.set_memo_indirect(t, r);
            return r;
        }
        let r = agda_utils::stack::ensure_sufficient_stack(|| force_one(self, rho, body));
        let r = self.force(r);
        // In place: `t` now reads as `r` does, with no indirection,
        // unless `r` is persistent (then `t` is still the forwarder).  The
        // caller gets `r`, which no cut can turn back into a deferred node.
        self.set_memo(t, r);
        r
    }

    /// `term(force(t))`: the view every reader holding `&mut Terms` uses.
    /// Equal to [`Terms::term`] on anything that is not deferred.
    /// The node is read once: [`Terms::force`] then [`Terms::term`] read it
    /// twice.
    #[inline(always)]
    pub fn view(&mut self, t: TermId) -> Term {
        let n = self.raw_node(t.raw());
        if n.tag == NodeTag::Deferred {
            return self.view_deferred(t);
        }
        self.term_of(t, n)
    }

    #[inline(never)]
    fn view_deferred(&mut self, t: TermId) -> Term {
        let t = self.force(t);
        self.term(t)
    }

    /// Force every deferred node reachable from `t`, so that an `&Terms`
    /// reader can then walk all of it (every read resolves through a memo).
    /// Unlike [`Terms::materialise`] it rebuilds nothing; the guarantee lasts
    /// until the next scratch truncation, so call it right before the read.
    /// O(1) on anything that never met lazy substitution.
    pub fn force_deep(&mut self, t: TermId) {
        if !self.is_lazy_raw(t.raw()) {
            return;
        }
        stats::bump(&stats::FORCE_DEEP_CALLS);
        if self.deep_forced.contains(&t.raw()) {
            return;
        }
        let mut seen: rustc_hash::FxHashSet<u32> = Default::default();
        let mut stack = vec![t];
        let mut kids = Vec::new();
        while let Some(x) = stack.pop() {
            if !self.is_lazy_raw(x.raw())
                || self.deep_forced.contains(&x.raw())
                || !seen.insert(x.raw())
            {
                continue;
            }
            stats::bump(&stats::FORCE_DEEP_VISITS);
            let x = self.force(x);
            kids.clear();
            lazy_children(self, x, &mut kids);
            stack.extend(kids.iter().copied());
        }
        // Everything reached is forced now, all the way down.
        self.deep_forced.extend(seen);
    }

    /// Are `a` and `b` both deferred, over the same body, by substitutions
    /// equal by content?  Sound for equality, not complete.
    pub fn deferred_same(&self, a: TermId, b: TermId) -> bool {
        if !self.is_deferred(a) || !self.is_deferred(b) {
            return false;
        }
        let (na, nb) = (self.raw_node(a.raw()), self.raw_node(b.raw()));
        na.a == nb.a && self.subst_same(SubstId(na.b), SubstId(nb.b))
    }

    /// Content equality of two substitutions, structurally and handle by
    /// handle in `Cons` runs.  Sound, not complete.
    pub fn subst_same(&self, mut a: SubstId, mut b: SubstId) -> bool {
        loop {
            if a == b {
                return true;
            }
            match (self.subst(a), self.subst(b)) {
                (Subst::IdS, Subst::IdS) | (Subst::EmptyS, Subst::EmptyS) => return true,
                (Subst::Cons { terms: r, tail: t }, Subst::Cons { terms: q, tail: u }) => {
                    if r != q && self.subst_run(r) != self.subst_run(q) {
                        return false;
                    }
                    (a, b) = (t, u);
                }
                (Subst::Wk { n, tail: t }, Subst::Wk { n: m, tail: u })
                | (Subst::Lift { n, tail: t }, Subst::Lift { n: m, tail: u })
                | (Subst::Strengthen { n, tail: t }, Subst::Strengthen { n: m, tail: u }) => {
                    if n != m {
                        return false;
                    }
                    (a, b) = (t, u);
                }
                // The outer halves by handle only (no recursion).
                (Subst::Compose { outer: o, inner: t }, Subst::Compose { outer: p, inner: u }) => {
                    if o != p {
                        return false;
                    }
                    (a, b) = (t, u);
                }
                _ => return false,
            }
        }
    }

    /// [`Terms::force_deep`] at a [`Type`]: the term and its sort.
    pub fn force_deep_ty(&mut self, t: Type) {
        self.force_sort(t.sort);
        self.force_deep(t.term);
    }

    /// Force a sort: a handle that is not a `Deferred` node and
    /// denotes the same sort.  A forced sort reaches no deferred sort, so
    /// this is also its deep force.  The one accessor every reader of a
    /// sort in a lazy position (a `Pi` codomain's, a domain's, a [`Type`]'s)
    /// goes through when it holds `&mut Terms`; `&Terms` readers read a
    /// forced one through its memo ([`Terms::sort`]) and refuse
    /// (`UnforcedRead`, exit 86) on an unforced one.
    #[inline(always)]
    pub fn force_sort(&mut self, s: SortId) -> SortId {
        SortId::from_raw(self.force(TermId::from_raw(s.raw())).raw())
    }

    /// `sort(force_sort(s))`: the view every sort reader holding `&mut
    /// Terms` uses.  Equal to [`Terms::sort`] on anything not deferred.
    #[inline(always)]
    pub fn view_sort(&mut self, s: SortId) -> Sort {
        let s = self.force_sort(s);
        self.sort(s)
    }

    /// [`Terms::sort_spine`] of the forced sort.
    #[inline]
    pub fn view_sort_spine(&mut self, s: SortId) -> &[Elim] {
        let s = self.force_sort(s);
        self.sort_spine(s)
    }

    /// A [`Type`] whose sort is forced.
    #[inline]
    pub fn force_ty_sort(&mut self, t: Type) -> Type {
        Type { sort: self.force_sort(t.sort), term: t.term }
    }

    /// A handle denoting the same term that reaches no `Deferred` node at all.
    /// O(1) on anything that never met lazy substitution.
    pub fn materialise(&mut self, t: TermId) -> TermId {
        if !self.is_lazy_raw(t.raw()) {
            return t;
        }
        stats::bump(&stats::MATERIALISE_CALLS);
        materialise_go(self, t)
    }
}

/// One layer of `applySubstTerm rho body` (Substitute.hs:906-918), the
/// children deferred.  `body` is not an unforced deferred node.
fn force_one(terms: &mut Terms, rho: SubstId, body: TermId) -> TermId {
    let tier = Tier::Scratch;
    let body = terms.force(body);
    // Copied once (an `Elim` is `Copy`) and deferred where it lies, with no
    // heap allocation for the short spines that are nearly all of them.
    let spine = |terms: &mut Terms| -> smallvec::SmallVec<[Elim; 8]> {
        let mut es: smallvec::SmallVec<[Elim; 8]> = smallvec::SmallVec::from_slice(terms.spine(body));
        for e in es.iter_mut() {
            *e = defer_elim(terms, rho, *e);
        }
        es
    };
    match terms.view(body) {
        // `Var i es -> lookupS rho i `applyE` subE rho es`
        Term::Var(i, _) => {
            let es = spine(terms);
            let head = lookup_lazy(terms, rho, i);
            apply_elims(terms, tier, head, &es)
        }
        Term::Lam(info, b) => {
            let inner = match b.kind {
                AbsKind::Abs => lift_s(terms, 1, rho),
                AbsKind::NoAbs => rho,
            };
            let body = defer(terms, inner, b.body);
            terms.lam(tier, info, Abs { name: b.name, kind: b.kind, body })
        }
        Term::Lit(_) => body,
        Term::Def(f, _) => {
            let es = spine(terms);
            super::def_app(terms, tier, f, &es)
        }
        Term::Con(c, ci, _) => {
            let es = spine(terms);
            terms.con(tier, c, ci, &es)
        }
        // A domain's value and sort are deferred, as upstream's `sub rho a`
        // on the `Dom` (Substitute.hs:914, 1240); so is the codomain's sort,
        // a lazy field of `El` (Substitute.hs:965).  Levels are strict.
        Term::Pi(d, cod) => {
            let d = super::defer_subst_dom(terms, rho, d);
            let inner = match cod.kind {
                AbsKind::Abs => lift_s(terms, 1, rho),
                AbsKind::NoAbs => rho,
            };
            let sort = defer_sort(terms, inner, cod.body.sort);
            let term = defer(terms, inner, cod.body.term);
            terms.pi(tier, d, Abs { name: cod.name, kind: cod.kind, body: Type { sort, term } })
        }
        Term::Sort(s) => {
            let s = apply_subst_sort(terms, tier, rho, s);
            terms.sort_term(tier, s)
        }
        Term::Level(l) => {
            let l = apply_subst_level(terms, tier, rho, l);
            terms.level_term(tier, l)
        }
        Term::MetaV(m, _) => {
            let es = spine(terms);
            terms.meta_v(tier, m, &es)
        }
        Term::DontCare(u) => {
            let u = defer(terms, rho, u);
            terms.dont_care(tier, u)
        }
        Term::Dummy(k, _) => {
            let es = spine(terms);
            match k {
                DummyKind::DummyNamed(s) => terms.dummy(tier, s, &es),
                DummyKind::DummyBrave(u) => {
                    let u = defer(terms, rho, u);
                    terms.dummy_brave(tier, u, &es)
                }
            }
        }
    }
}

/// The pieces of an unforced `Deferred (Pi d cod, rho)`, without building
/// the layer: the domain as [`force_one`] would build it, and the
/// codomain's binder, term and sort still under `rho` (lifted when the
/// binder is `Abs`).  [`force_one`] substitutes the codomain's sort
/// strictly; a reader that may never look at it (`compareElims`, which
/// absApps the codomain at once, as upstream's `lazyAbsApp` does) takes it
/// from here instead and substitutes the sort only if it reads it.
pub struct DeferredPi {
    pub dom: crate::syntax_internal::DomId,
    pub kind: AbsKind,
    pub name: agda_utils::Symbol,
    /// The codomain's term and sort before substitution.
    pub cod_term: TermId,
    pub cod_sort: crate::syntax_internal::SortId,
    /// The substitution the codomain is under: `liftS 1 rho` (`rho` for a
    /// `NoAbs` binder).
    pub cod_rho: SubstId,
}

/// [`DeferredPi`] of `t`, if `t` is an unforced deferred node whose body is
/// a `Pi`.
pub fn peek_deferred_pi(terms: &mut Terms, t: TermId) -> Option<DeferredPi> {
    if !terms.is_deferred(t) {
        return None;
    }
    let n = terms.raw_node(t.raw());
    if n.c != 0 {
        return None;
    }
    let body = TermId::from_raw(n.a);
    if terms.raw_node(body.raw()).tag != NodeTag::Pi {
        return None;
    }
    let Term::Pi(d, cod) = terms.term(body) else {
        return None;
    };
    let rho = SubstId(n.b);
    // `force_one`'s `Pi` arm, less the codomain's sort and the node.
    let dom = super::defer_subst_dom(terms, rho, d);
    let cod_rho = match cod.kind {
        AbsKind::Abs => lift_s(terms, 1, rho),
        AbsKind::NoAbs => rho,
    };
    Some(DeferredPi {
        dom,
        kind: cod.kind,
        name: cod.name,
        cod_term: cod.body.term,
        cod_sort: cod.body.sort,
        cod_rho,
    })
}

/// [`defer`], composing with an unforced deferred `t` by [`compose_flat`]
/// rather than [`compose_lazy`]: the substitution then looks its variables
/// up without walking a composition, as the one a top-level
/// [`super::apply_subst_term`] of `t` would build its layer with
/// (`apply_subst_deferred`).  For a node that is likely to be forced or
/// read through ([`peek_deferred_pi`]) soon.
pub fn defer_flat(terms: &mut Terms, rho: SubstId, t: TermId) -> TermId {
    if !terms.subst_mode.is_lazy() || rho == SubstId::ID {
        return defer(terms, rho, t);
    }
    let mut t = t;
    let mut rho = rho;
    if terms.is_deferred(t) {
        let n = terms.raw_node(t.raw());
        if n.c != 0 {
            t = TermId::from_raw(n.c);
        } else {
            rho = compose_flat(terms, rho, SubstId(n.b));
            t = TermId::from_raw(n.a);
        }
    }
    defer(terms, rho, t)
}

/// The terms an elimination holds.
pub fn elim_terms(e: Elim) -> smallvec::SmallVec<[TermId; 3]> {
    match e {
        Elim::Apply(_, t) => smallvec::smallvec![t],
        Elim::Proj(..) => smallvec::SmallVec::new(),
        Elim::IApply(x, y, r) => smallvec::smallvec![x, y, r],
    }
}

/// `applySubst` on one elimination, its terms deferred.
pub fn defer_elim(terms: &mut Terms, rho: SubstId, e: Elim) -> Elim {
    match e {
        Elim::Apply(i, t) => Elim::Apply(i, defer(terms, rho, t)),
        Elim::Proj(o, f) => Elim::Proj(o, f),
        Elim::IApply(x, y, r) => {
            Elim::IApply(defer(terms, rho, x), defer(terms, rho, y), defer(terms, rho, r))
        }
    }
}

/* -------------------------------------------------------------------------- */
/* materialise                                                                */
/* -------------------------------------------------------------------------- */

/// The children through which a node can reach a deferred node: the lazy
/// positions, a `Pi` domain's value among them (its tactic stays
/// strict: [`Terms::alloc_dom`] materialises it).
pub(crate) fn lazy_children(terms: &Terms, x: TermId, out: &mut Vec<TermId>) {
    let elim = |e: &Elim, out: &mut Vec<TermId>| match *e {
        Elim::Apply(_, t) => out.push(t),
        Elim::Proj(..) => {}
        Elim::IApply(a, b, c) => out.extend([a, b, c]),
    };
    // A (forced) sort reaches no deferred node, nor does a level.
    let tag = terms.node(x).tag;
    if tag.is_sort() || tag == NodeTag::Max {
        return;
    }
    match terms.term(x) {
        Term::Var(..) | Term::Def(..) | Term::Con(..) | Term::MetaV(..) => {
            for e in terms.spine(x) {
                elim(e, out);
            }
        }
        Term::Dummy(k, _) => {
            if let DummyKind::DummyBrave(u) = k {
                out.push(u);
            }
            for e in terms.spine(x) {
                elim(e, out);
            }
        }
        Term::Lam(_, b) => out.push(b.body),
        // A sort is pushed by its raw handle: sorts and terms share the node
        // array, and [`Terms::force`] forces a deferred sort by its body.
        Term::Pi(d, cod) => {
            let dom = terms.dom(d);
            out.push(dom.value);
            if let Some(s) = dom.sort {
                out.push(TermId::from_raw(s.raw()));
            }
            out.push(TermId::from_raw(cod.body.sort.raw()));
            out.push(cod.body.term);
        }
        Term::DontCare(u) => out.push(u),
        Term::Lit(_) | Term::Sort(_) | Term::Level(_) => {}
    }
}

/// [`Terms::materialise`]: a post-order worklist with a memo, so it neither
/// recurses on the term's depth nor loses sharing.
fn materialise_go(terms: &mut Terms, root: TermId) -> TermId {
    // The buffers of the last call, reused: a call is usually small, and
    // three allocations per call showed in profiles.  Taken, not borrowed,
    // since the eager traversal below can materialise again (strict
    // domains).
    let MatBufs { mut memo, mut stack, mut kids } = std::mem::take(&mut terms.mat_bufs);
    memo.clear();
    stack.clear();
    stack.push(MatFrame::Visit(root));
    let r = materialise_loop(terms, root, &mut memo, &mut stack, &mut kids);
    if memo.capacity() <= 1 << 12 {
        terms.mat_bufs = MatBufs { memo, stack, kids };
    }
    r
}

/// Reusable buffers of [`materialise_go`].
#[derive(Default)]
pub(crate) struct MatBufs {
    memo: FxHashMap<u32, u32>,
    stack: Vec<MatFrame>,
    kids: Vec<TermId>,
}

/// A step of [`materialise_loop`].
#[derive(Clone, Copy)]
pub(crate) enum MatFrame {
    /// Materialise this handle.
    Visit(TermId),
    /// Its children are done: rebuild it over their results.
    Rebuild(TermId),
    /// A deferred node whose forced result (the second) is done: it
    /// materialises to the same thing.
    Alias(TermId, TermId),
}

fn materialise_loop(
    terms: &mut Terms,
    root: TermId,
    memo: &mut FxHashMap<u32, u32>,
    stack: &mut Vec<MatFrame>,
    kids: &mut Vec<TermId>,
) -> TermId {
    while let Some(frame) = stack.pop() {
        match frame {
            MatFrame::Alias(x, f) => {
                let r = memo[&f.raw()];
                memo.insert(x.raw(), r);
            }
            MatFrame::Rebuild(x) => {
                stats::bump(&stats::MATERIALISE_REBUILDS);
                let r = rebuild(terms, x, memo);
                memo.insert(x.raw(), r.raw());
            }
            MatFrame::Visit(x) => {
                if memo.contains_key(&x.raw()) {
                    continue;
                }
                if !terms.is_lazy_raw(x.raw()) {
                    memo.insert(x.raw(), x.raw());
                    continue;
                }
                if terms.is_deferred(x) {
                    // An unforced one: substitute its body in one eager pass
                    // (the eager traversal composes through deferred nodes it
                    // meets) rather than force a layer and rebuild it.  The
                    // result is a real node denoting the same term, so it is
                    // a valid memo, and `x` is then forced in place.
                    let n = terms.raw_node(x.raw());
                    let f = if n.c == 0 && terms.raw_node(n.a).tag.is_sort() {
                        // A deferred sort: its force is its full
                        // substitution, and reaches nothing deferred.
                        terms.force(x)
                    } else if n.c == 0 {
                        stats::bump(&stats::MATERIALISE_SUBSTS);
                        let rho = flatten(terms, SubstId(n.b));
                        let r = super::apply_subst_term_eager(terms, Tier::Scratch, rho, TermId::from_raw(n.a));
                        let r = terms.force(r);
                        terms.set_memo(x, r);
                        r
                    } else {
                        TermId::from_raw(n.c)
                    };
                    stack.push(MatFrame::Alias(x, f));
                    stack.push(MatFrame::Visit(f));
                    continue;
                }
                // A real node that reaches a deferred one, or a slot forced
                // in place that a cut could restore: rebuilt fresh.
                stack.push(MatFrame::Rebuild(x));
                kids.clear();
                lazy_children(terms, x, kids);
                for &k in kids.iter().rev() {
                    if !memo.contains_key(&k.raw()) {
                        stack.push(MatFrame::Visit(k));
                    }
                }
            }
        }
    }
    TermId::from_raw(memo[&root.raw()])
}


fn rebuild(terms: &mut Terms, x: TermId, memo: &FxHashMap<u32, u32>) -> TermId {
    let tier = Tier::Scratch;
    let m = |t: TermId| TermId::from_raw(*memo.get(&t.raw()).unwrap_or(&t.raw()));
    let spine = |terms: &Terms| -> smallvec::SmallVec<[Elim; 8]> {
        terms
            .spine(x)
            .iter()
            .map(|e| match *e {
                Elim::Apply(i, t) => Elim::Apply(i, m(t)),
                Elim::Proj(o, f) => Elim::Proj(o, f),
                Elim::IApply(a, b, c) => Elim::IApply(m(a), m(b), m(c)),
            })
            .collect()
    };
    match terms.view(x) {
        Term::Var(i, _) => {
            let es = spine(terms);
            terms.var(tier, i, &es)
        }
        Term::Def(f, _) => {
            let es = spine(terms);
            terms.def(tier, f, &es)
        }
        Term::Con(c, ci, _) => {
            let es = spine(terms);
            terms.con(tier, c, ci, &es)
        }
        Term::MetaV(mv, _) => {
            let es = spine(terms);
            terms.meta_v(tier, mv, &es)
        }
        Term::Dummy(k, _) => {
            let es = spine(terms);
            match k {
                DummyKind::DummyNamed(s) => terms.dummy(tier, s, &es),
                DummyKind::DummyBrave(u) => terms.dummy_brave(tier, m(u), &es),
            }
        }
        Term::Lam(info, b) => terms.lam(tier, info, Abs { body: m(b.body), ..b }),
        Term::Pi(d, cod) => {
            let dom = *terms.dom(d);
            let value = m(dom.value);
            // Sorts were visited by their raw handles (`lazy_children`).
            let ms = |s: SortId| SortId::from_raw(m(TermId::from_raw(s.raw())).raw());
            let sort = dom.sort.map(ms);
            let d = if value == dom.value
                && sort == dom.sort
                && !terms.is_lazy_raw(value.raw())
                && !dom.sort.is_some_and(|s| terms.is_lazy_raw(s.raw()))
            {
                d
            } else {
                let d2 = terms.alloc_dom(tier, Dom { value, sort, ..dom });
                // `rewDom` lives in a side table keyed by the handle: carry it.
                if let Some(rew) = terms.dom_rew(d) {
                    let rew = rew.clone();
                    terms.set_dom_rew(d2, rew);
                }
                d2
            };
            let body = Type { sort: ms(cod.body.sort), term: m(cod.body.term) };
            terms.pi(tier, d, Abs { name: cod.name, kind: cod.kind, body })
        }
        Term::DontCare(u) => terms.dont_care(tier, m(u)),
        // A restorable slot is copied, never handed out.
        Term::Lit(l) => terms.lit(tier, l),
        Term::Sort(s) => terms.sort_term(tier, s),
        Term::Level(l) => terms.level_term(tier, l),
    }
}

/// A [`Dom`] whose tactic reaches no deferred node: the strict field,
/// enforced where domains are built in lazy mode.  The value is a
/// lazy position and is left as it is.
#[inline(never)]
pub(crate) fn materialise_dom(terms: &mut Terms, d: Dom) -> Dom {
    let tactic = d.tactic.map(|t| terms.materialise(t));
    Dom { tactic, ..d }
}

#[cfg(test)]
mod tests;
