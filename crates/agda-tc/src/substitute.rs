//! `Agda.TypeChecking.Substitute` and `Agda.TypeChecking.Substitute.Class`.
//!
//! `docs/TYPECHECKER-DESIGN.md` §1.6 (no explicit-substitution node), §1.7 (the
//! substitution representation), §1.12 (fused weakening in `lookupS`).
//!
//! # Why substitution is eager
//!
//! §1.6: upstream's `Substitution'` is **not** an explicit substitution in the
//! term language — it is a meta-level object that `applySubst` pushes through a
//! term eagerly.  Adding a suspended `Subst(σ, t)` node would be the classic
//! retention hazard PORTING.md warns about: σ is often a `parallelS` over the
//! whole context, and the node would keep it alive for as long as `t` is
//! reachable.  So we do not add one.
//!
//! Eager substitution is only affordable because the common cases are O(1),
//! and they are, thanks to the one thing upstream does not have: a cached
//! free-variable bound on every node
//! ([`Terms::loose`](crate::syntax_internal::Terms::loose)).
//!
//! | case | cost |
//! |---|---|
//! | `applySubst IdS t` | one compare |
//! | `raise n t` where `t` is closed | one compare |
//! | `applySubst (Lift k ρ) t` where `loose(t) <= k` | one compare |
//! | anything else | O(size of the part that actually changes) |
//!
//! The first three are the overwhelming majority: types of top-level
//! definitions, constructor arguments and everything imported are closed, and
//! going under a binder with a substitution that does not reach that far is
//! what every traversal does most of the time.
//!
//! # The one trait §2.1 keeps
//!
//! [`Subst`] is one of only two traits the design admits, because upstream's
//! `default applySubst = traverse` idiom really is load-bearing: the same
//! substitution has to be pushed through `Term`, `Type`, `Sort`, `Level`,
//! `Elim`, `Telescope`, `Clause` and every container of those.  Everything
//! else stays a plain function.

use crate::syntax_internal::arena::{loose_join, loose_under_binder, LOOSE_UNKNOWN};
use crate::syntax_internal::{
    Abs, AbsKind, Dom, DomId, Elim, LevelId, LocalEquation, PlusLevel, RewDom, Sort, SortId,
    Subst, SubstId, SubstLookup,
    Tele, TeleEntry, Telescope, Term, TermId, Terms, Tier, Type,
};

/* -------------------------------------------------------------------------- */
/* Building substitutions                                                     */
/* -------------------------------------------------------------------------- */

/// `idS`.  Free: [`SubstId::ID`] is index zero.
#[inline]
#[must_use]
pub fn id_s() -> SubstId {
    SubstId::ID
}

/// `raiseS n`: `Wk n IdS`.
pub fn raise_s(terms: &mut Terms, n: u32) -> SubstId {
    if n == 0 {
        return id_s();
    }
    terms.push_subst(Subst::Wk {
        n,
        tail: SubstId::ID,
    })
}

/// `wkS n rho`.
///
/// Normalises `Wk 0 rho = rho` and fuses `Wk m (Wk n rho) = Wk (m+n) rho`, so
/// that [`Terms::lookup_subst`]'s shift accumulator has fewer layers to walk
/// and the `IdS` fast path stays reachable.
pub fn wk_s(terms: &mut Terms, n: u32, tail: SubstId) -> SubstId {
    if n == 0 {
        return tail;
    }
    if let Subst::Wk { n: m, tail: t } = terms.subst(tail) {
        return terms.push_subst(Subst::Wk { n: n + m, tail: t });
    }
    terms.push_subst(Subst::Wk { n, tail })
}

/// `liftS n rho`: go under `n` binders.
///
/// Normalises `Lift 0 rho = rho`, `Lift n IdS = IdS` and
/// `Lift m (Lift n rho) = Lift (m+n) rho`.  The middle one matters: without
/// it, every descent under a binder wraps another node around the identity and
/// the `applySubst IdS t = t` short-circuit stops firing.
pub fn lift_s(terms: &mut Terms, n: u32, rho: SubstId) -> SubstId {
    if n == 0 {
        return rho;
    }
    match terms.subst(rho) {
        Subst::IdS => SubstId::ID,
        Subst::Lift { n: m, tail } => terms.push_subst(Subst::Lift { n: n + m, tail }),
        _ => terms.push_subst(Subst::Lift { n, tail: rho }),
    }
}

/// `strengthenS n rho`.
///
/// # Deviation from the Haskell original
///
/// Upstream carries an `Impossible` witness so that the "applied to a term
/// with free variables among 0..n-1" failure has a call site to report.
/// `#[track_caller]` gives the same information without the field (§1.7).
#[track_caller]
pub fn strengthen_s(terms: &mut Terms, n: u32, tail: SubstId) -> SubstId {
    if n == 0 {
        return tail;
    }
    terms.push_subst(Subst::Strengthen { n, tail })
}

/// `emptyS`.
pub fn empty_s(terms: &mut Terms) -> SubstId {
    terms.push_subst(Subst::EmptyS)
}

/// `u :# rho`: extend a substitution by one term.
///
/// Fuses into an existing run rather than making a new node when the run is
/// the immediately preceding allocation, so that `t1 :# t2 :# ... :# rho`
/// built right-to-left ends up as one run.  `parallel_s` is the bulk version
/// and should be preferred whenever the terms are available at once.
pub fn cons_s(terms: &mut Terms, u: TermId, rho: SubstId) -> SubstId {
    let run = terms.push_subst_run(&[u]);
    terms.push_subst(Subst::Cons { terms: run, tail: rho })
}

/// `parallelS us`: `us ++# raiseS 0`, i.e. substitute `us[i]` for variable `i`.
///
/// # Deviation from the Haskell original
///
/// §1.7.  Upstream's `:#` is a cons cell, so `parallelS [t1..tn]` for a
/// 100-argument telescope is 100 heap cells and `lookupS ρ i` walks `i` of
/// them.  Here it is **one** node plus `4n` contiguous bytes, and a lookup
/// inside the run is index arithmetic.  Cubical and the categorical libraries
/// routinely have 20–40 argument telescopes, so this is not hypothetical.
pub fn parallel_s(terms: &mut Terms, us: &[TermId]) -> SubstId {
    if us.is_empty() {
        return id_s();
    }
    let run = terms.push_subst_run(us);
    terms.push_subst(Subst::Cons {
        terms: run,
        tail: SubstId::ID,
    })
}

/// `singletonS 0 u`: substitute `u` for variable 0, shifting the rest down.
///
/// This is what `absApp` uses, and it is the single commonest substitution in
/// the checker.
///
/// Note that the tail is `IdS`, **not** `Strengthen 1 IdS`, because upstream's
///
/// ```haskell
/// singletonS n u = map deBruijnVar [0..n-1] ++# consS u (raiseS n)
/// ```
///
/// at `n = 0` is `consS u (raiseS 0)` = `u :# idS`.  The strengthening is
/// implicit: the `IdS` tail resumes counting at zero, so variable `k+1` maps to
/// variable `k`.  Using `Strengthen` here instead makes `lookupS` hit its
/// `__IMPOSSIBLE__` for variable 1 — which is how this was caught.
pub fn singleton_s(terms: &mut Terms, u: TermId) -> SubstId {
    parallel_s(terms, &[u])
}

/// `dropS n rho`: drop the first `n` entries.
pub fn drop_s(terms: &mut Terms, mut n: u32, mut rho: SubstId) -> SubstId {
    loop {
        if n == 0 {
            return rho;
        }
        match terms.subst(rho) {
            Subst::IdS => return raise_s(terms, n),
            Subst::EmptyS => panic!("dropS: EmptyS"),
            Subst::Cons { terms: run, tail } => {
                if n < run.len {
                    let rest = TermSliceTail::of(run, n);
                    return terms.push_subst(Subst::Cons {
                        terms: rest,
                        tail,
                    });
                }
                n -= run.len;
                rho = tail;
            }
            Subst::Wk { n: k, tail } => {
                // dropS n (Wk k rho) = wkS k (dropS n rho)
                let inner = drop_s(terms, n, tail);
                return wk_s(terms, k, inner);
            }
            Subst::Lift { n: k, tail } => {
                if n < k {
                    let inner = lift_s(terms, k - n, tail);
                    return wk_s(terms, n, inner);
                }
                n -= k;
                rho = wk_s(terms, k, tail);
            }
            Subst::Strengthen { n: k, tail } => {
                if n < k {
                    return strengthen_s(terms, k - n, tail);
                }
                n -= k;
                rho = tail;
            }
        }
    }
}

/// A suffix of a [`crate::syntax_internal::TermSlice`].  The run lives in a
/// contiguous slab, so dropping a prefix is pointer arithmetic.
struct TermSliceTail;

impl TermSliceTail {
    fn of(r: crate::syntax_internal::TermSlice, n: u32) -> crate::syntax_internal::TermSlice {
        crate::syntax_internal::TermSlice {
            start: r.start + n,
            len: r.len - n,
        }
    }
}

/// `composeS ρ σ`.
///
/// Typing, unchanged from upstream: given `Γ ⊢ ρ : Δ` and `Δ ⊢ σ : Θ`, this is
/// `Γ ⊢ ρ∘σ : Θ`, and it satisfies
/// `applySubst (composeS ρ σ) = applySubst ρ . applySubst σ`.
pub fn compose_subst(terms: &mut Terms, tier: Tier, rho: SubstId, sgm: SubstId) -> SubstId {
    match (terms.subst(rho), terms.subst(sgm)) {
        (_, Subst::IdS) => rho,
        (Subst::IdS, _) => sgm,
        (_, Subst::EmptyS) => empty_s(terms),
        (_, Subst::Wk { n, tail }) => {
            let dropped = drop_s(terms, n, rho);
            compose_subst(terms, tier, dropped, tail)
        }
        (_, Subst::Cons { terms: run, tail }) => {
            let us: Vec<TermId> = terms.subst_run(run).to_vec();
            let us: Vec<TermId> = us
                .into_iter()
                .map(|u| apply_subst_term(terms, tier, rho, u))
                .collect();
            let tail = compose_subst(terms, tier, rho, tail);
            let run = terms.push_subst_run(&us);
            terms.push_subst(Subst::Cons { terms: run, tail })
        }
        (_, Subst::Lift { n: 0, tail }) => compose_subst(terms, tier, rho, tail),
        (_, Subst::Lift { n, tail }) => {
            // composeS rho (Lift n sgm) = lookupS rho 0 :# composeS (dropS 1 rho) (Lift (n-1) sgm)
            let head = lookup(terms, tier, rho, 0);
            let dropped = drop_s(terms, 1, rho);
            let inner_sgm = lift_s(terms, n - 1, tail);
            let rest = compose_subst(terms, tier, dropped, inner_sgm);
            cons_s(terms, head, rest)
        }
        (_, Subst::Strengthen { n, tail }) => {
            let inner = compose_subst(terms, tier, rho, tail);
            strengthen_s(terms, n, inner)
        }
    }
}

/// `lookupS ρ i` as a term, materialising the pending shift.
///
/// The shift accumulator lives in [`Terms::lookup_subst`] (Mikan's
/// `perf: fuse weakenings in lookupS`, §1.12), so no intermediate raised term
/// is built at each `Wk`/`Lift` layer; only the final answer is raised, and
/// only if it is not closed.
pub fn lookup(terms: &mut Terms, tier: Tier, rho: SubstId, i: u32) -> TermId {
    match terms.lookup_subst(rho, i) {
        SubstLookup::Var(j) => terms.var(tier, j, &[]),
        SubstLookup::Term { term, shift } => raise(terms, tier, shift, term),
    }
}

/* -------------------------------------------------------------------------- */
/* Raising                                                                    */
/* -------------------------------------------------------------------------- */

/// `raise n t`.
///
/// O(1) when `t` is closed, which §1.6 identifies as the majority case.
pub fn raise(terms: &mut Terms, tier: Tier, n: u32, t: TermId) -> TermId {
    if n == 0 || terms.is_closed(t) {
        return t;
    }
    let rho = raise_s(terms, n);
    apply_subst_term(terms, tier, rho, t)
}

/// `raiseFrom k n t`: raise, but leave the first `k` variables alone.
pub fn raise_from(terms: &mut Terms, tier: Tier, k: u32, n: u32, t: TermId) -> TermId {
    if n == 0 || terms.loose(t) <= k {
        return t;
    }
    let inner = raise_s(terms, n);
    let rho = lift_s(terms, k, inner);
    apply_subst_term(terms, tier, rho, t)
}

/// The largest `k` such that `rho` acts as the identity on every de Bruijn
/// index below `k`.
///
/// This is what turns §1.6's `applySubst (Lift k ρ) t` rule into a compare:
/// if `loose(t) <= identity_below(ρ)` then `t` is unchanged and is returned as
/// is.  Returns [`LOOSE_UNKNOWN`] for a substitution that is the identity
/// everywhere.
#[must_use]
pub fn identity_below(terms: &Terms, rho: SubstId) -> u32 {
    match terms.subst(rho) {
        Subst::IdS => LOOSE_UNKNOWN,
        Subst::Lift { n, tail } => {
            if identity_below(terms, tail) == LOOSE_UNKNOWN {
                // `Lift n IdS` is `IdS`.
                LOOSE_UNKNOWN
            } else {
                n
            }
        }
        _ => 0,
    }
}

/* -------------------------------------------------------------------------- */
/* The traversal                                                              */
/* -------------------------------------------------------------------------- */

/// `Subst`: things a substitution can be pushed through.
///
/// One of the two traits §2.1 keeps.  Implementors must respect the two
/// short-circuits — `IdS` and the [`identity_below`] bound — because the
/// callers rely on substitution being O(1) in the common case rather than
/// merely correct.
pub trait Subst_: Sized {
    /// `applySubst`.
    fn apply_subst(terms: &mut Terms, tier: Tier, rho: SubstId, x: Self) -> Self;
}

impl Subst_ for TermId {
    fn apply_subst(terms: &mut Terms, tier: Tier, rho: SubstId, x: Self) -> Self {
        apply_subst_term(terms, tier, rho, x)
    }
}
impl Subst_ for Type {
    fn apply_subst(terms: &mut Terms, tier: Tier, rho: SubstId, x: Self) -> Self {
        apply_subst_type(terms, tier, rho, x)
    }
}
impl Subst_ for SortId {
    fn apply_subst(terms: &mut Terms, tier: Tier, rho: SubstId, x: Self) -> Self {
        apply_subst_sort(terms, tier, rho, x)
    }
}
impl Subst_ for LevelId {
    fn apply_subst(terms: &mut Terms, tier: Tier, rho: SubstId, x: Self) -> Self {
        apply_subst_level(terms, tier, rho, x)
    }
}
impl Subst_ for Elim {
    fn apply_subst(terms: &mut Terms, tier: Tier, rho: SubstId, x: Self) -> Self {
        apply_subst_elim(terms, tier, rho, x)
    }
}
impl Subst_ for Telescope {
    fn apply_subst(terms: &mut Terms, tier: Tier, rho: SubstId, x: Self) -> Self {
        apply_subst_tele(terms, tier, rho, &x)
    }
}
impl<A: Subst_> Subst_ for Abs<A> {
    /// Going under a binder lifts the substitution — unless the binder is
    /// `NoAbs`, which introduces no variable and therefore does not.
    fn apply_subst(terms: &mut Terms, tier: Tier, rho: SubstId, x: Self) -> Self {
        let inner = match x.kind {
            AbsKind::Abs => lift_s(terms, 1, rho),
            AbsKind::NoAbs => rho,
        };
        Abs {
            name: x.name,
            kind: x.kind,
            body: A::apply_subst(terms, tier, inner, x.body),
        }
    }
}
impl<A: Subst_> Subst_ for Option<A> {
    fn apply_subst(terms: &mut Terms, tier: Tier, rho: SubstId, x: Self) -> Self {
        x.map(|a| A::apply_subst(terms, tier, rho, a))
    }
}
impl<A: Subst_ + Clone> Subst_ for Vec<A> {
    fn apply_subst(terms: &mut Terms, tier: Tier, rho: SubstId, x: Self) -> Self {
        x.into_iter()
            .map(|a| A::apply_subst(terms, tier, rho, a))
            .collect()
    }
}

/// `applySubst` on a term.
pub fn apply_subst_term(terms: &mut Terms, tier: Tier, rho: SubstId, t: TermId) -> TermId {
    // The two short-circuits of §1.6.  Both are one compare.
    if rho == SubstId::ID {
        return t;
    }
    let loose = terms.loose(t);
    if loose == 0 {
        // A closed term is unaffected by every substitution.
        return t;
    }
    if loose <= identity_below(terms, rho) {
        return t;
    }

    match terms.term(t) {
        Term::Var(i, _) => {
            let spine = subst_spine(terms, tier, rho, t);
            let head = lookup(terms, tier, rho, i);
            apply_elims(terms, tier, head, &spine)
        }
        Term::Lam(info, b) => {
            let b = Abs::<TermId>::apply_subst(terms, tier, rho, b);
            terms.lam(tier, info, b)
        }
        Term::Lit(_) => t,
        Term::Def(f, _) => {
            let spine = subst_spine(terms, tier, rho, t);
            terms.def(tier, f, &spine)
        }
        Term::Con(c, ci, _) => {
            let spine = subst_spine(terms, tier, rho, t);
            terms.con(tier, c, ci, &spine)
        }
        Term::Pi(d, cod) => {
            let d = apply_subst_dom(terms, tier, rho, d);
            let cod = Abs::<Type>::apply_subst(terms, tier, rho, cod);
            terms.pi(tier, d, cod)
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
            let spine = subst_spine(terms, tier, rho, t);
            terms.meta_v(tier, m, &spine)
        }
        Term::DontCare(u) => {
            let u = apply_subst_term(terms, tier, rho, u);
            terms.dont_care(tier, u)
        }
        Term::Dummy(k, _) => {
            let spine = subst_spine(terms, tier, rho, t);
            match k {
                crate::syntax_internal::DummyKind::DummyNamed(s) => terms.dummy(tier, s, &spine),
                crate::syntax_internal::DummyKind::DummyBrave(u) => {
                    let u = apply_subst_term(terms, tier, rho, u);
                    terms.dummy_brave(tier, u, &spine)
                }
            }
        }
    }
}

fn subst_spine(terms: &mut Terms, tier: Tier, rho: SubstId, t: TermId) -> Vec<Elim> {
    let es: Vec<Elim> = terms.spine(t).to_vec();
    es.into_iter()
        .map(|e| apply_subst_elim(terms, tier, rho, e))
        .collect()
}

/// `applySubst` on a type.
pub fn apply_subst_type(terms: &mut Terms, tier: Tier, rho: SubstId, t: Type) -> Type {
    Type {
        sort: apply_subst_sort(terms, tier, rho, t.sort),
        term: apply_subst_term(terms, tier, rho, t.term),
    }
}

/// `applySubst` on a sort.
pub fn apply_subst_sort(terms: &mut Terms, tier: Tier, rho: SubstId, s: SortId) -> SortId {
    if rho == SubstId::ID {
        return s;
    }
    let loose = terms.loose_sort(s);
    if loose == 0 || loose <= identity_below(terms, rho) {
        return s;
    }
    match terms.sort(s) {
        Sort::Univ(u, l) => {
            let l = apply_subst_level(terms, tier, rho, l);
            terms.univ_sort(tier, u, l)
        }
        Sort::Inf(..)
        | Sort::SizeUniv
        | Sort::LockUniv
        | Sort::LevelUniv
        | Sort::IntervalUniv
        | Sort::DummyS(_) => s,
        Sort::PiSort(d, s1, cod) => {
            let d = apply_subst_dom(terms, tier, rho, d);
            let s1 = apply_subst_sort(terms, tier, rho, s1);
            let cod = Abs::<SortId>::apply_subst(terms, tier, rho, cod);
            terms.pi_sort(tier, d, s1, cod)
        }
        Sort::FunSort(a, b) => {
            let a = apply_subst_sort(terms, tier, rho, a);
            let b = apply_subst_sort(terms, tier, rho, b);
            terms.fun_sort(tier, a, b)
        }
        Sort::UnivSort(a) => {
            let a = apply_subst_sort(terms, tier, rho, a);
            terms.univ_sort_of(tier, a)
        }
        Sort::MetaS(m, _) => {
            let es: Vec<Elim> = terms.sort_spine(s).to_vec();
            let es: Vec<Elim> = es
                .into_iter()
                .map(|e| apply_subst_elim(terms, tier, rho, e))
                .collect();
            terms.meta_s(tier, m, &es)
        }
        Sort::DefS(f, _) => {
            let es: Vec<Elim> = terms.sort_spine(s).to_vec();
            let es: Vec<Elim> = es
                .into_iter()
                .map(|e| apply_subst_elim(terms, tier, rho, e))
                .collect();
            terms.def_s(tier, f, &es)
        }
    }
}

/// `applySubst` on a level.
pub fn apply_subst_level(terms: &mut Terms, tier: Tier, rho: SubstId, l: LevelId) -> LevelId {
    if rho == SubstId::ID {
        return l;
    }
    let loose = terms.loose_level(l);
    if loose == 0 || loose <= identity_below(terms, rho) {
        return l;
    }
    let lv = terms.level(l);
    let ps: Vec<PlusLevel> = terms.level_plus(l).to_vec();
    let ps: Vec<PlusLevel> = ps
        .into_iter()
        .map(|p| PlusLevel {
            n: p.n,
            atom: apply_subst_term(terms, tier, rho, p.atom),
        })
        .collect();
    terms.max_level(tier, lv.constant, &ps)
}

/// `applySubst` on an elimination.
pub fn apply_subst_elim(terms: &mut Terms, tier: Tier, rho: SubstId, e: Elim) -> Elim {
    match e {
        Elim::Apply(i, t) => Elim::Apply(i, apply_subst_term(terms, tier, rho, t)),
        Elim::Proj(o, f) => Elim::Proj(o, f),
        Elim::IApply(x, y, r) => Elim::IApply(
            apply_subst_term(terms, tier, rho, x),
            apply_subst_term(terms, tier, rho, y),
            apply_subst_term(terms, tier, rho, r),
        ),
    }
}

/// `applySubst` on a domain.
///
/// # The `@rewrite` annotation
///
/// A `@rewrite` domain's `rewDomRew` is documented upstream as
///
/// > `Nothing` iff invalidated by a substitution.
///
/// so substituting through one carries the equation across and **drops the
/// directed rule**, which is exactly what makes `invalidRew`
/// ([`Terms::dom_rew_invalid`]) mean what it says.  Getting this wrong in
/// either direction is silent: keeping the rule would apply a rewrite rule
/// whose variables have moved, and dropping the whole annotation would lose
/// the fact that a rewrite was requested at all.
pub fn apply_subst_dom(terms: &mut Terms, tier: Tier, rho: SubstId, d: DomId) -> DomId {
    let dom = *terms.dom(d);
    if rho == SubstId::ID || terms.loose_dom(d) == 0 {
        return d;
    }
    let value = apply_subst_term(terms, tier, rho, dom.value);
    let sort = dom.sort.map(|s| apply_subst_sort(terms, tier, rho, s));
    let tactic = dom.tactic.map(|t| apply_subst_term(terms, tier, rho, t));
    let out = terms.alloc_dom(
        tier,
        Dom {
            info: dom.info,
            name: dom.name,
            is_finite: dom.is_finite,
            tactic,
            sort,
            value,
        },
    );
    if let Some(rew) = terms.dom_rew(d) {
        let eq = rew.eq.clone();
        let moved = RewDom {
            // The equation's own terms move with the substitution.
            eq: LocalEquation {
                context: eq.context,
                lhs: apply_subst_term(terms, tier, rho, eq.lhs),
                rhs: apply_subst_term(terms, tier, rho, eq.rhs),
                ty: apply_subst_type(terms, tier, rho, eq.ty),
            },
            // Invalidated: see the note above.
            rule: None,
        };
        terms.set_dom_rew(out, moved);
    }
    out
}

/// `applySubst` on a telescope.
///
/// Entry `j` lives under `j` binders, so it gets `liftS j rho`.  The `liftS`
/// normalisation in [`lift_s`] plus the [`identity_below`] short-circuit means
/// a telescope whose later entries do not mention the substituted variables is
/// mostly returned unchanged.
pub fn apply_subst_tele(terms: &mut Terms, tier: Tier, rho: SubstId, tel: &Telescope) -> Telescope {
    if rho == SubstId::ID {
        return tel.clone();
    }
    let mut out = Vec::with_capacity(tel.len());
    for (j, e) in tel.entries.iter().enumerate() {
        let lifted = lift_s(terms, j as u32, rho);
        out.push(TeleEntry {
            name: e.name,
            dom: apply_subst_dom(terms, tier, lifted, e.dom),
        });
    }
    Tele { entries: out }
}

/* -------------------------------------------------------------------------- */
/* Application                                                                */
/* -------------------------------------------------------------------------- */

/// `applyE`: extend a term's spine.
///
/// Only a head that already carries a spine can be extended in place; anything
/// else is a redex and must be reduced, which is the evaluator's job, not
/// substitution's.  §4 owns that; here we build the applied form and leave it
/// to `whnf`.
#[track_caller]
pub fn apply_elims(terms: &mut Terms, tier: Tier, t: TermId, es: &[Elim]) -> TermId {
    if es.is_empty() {
        return t;
    }
    match terms.term(t) {
        Term::Var(i, _) => {
            let mut spine = terms.spine(t).to_vec();
            spine.extend_from_slice(es);
            terms.var(tier, i, &spine)
        }
        Term::Def(f, _) => {
            let mut spine = terms.spine(t).to_vec();
            spine.extend_from_slice(es);
            terms.def(tier, f, &spine)
        }
        // `Con c ci args -> conApp __IMPOSSIBLE__ c ci args es`: a `Con`
        // eliminated by a projection is a *redex*, not a longer spine, and
        // `applyE` is where upstream contracts it.
        Term::Con(c, ci, _) => {
            let args: Vec<Elim> = terms.spine(t).to_vec();
            con_app(terms, tier, c, ci, &args, es)
        }
        Term::MetaV(m, _) => {
            let mut spine = terms.spine(t).to_vec();
            spine.extend_from_slice(es);
            terms.meta_v(tier, m, &spine)
        }
        Term::Dummy(k, _) => {
            let mut spine = terms.spine(t).to_vec();
            spine.extend_from_slice(es);
            match k {
                crate::syntax_internal::DummyKind::DummyNamed(s) => terms.dummy(tier, s, &spine),
                crate::syntax_internal::DummyKind::DummyBrave(u) => {
                    terms.dummy_brave(tier, u, &spine)
                }
            }
        }
        // A beta or projection redex.  `applyE` upstream reduces these on the
        // spot for `Lam`; we do the beta step here because it is pure and
        // because `absApp` is defined in terms of it, but everything else is
        // the evaluator's business.
        Term::Lam(_, b) => {
            let Some(arg) = es[0].is_apply() else {
                panic!("applyE: a Lam eliminated by a projection")
            };
            let reduced = abs_app(terms, tier, b, arg);
            apply_elims(terms, tier, reduced, &es[1..])
        }
        Term::DontCare(u) => {
            let inner = apply_elims(terms, tier, u, es);
            terms.dont_care(tier, inner)
        }
        Term::Lit(_) | Term::Pi(..) | Term::Sort(_) | Term::Level(_) => {
            panic!("applyE: {:?} cannot be eliminated", terms.term(t))
        }
    }
}

/// `conApp` (`TypeChecking/Substitute.hs` 125): apply a constructor to elims,
/// contracting a record-projection redex on the spot.
///
/// ```haskell
/// conApp fallback ch@(ConHead c _ _ fs) ci args topEs = go topEs where
///   go = \case
///     []            -> Con ch ci $! args ++! topEs
///     Apply{}  : es -> go es
///     IApply{} : es -> go es
///     Proj o f : es -> lookupProj fs args
///   lookupProj (fld:fs) (a:args)
///     | f == unArg fld = project fld a
///     | otherwise      = lookupProj fs args
///   lookupProj fs [] = lookupFromElims fs topEs
///   lookupProj [] _  = fieldNotFound
/// ```
///
/// This is not an optimisation.  A `Con` node's spine holds only `Apply` and
/// `IApply` — the arena asserts it — so appending a `Proj` to it, which is what
/// this used to do, builds a term the representation does not admit.  It went
/// unnoticed for as long as nothing could *make* one: the only way to get a
/// `Proj` into a substitution's path is `projDropParsApply`'s
/// `Lam i (Abs y (Var 0 [Proj o d]))`, and until
/// [`crate::rules::application::proj_drop_pars_apply`] landed nothing built
/// that.  Then `r .fst` with `r` a literal `mk a b` beta-reduces to exactly
/// `applyE (Con mk [a, b]) [Proj o fst]`.
///
/// # Deviations from the Haskell original
///
/// * **The field is located the way [`crate::reduce`]'s `project` locates it**
///   — the *last* `|fields|` applications of the spine, rather than upstream's
///   front-to-back lockstep walk of `fs` against `args`.  The two agree
///   whenever a `Con` spine holds exactly the fields, which is the invariant;
///   they differ if one carries leading parameters, and `reduce::project`'s
///   comment says this port allows that.  Having the two disagree would be
///   worse than either rule.
/// * **`relToDontCare fld (argToDontCare a)` is not applied** (upstream's issue
///   #2170 safeguard, which re-wraps an irrelevant field's value in
///   `DontCare`).  `reduce::project` does not apply it either, and
///   `--irrelevant-projections` is not ported; doing it in one of the two
///   places only would make them disagree.
/// * **`stuck`/`fieldNotFound` is not `__IMPOSSIBLE__`.**  Upstream passes
///   `__IMPOSSIBLE__` as `conApp`'s `fallback`, and gets there only when the
///   projection names no field of the constructor or the constructor has
///   fewer arguments than it has fields — both of which mean the term was
///   already ill typed.  Panicking on ill-typed input would turn a type error
///   into a crash, so this builds `Def f (Con … )` instead: the
///   projection-like spelling of the same elimination, with the `Proj` kept
///   out of the `Con` node's own spine so the arena invariant holds.
///
///   That spelling is *not* the one [`crate::reduce`] produces for a stuck
///   projection (it keeps `Con … [Proj …]` and retries), so the two can fail
///   to look equal.  The direction is over-rejection: a projection this port
///   builds has no clauses, so `Def f v` never reduces and can therefore only
///   ever be convertible with a syntactically identical `Def f v`.
fn con_app(
    terms: &mut Terms,
    tier: Tier,
    c: crate::syntax_internal::ConHeadId,
    ci: agda_syntax::common::ConOrigin,
    args: &[Elim],
    top_es: &[Elim],
) -> TermId {
    // `go`: the first `Proj` in `topEs`, if any.
    let Some(k) = top_es.iter().position(|e| e.is_proj().is_some()) else {
        let mut spine = args.to_vec();
        spine.extend_from_slice(top_es);
        return terms.con(tier, c, ci, &spine);
    };
    let (_, f) = top_es[k].is_proj().expect("found by position");

    // `lookupProj fs args`, falling through to `lookupFromElims fs topEs`: the
    // field may be in the constructor's stored spine or, for an under-applied
    // constructor, among the elims being applied now.
    let (nfields, idx) = {
        let ch = terms.con_head(c);
        (
            ch.fields.len(),
            ch.fields.iter().position(|a| *a.un_arg() == f),
        )
    };
    if let Some(idx) = idx {
        let mut applies: Vec<TermId> = args.iter().filter_map(|e| e.is_apply()).collect();
        applies.extend(top_es[..k].iter().filter_map(|e| e.is_apply()));
        if applies.len() >= nfields {
            let v = applies[applies.len() - nfields + idx];
            return apply_elims(terms, tier, v, &top_es[k + 1..]);
        }
    }

    // Stuck: keep the `Con` well formed and let the evaluator finish the job.
    let mut spine = args.to_vec();
    spine.extend_from_slice(&top_es[..k]);
    let head = terms.con(tier, c, ci, &spine);
    let ai = terms.intern_arg_info(agda_syntax::common::default_arg_info());
    let stuck = terms.def(tier, f, &[Elim::Apply(ai, head)]);
    apply_elims(terms, tier, stuck, &top_es[k + 1..])
}

/// `absApp`: instantiate a binder.
///
/// `absApp (Abs _ b) u = subst 0 u b` and `absApp (NoAbs _ b) _ = b`, the
/// latter for free — which is the whole reason the `Abs`/`NoAbs` distinction
/// is worth a flag bit.
pub fn abs_app(terms: &mut Terms, tier: Tier, b: Abs<TermId>, u: TermId) -> TermId {
    match b.kind {
        AbsKind::NoAbs => b.body,
        AbsKind::Abs => {
            let rho = singleton_s(terms, u);
            apply_subst_term(terms, tier, rho, b.body)
        }
    }
}

/// `absApp` at a [`Type`].
pub fn abs_app_ty(terms: &mut Terms, tier: Tier, b: Abs<Type>, u: TermId) -> Type {
    match b.kind {
        AbsKind::NoAbs => b.body,
        AbsKind::Abs => {
            let rho = singleton_s(terms, u);
            apply_subst_type(terms, tier, rho, b.body)
        }
    }
}

/// `lazyAbsApp`'s eager counterpart at a sort.
pub fn abs_app_sort(terms: &mut Terms, tier: Tier, b: Abs<SortId>, u: TermId) -> SortId {
    match b.kind {
        AbsKind::NoAbs => b.body,
        AbsKind::Abs => {
            let rho = singleton_s(terms, u);
            apply_subst_sort(terms, tier, rho, b.body)
        }
    }
}

/// The free-variable bound of a substitution's *result*, used to decide
/// whether a binder can be `NoAbs`.
///
/// `Abs` vs `NoAbs` is decidable in O(1) from the bound (§1.6), and this is
/// the helper that spells the decision out so that every binder-builder makes
/// it the same way.
#[must_use]
pub fn binder_kind(terms: &Terms, body: TermId) -> AbsKind {
    // `NoAbs x b` means `b` lives in the *outer* context, i.e. mentions no
    // variable 0.  A body whose bound is 0 mentions nothing at all, so it can
    // be stored as `NoAbs` after strengthening by one.  A body that does
    // mention variable 0 cannot.
    if terms.loose(body) == 0 {
        AbsKind::NoAbs
    } else {
        AbsKind::Abs
    }
}

/// Join, re-exported so callers do not have to reach into the arena module.
#[inline]
#[must_use]
pub fn loose_max(a: u32, b: u32) -> u32 {
    loose_join(a, b)
}

/// Under-a-binder bound, likewise.
#[inline]
#[must_use]
pub fn loose_pop(a: u32) -> u32 {
    loose_under_binder(a)
}

#[cfg(test)]
mod tests {
    use super::*;
    use agda_syntax::common::default_arg_info;
    use agda_utils::Symbol;

    fn setup() -> (Terms, crate::syntax_internal::ArgInfoId) {
        let mut t = Terms::new();
        let i = t.intern_arg_info(default_arg_info());
        (t, i)
    }

    fn sym(i: u32) -> Symbol {
        Symbol::from_index(i)
    }

    #[test]
    fn id_subst_is_free_and_short_circuits() {
        let (mut t, i) = setup();
        let v = t.var(Tier::Scratch, 2, &[]);
        let app = t.def(
            Tier::Scratch,
            crate::syntax_internal::QNameId(0),
            &[Elim::Apply(i, v)],
        );
        let before = t.node_counts().1;
        assert_eq!(apply_subst_term(&mut t, Tier::Scratch, id_s(), app), app);
        assert_eq!(
            t.node_counts().1,
            before,
            "applySubst IdS must not allocate"
        );
    }

    #[test]
    fn raising_a_closed_term_is_the_identity() {
        let (mut t, i) = setup();
        let v0 = t.var(Tier::Persistent, 0, &[]);
        let id = t.lam(Tier::Persistent, i, Abs::abs(sym(0), v0));
        assert!(t.is_closed(id));
        let before = t.node_counts().0;
        assert_eq!(raise(&mut t, Tier::Persistent, 7, id), id);
        assert_eq!(
            t.node_counts().0,
            before,
            "raising a closed term must not allocate"
        );
    }

    #[test]
    fn raise_shifts_free_variables() {
        let (mut t, _) = setup();
        let v0 = t.var(Tier::Scratch, 0, &[]);
        let r = raise(&mut t, Tier::Scratch, 3, v0);
        match t.term(r) {
            Term::Var(i, es) => {
                assert_eq!(i, 3);
                assert!(es.is_empty());
            }
            other => panic!("expected Var 3, got {other:?}"),
        }
        assert_eq!(t.loose(r), 4);
    }

    /// §1.6: `applySubst (Lift k ρ) t` is the identity when `loose(t) <= k`.
    #[test]
    fn lift_short_circuits_below_the_bound() {
        let (mut t, _) = setup();
        let v0 = t.var(Tier::Scratch, 0, &[]);
        let v5 = t.var(Tier::Scratch, 5, &[]);
        let rho = parallel_s(&mut t, &[v5]);
        let lifted = lift_s(&mut t, 3, rho);
        assert_eq!(identity_below(&t, lifted), 3);
        // variable 0 is below the lift, so it is untouched
        let before = t.node_counts().1;
        assert_eq!(apply_subst_term(&mut t, Tier::Scratch, lifted, v0), v0);
        assert_eq!(t.node_counts().1, before);
        // variable 4 is not
        let v4 = t.var(Tier::Scratch, 4, &[]);
        let out = apply_subst_term(&mut t, Tier::Scratch, lifted, v4);
        assert_ne!(out, v4);
    }

    #[test]
    fn lift_of_identity_is_identity() {
        let (mut t, _) = setup();
        assert_eq!(lift_s(&mut t, 4, id_s()), id_s());
        assert_eq!(identity_below(&t, id_s()), LOOSE_UNKNOWN);
    }

    #[test]
    fn weakenings_fuse() {
        let (mut t, _) = setup();
        let a = raise_s(&mut t, 2);
        let b = wk_s(&mut t, 3, a);
        // Wk 3 (Wk 2 IdS) collapses to Wk 5 IdS, so the lookup is one step.
        assert_eq!(t.subst(b), Subst::Wk { n: 5, tail: SubstId::ID });
        assert_eq!(t.lookup_subst(b, 1), SubstLookup::Var(6));
    }

    /// `parallelS` over an n-entry telescope is **one** node and one run, not
    /// n cons cells.  §1.7.
    #[test]
    fn parallel_subst_is_one_node_per_telescope() {
        let (mut t, _) = setup();
        let us: Vec<TermId> = (0..40).map(|k| t.var(Tier::Scratch, k, &[])).collect();
        let rho = parallel_s(&mut t, &us);
        match t.subst(rho) {
            Subst::Cons { terms: run, tail } => {
                assert_eq!(run.len, 40, "the whole telescope is one run");
                assert_eq!(tail, SubstId::ID);
            }
            other => panic!("expected one Cons run, got {other:?}"),
        }
        // and a lookup inside the run is index arithmetic
        assert_eq!(
            t.lookup_subst(rho, 37),
            SubstLookup::Term {
                term: us[37],
                shift: 0
            }
        );
    }

    #[test]
    fn parallel_subst_substitutes_positionally() {
        let (mut t, _) = setup();
        let a = t.var(Tier::Scratch, 10, &[]);
        let b = t.var(Tier::Scratch, 11, &[]);
        let rho = parallel_s(&mut t, &[a, b]);
        let v0 = t.var(Tier::Scratch, 0, &[]);
        let v1 = t.var(Tier::Scratch, 1, &[]);
        assert_eq!(apply_subst_term(&mut t, Tier::Scratch, rho, v0), a);
        assert_eq!(apply_subst_term(&mut t, Tier::Scratch, rho, v1), b);
        // Past the run the `IdS` tail resumes counting at zero, so variable 2
        // *strengthens* to variable 0 — `parallelS us = us ++# idS` eliminates
        // exactly `|us|` binders and is not the identity above them.
        let v2 = t.var(Tier::Scratch, 2, &[]);
        let out = apply_subst_term(&mut t, Tier::Scratch, rho, v2);
        match t.term(out) {
            Term::Var(k, _) => assert_eq!(k, 0),
            other => panic!("expected Var 0, got {other:?}"),
        }
    }

    /// `absApp (NoAbs _ b) u = b`, with no substitution at all.  That saving
    /// is the entire reason the distinction is stored.
    #[test]
    fn no_abs_application_is_free() {
        let (mut t, _) = setup();
        let body = t.var(Tier::Scratch, 4, &[]);
        let u = t.var(Tier::Scratch, 9, &[]);
        let before = t.node_counts().1;
        assert_eq!(
            abs_app(&mut t, Tier::Scratch, Abs::no_abs(sym(0), body), u),
            body
        );
        assert_eq!(t.node_counts().1, before);
    }

    #[test]
    fn beta_reduction_substitutes_and_strengthens() {
        let (mut t, i) = setup();
        // (\x -> x) u  ==>  u
        let v0 = t.var(Tier::Scratch, 0, &[]);
        let u = t.var(Tier::Scratch, 7, &[]);
        let out = abs_app(&mut t, Tier::Scratch, Abs::abs(sym(0), v0), u);
        assert_eq!(out, u);
        // (\x -> y) u  ==>  y, with y's index strengthened by one
        let v1 = t.var(Tier::Scratch, 1, &[]);
        let out = abs_app(&mut t, Tier::Scratch, Abs::abs(sym(0), v1), u);
        match t.term(out) {
            Term::Var(k, _) => assert_eq!(k, 0, "the binder was consumed, so y drops to 0"),
            other => panic!("expected Var 0, got {other:?}"),
        }
        let _ = i;
    }

    #[test]
    fn beta_through_apply_elims() {
        let (mut t, i) = setup();
        let v0 = t.var(Tier::Scratch, 0, &[]);
        let idf = t.lam(Tier::Scratch, i, Abs::abs(sym(0), v0));
        let u = t.var(Tier::Scratch, 3, &[]);
        let out = apply_elims(&mut t, Tier::Scratch, idf, &[Elim::Apply(i, u)]);
        assert_eq!(out, u);
    }

    #[test]
    fn substitution_goes_under_binders() {
        let (mut t, i) = setup();
        // \y -> x   with x = variable 0 of the outer context, i.e. 1 inside
        let v1 = t.var(Tier::Scratch, 1, &[]);
        let body = t.lam(Tier::Scratch, i, Abs::abs(sym(1), v1));
        // substitute `u` (a closed-ish variable 9) for x
        let u = t.var(Tier::Scratch, 9, &[]);
        let rho = parallel_s(&mut t, &[u]);
        let out = apply_subst_term(&mut t, Tier::Scratch, rho, body);
        match t.term(out) {
            Term::Lam(_, b) => match t.term(b.body) {
                // `u` was raised by one when it went under the binder
                Term::Var(k, _) => assert_eq!(k, 10),
                other => panic!("expected Var 10, got {other:?}"),
            },
            other => panic!("expected Lam, got {other:?}"),
        }
    }

    #[test]
    fn substitution_rebuilds_spines() {
        let (mut t, i) = setup();
        let v0 = t.var(Tier::Scratch, 0, &[]);
        let f = crate::syntax_internal::QNameId(1);
        let app = t.def(Tier::Scratch, f, &[Elim::Apply(i, v0), Elim::Apply(i, v0)]);
        let u = t.var(Tier::Scratch, 6, &[]);
        let rho = parallel_s(&mut t, &[u]);
        let out = apply_subst_term(&mut t, Tier::Scratch, rho, app);
        let es = t.spine(out).to_vec();
        assert_eq!(es, vec![Elim::Apply(i, u), Elim::Apply(i, u)]);
    }

    /// `applySubst (composeS ρ σ) = applySubst ρ . applySubst σ`, the equation
    /// upstream's `composeS` doc comment states.
    #[test]
    fn compose_agrees_with_sequential_application() {
        let (mut t, i) = setup();
        let a = t.var(Tier::Scratch, 4, &[]);
        let b = t.var(Tier::Scratch, 5, &[]);
        let sgm = parallel_s(&mut t, &[a, b]);
        let c = t.var(Tier::Scratch, 8, &[]);
        let rho = parallel_s(&mut t, &[c]);

        let f = crate::syntax_internal::QNameId(2);
        for idx in 0..3u32 {
            let v = t.var(Tier::Scratch, idx, &[]);
            let subject = t.def(Tier::Scratch, f, &[Elim::Apply(i, v)]);

            let stepwise = {
                let x = apply_subst_term(&mut t, Tier::Scratch, sgm, subject);
                apply_subst_term(&mut t, Tier::Scratch, rho, x)
            };
            let composed = {
                let rs = compose_subst(&mut t, Tier::Scratch, rho, sgm);
                apply_subst_term(&mut t, Tier::Scratch, rs, subject)
            };
            // Compare the promoted forms: the scratch tier does not intern, so
            // structural equality has to go through the persistent tier.
            let l = t.promote(stepwise);
            let r = t.promote(composed);
            assert_eq!(l.get(), r.get(), "composeS disagreed at variable {idx}");
        }
    }

    #[test]
    fn compose_with_identity_is_the_other_side() {
        let (mut t, _) = setup();
        let a = t.var(Tier::Scratch, 4, &[]);
        let rho = parallel_s(&mut t, &[a]);
        assert_eq!(compose_subst(&mut t, Tier::Scratch, rho, id_s()), rho);
        assert_eq!(compose_subst(&mut t, Tier::Scratch, id_s(), rho), rho);
    }

    #[test]
    fn drop_s_skips_entries() {
        let (mut t, _) = setup();
        let us: Vec<TermId> = (10..14).map(|k| t.var(Tier::Scratch, k, &[])).collect();
        let rho = parallel_s(&mut t, &us);
        let d = drop_s(&mut t, 2, rho);
        assert_eq!(
            t.lookup_subst(d, 0),
            SubstLookup::Term {
                term: us[2],
                shift: 0
            }
        );
        // dropping the whole run leaves the tail
        let d = drop_s(&mut t, 4, rho);
        assert_eq!(t.lookup_subst(d, 0), SubstLookup::Var(0));
    }

    #[test]
    fn binder_kind_is_decided_in_constant_time() {
        let (mut t, _) = setup();
        let v0 = t.var(Tier::Scratch, 0, &[]);
        // A body that mentions variable 0 needs a real binder.
        assert_eq!(binder_kind(&t, v0), AbsKind::Abs);
        // A closed body does not.
        let l = t.closed_level(Tier::Scratch, 0);
        let s = t.univ_sort(Tier::Scratch, crate::syntax_internal::Univ::UType, l);
        let closed = t.sort_term(Tier::Scratch, s);
        assert_eq!(binder_kind(&t, closed), AbsKind::NoAbs);
    }

    #[test]
    fn telescope_substitution_lifts_per_entry() {
        let (mut t, i) = setup();
        let l = t.closed_level(Tier::Scratch, 0);
        let s = t.univ_sort(Tier::Scratch, crate::syntax_internal::Univ::UType, l);
        // Two entries, the second mentioning variable 0 (the first entry's var)
        // and variable 1 (an outer variable).
        let v0 = t.var(Tier::Scratch, 0, &[]);
        let v1 = t.var(Tier::Scratch, 1, &[]);
        let mk = |value: TermId| Dom {
            info: i,
            name: crate::syntax_internal::NamedNameId::NONE,
            is_finite: false,
            tactic: None,
            sort: Some(s),
            value,
        };
        let d0 = {
            let d = mk(v0);
            t.alloc_dom(Tier::Scratch, d)
        };
        let d1 = {
            let d = mk(v1);
            t.alloc_dom(Tier::Scratch, d)
        };
        let tel = Tele {
            entries: vec![
                TeleEntry {
                    name: sym(0),
                    dom: d0,
                },
                TeleEntry {
                    name: sym(1),
                    dom: d1,
                },
            ],
        };
        // Substitute for the outer variable 0.
        let u = t.var(Tier::Scratch, 20, &[]);
        let rho = parallel_s(&mut t, &[u]);
        let out = apply_subst_tele(&mut t, Tier::Scratch, rho, &tel);
        // Entry 0 saw `rho`, so its `Var 0` became `u`.
        assert_eq!(t.dom(out.entries[0].dom).value, u);
        // Entry 1 saw `liftS 1 rho`, so its `Var 1` became `raise 1 u`.
        match t.term(t.dom(out.entries[1].dom).value) {
            Term::Var(k, _) => assert_eq!(k, 21, "the substituted term is raised past the binder"),
            other => panic!("expected Var 21, got {other:?}"),
        }
    }

    /// Substitution must not turn a scratch term into a persistent one behind
    /// the caller's back, nor the reverse: the tier is an explicit argument
    /// exactly so that the §1.5 discipline stays visible at the call site.
    #[test]
    fn substitution_respects_the_requested_tier() {
        let (mut t, _) = setup();
        let v0 = t.var(Tier::Persistent, 0, &[]);
        let u = t.var(Tier::Persistent, 9, &[]);
        let rho = parallel_s(&mut t, &[u]);
        let out = apply_subst_term(&mut t, Tier::Scratch, rho, v0);
        // The result is `u` itself, which is persistent — substitution returns
        // subterms unchanged where it can, and that is always sound because
        // persistent ids are valid everywhere.
        assert!(!out.is_scratch());
        t.audit_persistent_tier();
    }

    /// Substituting through a `@rewrite` domain must carry the equation across
    /// and **invalidate the directed rule**, which is what upstream's
    /// "`Nothing` iff invalidated by a substitution" means and what
    /// `invalidRew` tests for.
    #[test]
    fn substitution_invalidates_a_rewrite_domains_rule() {
        let (mut t, i) = setup();
        let l = t.closed_level(Tier::Scratch, 0);
        let s = t.univ_sort(Tier::Scratch, crate::syntax_internal::Univ::UType, l);
        let v0 = t.var(Tier::Scratch, 0, &[]);
        let ty = Type { sort: s, term: v0 };
        let d = t.alloc_dom(
            Tier::Scratch,
            Dom {
                info: i,
                name: crate::syntax_internal::NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(s),
                value: v0,
            },
        );
        t.set_dom_rew(
            d,
            RewDom {
                eq: LocalEquation {
                    context: Tele::empty(),
                    lhs: v0,
                    rhs: v0,
                    ty,
                },
                rule: Some(crate::syntax_internal::RewriteRuleId(7)),
            },
        );
        assert!(!t.dom_rew_invalid(d), "the rule starts out valid");

        let u = t.var(Tier::Scratch, 12, &[]);
        let rho = parallel_s(&mut t, &[u]);
        let d2 = apply_subst_dom(&mut t, Tier::Scratch, rho, d);
        assert_ne!(d2, d);

        // The annotation survives ...
        let rew = t.dom_rew(d2).expect("the @rewrite annotation must survive");
        // ... with its equation substituted ...
        assert_eq!(rew.eq.lhs, u);
        assert_eq!(rew.eq.rhs, u);
        // ... and its rule dropped.
        assert!(
            rew.rule.is_none(),
            "the directed rule must be invalidated by the substitution"
        );
        assert!(t.dom_rew_invalid(d2));
    }

    /// An ordinary domain pays nothing for the `@rewrite` side table.
    #[test]
    fn ordinary_domains_have_no_rewrite_entry() {
        let (mut t, i) = setup();
        let l = t.closed_level(Tier::Persistent, 0);
        let s = t.univ_sort(Tier::Persistent, crate::syntax_internal::Univ::UType, l);
        let value = t.sort_term(Tier::Persistent, s);
        let d = t.alloc_dom(
            Tier::Persistent,
            Dom {
                info: i,
                name: crate::syntax_internal::NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(s),
                value,
            },
        );
        assert!(t.dom_rew(d).is_none());
        assert!(!t.dom_rew_invalid(d), "no annotation is not an invalid one");
        assert_eq!(t.rew_dom_count(), 0);
        // And the record itself did not grow to make room for it.
        assert_eq!(std::mem::size_of::<Dom>(), 24);
    }
}
