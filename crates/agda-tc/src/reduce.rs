//! `Agda.TypeChecking.Reduce`: the one evaluator.
//!
//! `docs/TYPECHECKER-DESIGN.md` §4.  Upstream has two reducers — `Reduce.hs`
//! and the 1477-line `Reduce/Fast.hs` — and §4.1 argues at length that porting
//! both is the liability not to inherit.  This module is the single
//! explicit-stack abstract machine that replaces them.
//!
//! # Map to the Haskell
//!
//! | upstream | here |
//! |---|---|
//! | `instantiate'` | [`instantiate`] — follow meta links only, no reduction |
//! | `reduceB' / reduce'` | [`whnf`] |
//! | `normalise'` | [`normalise`] |
//! | `Reduce/Fast.hs`'s `AM` | [`Machine`], private |
//! | `unfoldDefinitionStep`'s permission test | [`may_unfold`] — **the only copy** (§4.4) |
//! | `match'` / `runAM'`'s `Match` | [`Focus::Match`], one implementation |
//! | `MaybeReduced` | [`Slot::reduced`] |
//!
//! # The machine (§4.2)
//!
//! Three focus states and one control stack:
//!
//! * [`Focus::Eval`] — an unevaluated closure: a term, an environment of
//!   thunks, and a spine.
//! * [`Focus::Value`] — a weak-head normal form, already decoded to a
//!   [`TermId`], with the reason it stopped.
//! * [`Focus::Match`] — walking a definition's case tree against a spine.
//!
//! Points carried over from `Fast.hs` verbatim because they are measured
//! wins: `BlackHole` on force (a reduction loop becomes an error, not a
//! hang — which is also what §6 wants), batched `UpdateThunk`, `MaybeReduced`
//! on every spine slot, and the literal/constructor duality for naturals.
//!
//! Everything the machine allocates goes in the **scratch** tier, so a
//! reduction that makes a million dead nodes costs one
//! [`Terms::truncate_scratch`].  [`whnf_promoting`] makes that explicit:
//! mark, reduce, promote the single survivor, truncate.
//!
//! # Deviations from §4.2's sketch, and why
//!
//! * **The environment is a cons list, not `(start, len)` into a slab.**  §4.2
//!   proposes `envs: Vec<ThunkId>` with `EnvId = (start, len)`.  Extending an
//!   environment under a binder is then O(n) copying and it happens once per
//!   beta step; a cons list in a `Vec` shares tails and is O(1).  Both are
//!   arena-index-only, so `#![forbid(unsafe_code)]` is untouched.
//! * **The spine is a `SmallVec` per closure, not a range into one slab.**
//!   Case-tree matching *splices* a constructor's arguments into the middle of
//!   the spine and must keep the pre-splice spine alive for the catch-all
//!   stack, which a single bump-allocated slab cannot express without copying
//!   anyway.
//! * **`Frame::Case` does not exist; [`Frame::CaseArg`] does.**  The only
//!   reason matching ever has to suspend is that it needs a spine argument in
//!   whnf, so that is exactly what the frame records.  This is the frame that
//!   keeps `f (f (f (f ...)))` off the Rust stack.
//! * **The case tree is a boxed tree behind an `Rc`, not a `CCId` node
//!   arena.**  §4.3 says the trees "live in a per-signature arena addressed by
//!   `CCId(u32)`"; the `compiled_clause` module that actually landed made
//!   `CompiledClauses` recursive-with-`Box`, so a `CCId` names a whole tree.
//!   The machine therefore navigates by a [`Path`] from the root rather than
//!   by child ids.
//!
//! # What is stubbed
//!
//! * **Primitives** (`primitive.rs`, §5) — a `Primitive` definition with a
//!   compiled case tree reduces like a function; one without is neutral.  No
//!   `primNatPlus`, no `primForce`, no `hcomp`.
//! * **Rewrite rules** — [`TCState::rewrite_rules`] is not consulted.
//! * **Records** (`records.rs`, §5) — eta-expansion at a
//!   [`Case::eta_branch`] is implemented from the `ConHead`'s field list,
//!   which is all the machine needs; `etaContractRecord` is not here.  The
//!   branches themselves are produced by
//!   [`crate::compiled_clause::compile_clauses`]' record-pattern translation,
//!   which until it landed meant nothing ever reached this rule.
//! * **`reduceIApply`** (§4.5) — ported as [`Machine::iapply_endpoint`]; the
//!   interval argument's blocker is not propagated into a stuck result.
//! * **Literal/constructor duality for naturals** is *implemented* but inert
//!   until something says which `QName` is `zero` and which is `suc`:
//!   `Monad/Builtin.hs` is unported, so there is no builtin table to ask.
//!   Call [`TCState::set_nat_constructors`] and the rule switches on; the
//!   tests do exactly that.

use crate::compiled_clause::{CCDone, Case, CompiledClauses};
use crate::monad::base::{
    AbstractMode, AllowedReductions, BudgetErrorData, DepthErrorData, MetaInstantiation,
    ReduceDefs, TCErr, TCM,
};
use crate::monad::state::{CCId, Defn, Definition, FunctionFlags, InstantiationId, IsOpaque};
use crate::monad::Tc;
use crate::primitive::cubical as cub;
use crate::primitive::cubical::base::{KanOperation, TermPosition};
use crate::substitute::{apply_elims, apply_subst_term, binder_kind, cons_s, id_s, parallel_s, wk_s};
use crate::syntax_internal::{
    Abs, AbsKind, ArgInfoId, Blocked, Blocker, ConHeadId, DummyKind, Elim, NotBlocked, QNameId,
    Sort, SortId, SubstId, Term, TermId, Terms, Tier,
};
use agda_syntax::common::ProjOrigin;
use agda_syntax::literal::Literal;
use num_bigint::BigInt;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::rc::Rc;

/* -------------------------------------------------------------------------- */
/* §4.6: the caches upstream cannot have                                      */
/* -------------------------------------------------------------------------- */

/// The whnf memo table (§4.6), plus the counters §6.2 asks to report.
///
/// Keyed on *persistent* (interned) [`TermId`]s only, because only those have
/// canonical identity — a scratch id is a bump-allocated address, and two
/// structurally equal scratch terms get different ids.  That is also the whole
/// argument for interning: it is what turns "the same `isEquiv` subterm
/// reduced in a thousand different problems" into a thousand hits.
///
/// Invalidation is by generation, per §4.6.  Every meta assignment and every
/// signature change bumps [`crate::monad::state::TCState::reduce_generation`],
/// and the table is dropped wholesale when the generation moves.  Dropping
/// beats per-entry validation here, because a meta assignment invalidates
/// almost everything anyway and per-entry stamps cost a word per entry
/// forever.
#[derive(Debug)]
pub struct ReduceCache {
    map: FxHashMap<(TermId, u16), CacheEntry>,
    generation: u64,
    /// The flat size bound; see [`ReduceCache::insert`].
    capacity: usize,
    /// Which `QName` is `zero` and which is `suc`, once something knows.
    nat: Option<(QNameId, QNameId)>,
    hits: u64,
    misses: u64,
    evictions: u64,
}

/// Entries.  At ~56 bytes each this is ~14 MB, which is nothing against the
/// 9.69 GiB peak this evaluator exists to beat, and small enough that the
/// table itself never becomes the problem.
const DEFAULT_CACHE_CAPACITY: usize = 1 << 18;

impl Default for ReduceCache {
    fn default() -> Self {
        ReduceCache {
            map: FxHashMap::default(),
            generation: 0,
            capacity: DEFAULT_CACHE_CAPACITY,
            nat: None,
            hits: 0,
            misses: 0,
            evictions: 0,
        }
    }
}

#[derive(Clone, Debug)]
struct CacheEntry {
    value: TermId,
    blocker: Blocker,
    why: NotBlocked,
}

/// The §6.2 counters.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct CacheStats {
    pub hits: u64,
    pub misses: u64,
    /// Whole-table drops caused by a generation change.
    pub evictions: u64,
    pub live: usize,
}

impl ReduceCache {
    fn sync(&mut self, generation: u64) {
        if self.generation != generation {
            if !self.map.is_empty() {
                self.evictions += 1;
                self.map.clear();
            }
            self.generation = generation;
        }
    }

    fn lookup(&mut self, generation: u64, key: (TermId, u16)) -> Option<Blocked<TermId>> {
        self.sync(generation);
        match self.map.get(&key) {
            Some(e) => {
                self.hits += 1;
                Some(if e.blocker.is_always() {
                    Blocked::NotBlocked(e.why, e.value)
                } else {
                    Blocked::Blocked(e.blocker.clone(), e.value)
                })
            }
            None => {
                self.misses += 1;
                None
            }
        }
    }

    fn insert(&mut self, generation: u64, key: (TermId, u16), v: &Blocked<TermId>) {
        self.sync(generation);
        // §4.6 specifies invalidation but not a size bound, and it needs one:
        // every *distinct* persistent term that is ever reduced earns an
        // entry, so a linear recursion such as `plus n 0` inserts `n` of them
        // and hits none.  Measured at n = 20000: 20001 inserts, 0 hits.
        //
        // A flat cap with a wholesale drop is the crudest policy that is
        // bounded; a real one (LRU, or "only cache terms above a size
        // threshold") wants measurements on a real library first, so this is
        // deliberately dumb and deliberately visible in `CacheStats`.
        if self.map.len() >= self.capacity {
            self.evictions += 1;
            self.map.clear();
        }
        let e = match v {
            Blocked::Blocked(b, t) => CacheEntry {
                value: *t,
                blocker: b.clone(),
                why: NotBlocked::ReallyNotBlocked,
            },
            Blocked::NotBlocked(w, t) => CacheEntry {
                value: *t,
                blocker: Blocker::always(),
                why: *w,
            },
        };
        self.map.insert(key, e);
    }

    pub fn stats(&self) -> CacheStats {
        CacheStats {
            hits: self.hits,
            misses: self.misses,
            evictions: self.evictions,
            live: self.map.len(),
        }
    }

    /// Tell the evaluator which constructors are `zero` and `suc`, enabling
    /// §4.2's literal/constructor duality.
    pub fn set_nat_constructors(&mut self, zero: QNameId, suc: QNameId) {
        self.nat = Some((zero, suc));
    }

    pub fn nat_constructors(&self) -> Option<(QNameId, QNameId)> {
        self.nat
    }

    /// The flat size bound.  Lowering it drops the table.
    pub fn set_capacity(&mut self, n: usize) {
        self.capacity = n.max(1);
        if self.map.len() >= self.capacity {
            self.evictions += 1;
            self.map.clear();
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Entry points                                                               */
/* -------------------------------------------------------------------------- */

const MAX_META_CHAIN: usize = 1000;

/// `instantiate'`: follow instantiated metavariable links, and nothing else.
///
/// No delta, no iota.  The specification is
/// [`MetaStore::instantiation_spec`](crate::monad::state::MetaStore::instantiation_spec):
/// it must handle under- *and* over-application, which is the part that only
/// shows up on eta-expanded record metas.
pub fn instantiate(tc: &mut Tc<'_>, t: TermId) -> TCM<TermId> {
    let mut t = t;
    for _ in 0..MAX_META_CHAIN {
        let Term::MetaV(m, _) = tc.st.terms.term(t) else {
            return Ok(t);
        };
        let MetaInstantiation::InstV(id) = tc.st.meta(m).instantiation.clone() else {
            return Ok(t);
        };
        let es: SmallVec<[Elim; 6]> = tc.st.terms.spine(t).to_vec().into();
        t = expand_instantiation(tc, id, &es)?;
    }
    Err(TCErr::DepthExceeded(Box::new(DepthErrorData {
        what: "metavariable instantiation chain",
        limit: MAX_META_CHAIN as u32,
        call: tc.env.call.clone(),
    })))
}

/// `instance Instantiate Sort`: follow instantiated *sort* metavariables.
///
/// The sort counterpart of [`instantiate`], and, like it, no delta and no iota.
/// A `MetaS` is re-read as the term `MetaV`, instantiated there — which is
/// where the instantiation table lives — and read back as a sort.
///
/// # Why this has to exist separately
///
/// [`instantiate`] is term-shaped, so nothing was following a solved `MetaS`
/// link. `Occurs` is the caller that makes that fatal rather than merely
/// incomplete: `metaCheck`'s "meta is already solved" arm blocks on that meta,
/// `updateBlocker` rewrites a blocker on a solved meta to `alwaysUnblock`, and
/// an always-blocked constraint is re-queued *awake*, so the solver retries the
/// same violation for ever.  See the comment in
/// [`crate::meta_vars::occurs`]'s `step_sort`.
pub fn instantiate_sort(tc: &mut Tc<'_>, s: SortId) -> TCM<SortId> {
    let Sort::MetaS(m, _) = tc.st.terms.sort(s) else {
        return Ok(s);
    };
    let es: SmallVec<[Elim; 6]> = tc.st.terms.sort_spine(s).to_vec().into();
    let t = tc.st.terms.meta_v(Tier::Scratch, m, &es);
    let t = instantiate(tc, t)?;
    Ok(match tc.st.terms.term(t) {
        Term::Sort(s2) => s2,
        Term::MetaV(m2, _) if m2 != m => {
            let es2: SmallVec<[Elim; 6]> = tc.st.terms.spine(t).to_vec().into();
            tc.st.terms.meta_s(Tier::Scratch, m2, &es2)
        }
        Term::Def(d, _) => {
            let es2: SmallVec<[Elim; 6]> = tc.st.terms.spine(t).to_vec().into();
            tc.st.terms.def_s(Tier::Scratch, d, &es2)
        }
        // Upstream has `__IMPOSSIBLE__` here.  Returning the sort unchanged is
        // the conservative reading: it is what the caller saw before this
        // function existed, so a surprise cannot turn into a wrong answer.
        _ => s,
    })
}

/// `reduceB'`: weak-head normalise, reporting what blocked (§4.5).
///
/// The result lives in the **scratch** tier unless it came out of the cache.
/// Callers that need it to survive a `reclaim_scratch` want
/// [`whnf_promoting`].
pub fn whnf(tc: &mut Tc<'_>, t: TermId) -> TCM<Blocked<TermId>> {
    let allowed = tc.env.allowed_reductions;
    whnf_with(tc, t, allowed)
}

/// [`whnf`] with an explicit [`AllowedReductions`] rather than the
/// environment's (§4.4).
pub fn whnf_with(tc: &mut Tc<'_>, t: TermId, allowed: AllowedReductions) -> TCM<Blocked<TermId>> {
    // §4.6's cheap probe first.  Only persistent ids have the canonical
    // identity that makes a memo table sound.
    let cacheable = !t.is_scratch();
    let key = (t, allowed.0);
    if cacheable {
        let gen = tc.st.reduce_generation();
        if let Some(hit) = tc.st.reduce_cache_mut().lookup(gen, key) {
            return Ok(hit);
        }
    }
    let res = tc.scoped(
        |e| e.allowed_reductions = allowed,
        |tc| Machine::new().run(tc, t),
    )?;
    if cacheable {
        // Promote only survivors (§1.5): the whole intermediate graph stays in
        // scratch and dies at the next truncate, but a cached value has to
        // outlive that, so it is hash-consed on the way into the table.
        let value = tc.st.terms.promote(*res.value()).get();
        let res = res.map(|_| value);
        let gen = tc.st.reduce_generation();
        tc.st.reduce_cache_mut().insert(gen, key, &res);
        return Ok(res);
    }
    Ok(res)
}

/// [`whnf`] with the scratch tier reclaimed and the answer promoted.
///
/// Trap 4 made into an API: unfolding something large makes a great many nodes
/// that die immediately, so mark the scratch tier, reduce, promote the single
/// survivor, truncate back.  The returned id is persistent and therefore
/// stable across any later `reclaim_scratch`.
///
/// Not the default, because the promotion hash-conses the whole result and
/// most callers reduce and immediately discard.
pub fn whnf_promoting(tc: &mut Tc<'_>, t: TermId) -> TCM<Blocked<TermId>> {
    let mark = tc.st.terms.scratch_mark();
    let res = whnf(tc, t)?;
    let value = tc.st.terms.promote(*res.value()).get();
    tc.st.terms.truncate_scratch(mark);
    Ok(res.map(|_| value))
}

/// `reduce'`: [`whnf`] discarding the blocking information.
pub fn reduce(tc: &mut Tc<'_>, t: TermId) -> TCM<TermId> {
    Ok(whnf(tc, t)?.ignore())
}

/// `normalise'`: reduce to full normal form.
///
/// **Iterative, like [`whnf`], and for the same reason.**  The obvious
/// implementation recurses on the term structure, and the structure of a
/// normal form is *not* bounded by the source text: `plus 20000 0` normalises
/// to twenty thousand nested `suc`s.  A recursive `normalise` overflows on
/// that — it was written recursively first, and the measurement test below
/// found it — so the descent runs on an explicit job stack too.
///
/// PORTING.md's "no unbounded recursion on user-controlled depth" and §6's
/// "deep terms produce an error rather than a stack overflow" apply to
/// `normalise` exactly as much as to `whnf`.
pub fn normalise(tc: &mut Tc<'_>, t: TermId) -> TCM<TermId> {
    /// The head a `Rebuild` job will put back together.
    enum Head {
        Var(u32),
        Def(QNameId),
        Con(ConHeadId, crate::syntax_internal::ConInfo),
        Meta(agda_syntax::common::MetaId),
        Dummy(DummyKind),
        Lam(ArgInfoId, AbsKind, agda_utils::Symbol),
        DontCare,
        /// `Pi a b -> Pi <$> normalise' a <*> normalise' b`: the two holes are
        /// the domain's term and the codomain's body; the sorts are kept.
        Pi(crate::syntax_internal::DomId, Abs<crate::syntax_internal::Type>),
    }

    enum Job {
        /// Normalise this term and push the result.
        Norm(TermId),
        /// Pop `holes` results and rebuild.
        Rebuild {
            head: Head,
            /// The original spine; its term slots are refilled from the value
            /// stack, left to right.
            elims: SmallVec<[Elim; 6]>,
            holes: usize,
        },
    }

    let mut jobs: Vec<Job> = vec![Job::Norm(t)];
    let mut vals: Vec<TermId> = Vec::new();
    let limit = tc.st.depth_limit() as usize;

    while let Some(job) = jobs.pop() {
        if jobs.len() > limit * 16 {
            return Err(TCErr::DepthExceeded(Box::new(DepthErrorData {
                what: "normalise job stack",
                limit: tc.st.depth_limit(),
                call: tc.env.call.clone(),
            })));
        }
        match job {
            Job::Norm(t) => {
                let t = whnf(tc, t)?.ignore();
                let node = tc.st.terms.term(t);
                let head = match node {
                    Term::Var(i, _) => Head::Var(i),
                    Term::Def(f, _) => Head::Def(f),
                    Term::Con(c, ci, _) => Head::Con(c, ci),
                    Term::MetaV(m, _) => Head::Meta(m),
                    Term::Dummy(k, _) => Head::Dummy(k),
                    Term::Lam(info, b) => {
                        jobs.push(Job::Rebuild {
                            head: Head::Lam(info, b.kind, b.name),
                            elims: SmallVec::new(),
                            holes: 1,
                        });
                        jobs.push(Job::Norm(b.body));
                        continue;
                    }
                    Term::DontCare(u) => {
                        jobs.push(Job::Rebuild {
                            head: Head::DontCare,
                            elims: SmallVec::new(),
                            holes: 1,
                        });
                        jobs.push(Job::Norm(u));
                        continue;
                    }
                    Term::Pi(d, cod) => {
                        let dv = tc.st.terms.dom(d).value;
                        jobs.push(Job::Rebuild {
                            head: Head::Pi(d, cod),
                            elims: SmallVec::new(),
                            holes: 2,
                        });
                        jobs.push(Job::Norm(cod.body.term));
                        jobs.push(Job::Norm(dv));
                        continue;
                    }
                    // `Sort s -> Sort <$> normalise' s`: a sort is reduced
                    // too.  Leaving it alone kept `Set (piSort (P y p) …)`
                    // mentioning `p` after every meta in it was solved, which
                    // is what `assign`'s free-variable test then refused.
                    Term::Sort(s) => {
                        let s2 = *crate::conversion::sorts::reduce_sort(tc, s)?.value();
                        if s2 == s {
                            vals.push(t);
                        } else {
                            vals.push(tc.st.terms.sort_term(Tier::Scratch, s2));
                        }
                        continue;
                    }
                    Term::Lit(_) | Term::Level(_) => {
                        vals.push(t);
                        continue;
                    }
                };
                let elims: SmallVec<[Elim; 6]> = tc.st.terms.spine(t).to_vec().into();
                if elims.is_empty() {
                    vals.push(t);
                    continue;
                }
                let mut subs: SmallVec<[TermId; 8]> = SmallVec::new();
                for e in elims.iter() {
                    match *e {
                        Elim::Apply(_, u) => subs.push(u),
                        Elim::Proj(..) => {}
                        Elim::IApply(x, y, r) => {
                            subs.push(x);
                            subs.push(y);
                            subs.push(r);
                        }
                    }
                }
                let holes = subs.len();
                jobs.push(Job::Rebuild { head, elims, holes });
                // LIFO: push in reverse so the results land left to right.
                for u in subs.into_iter().rev() {
                    jobs.push(Job::Norm(u));
                }
            }
            Job::Rebuild { head, elims, holes } => {
                let at = vals.len() - holes;
                let parts: Vec<TermId> = vals.split_off(at);
                let mut k = 0usize;
                let mut out: SmallVec<[Elim; 6]> = SmallVec::with_capacity(elims.len());
                for e in elims.iter() {
                    out.push(match *e {
                        Elim::Apply(i, _) => {
                            let u = parts[k];
                            k += 1;
                            Elim::Apply(i, u)
                        }
                        Elim::Proj(o, f) => Elim::Proj(o, f),
                        Elim::IApply(..) => {
                            let e = Elim::IApply(parts[k], parts[k + 1], parts[k + 2]);
                            k += 3;
                            e
                        }
                    });
                }
                let v = match head {
                    Head::Var(i) => tc.st.terms.var(Tier::Scratch, i, &out),
                    Head::Def(f) => tc.st.terms.def(Tier::Scratch, f, &out),
                    Head::Con(c, ci) => tc.st.terms.con(Tier::Scratch, c, ci, &out),
                    Head::Meta(m) => tc.st.terms.meta_v(Tier::Scratch, m, &out),
                    Head::Dummy(DummyKind::DummyNamed(s)) => {
                        tc.st.terms.dummy(Tier::Scratch, s, &out)
                    }
                    Head::Dummy(DummyKind::DummyBrave(u)) => {
                        tc.st.terms.dummy_brave(Tier::Scratch, u, &out)
                    }
                    Head::Lam(info, kind, name) => tc.st.terms.lam(
                        Tier::Scratch,
                        info,
                        Abs {
                            kind,
                            name,
                            body: parts[0],
                        },
                    ),
                    Head::DontCare => tc.st.terms.dont_care(Tier::Scratch, parts[0]),
                    Head::Pi(d, cod) => {
                        let mut dom = *tc.st.terms.dom(d);
                        dom.value = parts[0];
                        let d = tc.st.terms.alloc_dom(Tier::Scratch, dom);
                        let cod = Abs {
                            body: crate::syntax_internal::Type {
                                sort: cod.body.sort,
                                term: parts[1],
                            },
                            ..cod
                        };
                        tc.st.terms.pi(Tier::Scratch, d, cod)
                    }
                };
                vals.push(v);
            }
        }
    }
    debug_assert_eq!(vals.len(), 1, "normalise leaves exactly one value");
    vals.pop().ok_or(TCErr::NotImplemented("normalise produced no value"))
}

/* -------------------------------------------------------------------------- */
/* §4.4: the reduction-permission gate.  Exactly one copy.                    */
/* -------------------------------------------------------------------------- */

/// Which [`AllowedReductions`] flag governs unfolding this definition.
///
/// Upstream's `unfoldDefinitionStep` decides this inline and `compactDef`
/// decides it again, differently; §4.1 counts that as one of the reasons not
/// to have two evaluators.  Here it is a function and [`may_unfold`] is its
/// only caller.
fn reduction_kind(def: &Definition) -> AllowedReductions {
    fn go(d: &Defn, copattern_lhs: bool) -> AllowedReductions {
        match d {
            Defn::Function(fd) => {
                if fd.projection.is_some() {
                    AllowedReductions::PROJECTION
                } else if fd.flags.has(FunctionFlags::INLINE) {
                    AllowedReductions::INLINE
                } else if copattern_lhs {
                    AllowedReductions::COPATTERN
                } else {
                    AllowedReductions::FUNCTION
                }
            }
            Defn::AbstractDefn(inner) => go(inner, copattern_lhs),
            _ => AllowedReductions::FUNCTION,
        }
    }
    go(&def.the_def, def.copattern_lhs)
}

/// Upstream's `unfoldDefinitionStep` permission test, in one place (§4.4:
/// "there must be exactly one copy of it in the tree").
///
/// The conditions, in upstream's order:
///
/// 1. `envReduceDefs` names the definition (or refuses to);
/// 2. the definition failed the termination check and
///    `NonTerminatingReductions` is not allowed;
/// 3. termination is *unconfirmed* — `funTerminates == Nothing`, i.e. the
///    checker has not run — and `UnconfirmedReductions` is not allowed.  Note
///    that [`AllowedReductions::ALL`] excludes that flag, exactly as upstream's
///    `allReductions` does, so a function inside its own not-yet-checked mutual
///    block does **not** unfold.  This surprises people; it is upstream's
///    behaviour;
/// 4. the definition is `abstract` and we are not in `ConcreteMode`;
/// 5. the definition is `opaque`;
/// 6. the definition's category is not in `envAllowedReductions`.
pub fn may_unfold(tc: &Tc<'_>, f: QNameId, def: &Definition) -> bool {
    match &tc.env.cold.reduce_defs {
        ReduceDefs::Everything => {}
        ReduceDefs::OnlyReduceDefs(s) => {
            if !s.contains(&f) {
                return false;
            }
        }
        ReduceDefs::DontReduceDefs(s) => {
            if s.contains(&f) {
                return false;
            }
        }
    }
    let allowed = tc.env.allowed_reductions;
    let concrete = tc.env.cold.abstract_mode != AbstractMode::AbstractMode;
    let inner = match &def.the_def {
        Defn::AbstractDefn(d) => {
            if !concrete {
                return false;
            }
            &**d
        }
        d => d,
    };
    if let Defn::Function(fd) = inner {
        match fd.terminates {
            Some(false) if !allowed.contains(AllowedReductions::NON_TERMINATING) => return false,
            None if !allowed.contains(AllowedReductions::UNCONFIRMED) => return false,
            _ => {}
        }
        if matches!(fd.opaque, IsOpaque::OpaqueDef(_)) {
            return false;
        }
    }
    allowed.contains(reduction_kind(def))
}

/* -------------------------------------------------------------------------- */
/* The machine                                                                */
/* -------------------------------------------------------------------------- */

/// A thunk handle into [`Machine::thunks`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ThunkId(u32);

/// An environment handle: an index into [`Machine::envs`], or [`NIL_ENV`].
type EnvId = u32;
const NIL_ENV: EnvId = u32::MAX;

#[derive(Clone, Copy)]
struct EnvNode {
    head: ThunkId,
    tail: EnvId,
    /// Number of bindings, so a variable lookup can tell "bound here" from
    /// "free in the ambient context" in O(1).
    len: u32,
}

/// `Thunk (Closure s)` in §4.2's sketch.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ThunkState {
    Unevaled,
    /// Being forced.  Meeting one is a reduction loop; §4.2 and §6 both want
    /// that to be an error rather than a hang.
    BlackHole,
    Whnf(TermId),
}

#[derive(Clone, Copy)]
struct ThunkSlot {
    term: TermId,
    env: EnvId,
    state: ThunkState,
    /// The closure with its environment substituted in but *not* reduced.
    /// Computed at most once — this is the sharing trap 3 is about.
    quoted: Option<TermId>,
}

/// One spine entry, carrying §4.2's `MaybeReduced` tag.
///
/// > This is not an optimisation, it is *required for correctness*: when
/// > matching gets stuck, the `NoReduction` result must carry the
/// > already-reduced arguments back out, or the caller re-reduces them and the
/// > blocker is wrong.
#[derive(Clone)]
struct Slot {
    elim: SElim,
    /// `NotReduced` is `None`, `Reduced b` is `Some(b)`.
    reduced: Option<Blocked<()>>,
}

/// An [`Elim`] whose terms are thunks rather than arena ids.
#[derive(Clone, Copy)]
enum SElim {
    Apply(ArgInfoId, ThunkId),
    Proj(ProjOrigin, QNameId),
    IApply(ThunkId, ThunkId, ThunkId),
}

impl SElim {
    /// `isApplyElim`: as upstream, `IApply _ _ r` counts as applying `r`.
    fn applied(self) -> Option<ThunkId> {
        match self {
            SElim::Apply(_, p) | SElim::IApply(_, _, p) => Some(p),
            SElim::Proj(..) => None,
        }
    }
}

type Spine = SmallVec<[Slot; 6]>;

/// A step in a case tree: enough to re-find a node from the root.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PathStep {
    Con(usize),
    Eta,
    Lit(usize),
    Catchall,
}

type Path = SmallVec<[PathStep; 8]>;

/// A pending alternative: where to resume, and with which spine.
///
/// The spine snapshot is the point.  Descending into a constructor branch
/// *splices* the constructor's arguments into the spine, so backtracking has
/// to restore the pre-splice one — which is exactly what upstream's `match'`
/// stack carries.
#[derive(Clone)]
struct CatchAll {
    path: Path,
    spine: Spine,
}

#[derive(Clone)]
struct MatchState {
    f: QNameId,
    root: Rc<CompiledClauses>,
    path: Path,
    spine: Spine,
    /// The spine as it was when matching began.  A stuck match returns `f`
    /// applied to *this*, not to [`MatchState::spine`]: upstream's `patch`
    /// (`Match.hs`) puts every split argument back in its original shape.
    /// `spine` has had constructor arguments spliced in and matched literals
    /// and projections removed, so a term rebuilt from it forgets which
    /// constructor was matched -- `g true n` and `g false n` both became
    /// `g n`, and `g true n ≡ g false n` was accepted by `refl`.  The thunks
    /// are shared, so what was forced along the way is still reduced here.
    orig: Spine,
    catchalls: Vec<CatchAll>,
    why: NotBlocked,
    blocker: Blocker,
}

enum Frame {
    /// Apply a spine to whatever value comes back.
    Apply(Spine),
    /// `UpdateThunk ps`: write the value into these thunks.  Batched, as §4.2
    /// asks.
    UpdateThunk(SmallVec<[ThunkId; 4]>),
    /// Matching suspended because it needed spine slot `idx` in whnf.
    CaseArg(Box<CaseArgFrame>),
    /// A `primFunImplementation` suspended because it needed spine slot `idx`
    /// in whnf.  Upstream's `reduceB' x` inside a primitive body is a monadic
    /// bind; here it is a frame, for the same reason `CaseArg` is one — the
    /// argument may itself be an arbitrarily deep interval expression, and
    /// `primIMin (primIMin (… ) _) _` must not grow the Rust stack.
    PrimArg(Box<PrimArgFrame>),
    /// `mkList` for `primStringFromList` (`Primitive.hs:383`): walking a
    /// `[Char]` one cell at a time, suspended while a cell or an element is
    /// reduced.  A frame for the same reason `PrimArg` is one — the list is
    /// user-sized, so the walk must not recurse on the Rust stack.
    ListWalk(Box<ListWalkFrame>),
    /// `reduceNat`'s `suc` case (`Reduce.hs:651`), suspended while the argument
    /// is reduced: `inc <$!> reduce' a`.  The count is how many `suc`s are
    /// waiting on this one value; it is always 1 today (see `reduce_nat` for
    /// why merging does not happen), and `suc_inc_resume` handles any.  The
    /// `ConInfo` is the outermost node's, for rebuilding when the argument
    /// does not reduce to a literal.
    SucInc(u64, crate::syntax_internal::ConHeadId, crate::syntax_internal::ConInfo),
    /// `FromTerm Integer` for `primShowInteger` (`Primitive.hs:307`),
    /// suspended while the subterm `u` of `pos u` / `negsuc u` is reduced by
    /// `FromTerm Nat`.
    IntSub(Box<IntSubFrame>),
}

/// State of one `FromTerm Integer` decode; see [`Frame::IntSub`].
struct IntSubFrame {
    /// The primitive's own name and spine, for going stuck.
    f: QNameId,
    arity: u32,
    spine: Spine,
    /// `negsuc u` (`-u - 1`) rather than `pos u`.
    negative: bool,
}

/// State of one `primStringFromList` walk; see [`Frame::ListWalk`].
struct ListWalkFrame {
    /// The primitive's own name and spine: what goes stuck if a cell or an
    /// element does not decode, and what the result replaces.
    f: QNameId,
    arity: u32,
    spine: Spine,
    /// The characters decoded so far.
    acc: String,
    /// `Some(tail)` while an *element* is being reduced: the tail to reduce
    /// once it comes back.  `None` while a *cell* is being reduced.
    pending_tail: Option<TermId>,
}

struct CaseArgFrame {
    st: MatchState,
    idx: usize,
    thunk: ThunkId,
}

struct PrimArgFrame {
    p: agda_syntax::builtin::PrimitiveId,
    f: QNameId,
    arity: u32,
    spine: Spine,
    idx: usize,
    thunk: ThunkId,
}

enum Focus {
    Eval {
        term: TermId,
        env: EnvId,
        spine: Spine,
    },
    Value {
        term: TermId,
        why: NotBlocked,
        blocker: Blocker,
    },
    Match(Box<MatchState>),
}

struct Machine {
    ctrl: Vec<Frame>,
    thunks: Vec<ThunkSlot>,
    envs: Vec<EnvNode>,
    env_subst: Vec<Option<SubstId>>,
    steps: u64,
}

/// How many machine transitions one `whnf` may take before it is declared a
/// runaway.  §6.1: budget overrun is an Agda error, not an OOM kill.
const STEP_BUDGET: u64 = 20_000_000;

/// How many bytes one `whnf` may allocate before it is declared a runaway.
///
/// [`STEP_BUDGET`] bounds the machine's *time*, and for a long time that was
/// taken to bound its memory as well.  It does not.  The thunk and environment
/// heaps below, and the scratch term tier the machine allocates into, all grow
/// monotonically within a single `run` and are reclaimed only when it ends, at
/// a measured ~85 bytes per step.  A twenty-million-step budget is therefore a
/// *1.7 GiB* memory budget, and that is not a hypothetical:
/// `test/Succeed/Issue4122.agda` is sixteen lines and peaked at **1690 MiB**
/// against `agda`'s 113 MiB, `Succeed/Issue3050.agda` at 656 MiB against 113
/// MiB, and those two were the largest peaks in the whole `Succeed` corpus —
/// the next file down was 300 MiB and the median was 12.5 MiB.
///
/// PORTING.md §6.4 ("bound the peak, not just the total") and §6.5 ("fail
/// gracefully rather than being OOM-killed") both ask for the budget to be on
/// the resource that actually runs out, so here it is, in bytes.
///
/// # Choosing the number
///
/// 256 MiB, which is roughly 15x the most any case in either corpus was
/// measured to need.  The measurement: with `STEP_BUDGET` temporarily cut 100x
/// to 200_000 — which caps machine allocation at about 17 MB — a full
/// `sweep-corpora.sh` produced **byte-identical** `.tsv` files for both the
/// 1849 `Fail` and the 1994 `Succeed` cases, and `score.sh` was unchanged at
/// 657/4375.  Nothing in 4375 test cases needs even 17 MB in one `whnf`.
const HEAP_BUDGET_BYTES: u64 = 256 << 20;

/// How often the heap budget is checked, as a power-of-two step mask.
///
/// The quantity bounded is monotone within a `run`, so sampling can only
/// overshoot, and only by one interval's worth of allocation — about 350 kB at
/// the measured rate, against a 256 MiB budget.  Checking every step would put
/// an arena call in the machine's innermost loop for nothing.
const HEAP_CHECK_MASK: u64 = 0xFFF;

impl Machine {
    fn new() -> Machine {
        Machine {
            ctrl: Vec::new(),
            thunks: Vec::new(),
            envs: Vec::new(),
            env_subst: Vec::new(),
            steps: 0,
        }
    }

    /// The machine's own heaps, in bytes.  The other half of the budget in
    /// [`HEAP_BUDGET_BYTES`]; the scratch term tier is the rest.
    ///
    /// `capacity`, not `len`: these are the bytes actually held from the
    /// allocator, and a `Vec` that doubled is holding them whether or not it
    /// has filled them.
    fn heap_bytes(&self) -> u64 {
        use std::mem::size_of;
        (self.ctrl.capacity() * size_of::<Frame>()
            + self.thunks.capacity() * size_of::<ThunkSlot>()
            + self.envs.capacity() * size_of::<EnvNode>()
            + self.env_subst.capacity() * size_of::<Option<SubstId>>()) as u64
    }

    /* -- the thunk heap ----------------------------------------------- */

    fn new_thunk(&mut self, term: TermId, env: EnvId) -> ThunkId {
        self.thunks.push(ThunkSlot {
            term,
            env,
            state: ThunkState::Unevaled,
            // With no environment there is nothing to substitute, so the
            // decoded form is the term itself.
            quoted: if env == NIL_ENV { Some(term) } else { None },
        });
        ThunkId((self.thunks.len() - 1) as u32)
    }

    fn value_thunk(&mut self, term: TermId) -> ThunkId {
        let p = self.new_thunk(term, NIL_ENV);
        self.thunks[p.0 as usize].state = ThunkState::Whnf(term);
        p
    }

    fn push_env(&mut self, head: ThunkId, tail: EnvId) -> EnvId {
        let len = if tail == NIL_ENV {
            1
        } else {
            self.envs[tail as usize].len + 1
        };
        self.envs.push(EnvNode { head, tail, len });
        self.env_subst.push(None);
        (self.envs.len() - 1) as EnvId
    }

    fn env_len(&self, e: EnvId) -> u32 {
        if e == NIL_ENV {
            0
        } else {
            self.envs[e as usize].len
        }
    }

    /// The `i`-th binding, counting from the innermost.
    fn env_nth(&self, mut e: EnvId, mut i: u32) -> Option<ThunkId> {
        while i > 0 && e != NIL_ENV {
            e = self.envs[e as usize].tail;
            i -= 1;
        }
        if e == NIL_ENV {
            None
        } else {
            Some(self.envs[e as usize].head)
        }
    }

    /* -- quoting: closure -> TermId ----------------------------------- */

    /// The substitution an environment denotes: `parallelS [q0, .., q(n-1)]`.
    ///
    /// Memoised per environment.  Recomputing it is what makes a naive closure
    /// machine quadratic.
    fn env_substitution(&mut self, terms: &mut Terms, e: EnvId) -> SubstId {
        if e == NIL_ENV {
            return id_s();
        }
        if let Some(s) = self.env_subst[e as usize] {
            return s;
        }
        let n = self.env_len(e) as usize;
        let mut us: SmallVec<[TermId; 8]> = SmallVec::with_capacity(n);
        let mut cur = e;
        while cur != NIL_ENV {
            let node = self.envs[cur as usize];
            let q = self.quote(terms, node.head);
            us.push(q);
            cur = node.tail;
        }
        let s = parallel_s(terms, &us);
        self.env_subst[e as usize] = Some(s);
        s
    }

    /// Decode a thunk to a term without reducing it.
    ///
    /// A thunk that has already been forced decodes to its whnf — a more
    /// reduced but equal term, which is exactly the sharing the thunk heap
    /// exists for.
    fn quote(&mut self, terms: &mut Terms, p: ThunkId) -> TermId {
        if let ThunkState::Whnf(v) = self.thunks[p.0 as usize].state {
            self.thunks[p.0 as usize].quoted = Some(v);
            return v;
        }
        if let Some(q) = self.thunks[p.0 as usize].quoted {
            return q;
        }
        let slot = self.thunks[p.0 as usize];
        let rho = self.env_substitution(terms, slot.env);
        let q = apply_subst_term(terms, Tier::Scratch, rho, slot.term);
        self.thunks[p.0 as usize].quoted = Some(q);
        q
    }

    fn quote_slot(&mut self, terms: &mut Terms, s: &Slot) -> Elim {
        match s.elim {
            SElim::Apply(i, p) => Elim::Apply(i, self.quote(terms, p)),
            SElim::Proj(o, f) => Elim::Proj(o, f),
            SElim::IApply(x, y, r) => Elim::IApply(
                self.quote(terms, x),
                self.quote(terms, y),
                self.quote(terms, r),
            ),
        }
    }

    fn quote_spine(&mut self, terms: &mut Terms, sp: &Spine) -> SmallVec<[Elim; 6]> {
        let mut out = SmallVec::with_capacity(sp.len());
        for s in sp.iter() {
            let e = self.quote_slot(terms, s);
            out.push(e);
        }
        out
    }

    /// Turn a term's stored spine into machine slots under an environment.
    fn slots_of(&mut self, es: &[Elim], env: EnvId) -> Spine {
        let mut out: Spine = SmallVec::with_capacity(es.len());
        for e in es {
            let elim = match *e {
                Elim::Apply(i, u) => SElim::Apply(i, self.new_thunk(u, env)),
                Elim::Proj(o, f) => SElim::Proj(o, f),
                Elim::IApply(x, y, r) => {
                    let tx = self.new_thunk(x, env);
                    let ty = self.new_thunk(y, env);
                    let tr = self.new_thunk(r, env);
                    SElim::IApply(tx, ty, tr)
                }
            };
            out.push(Slot {
                elim,
                reduced: None,
            });
        }
        out
    }

    /* -- the loop ------------------------------------------------------ */

    fn run(&mut self, tc: &mut Tc<'_>, t: TermId) -> TCM<Blocked<TermId>> {
        let mut focus = Focus::Eval {
            term: t,
            env: NIL_ENV,
            spine: SmallVec::new(),
        };
        // Where this machine's share of the scratch tier starts.  See
        // [`HEAP_BUDGET_BYTES`].
        let scratch_start = tc.st.terms.scratch_mark();
        loop {
            self.steps += 1;
            if self.steps > STEP_BUDGET {
                return Err(TCErr::OutOfMemory(Box::new(BudgetErrorData {
                    what: "reduction steps",
                    budget: STEP_BUDGET,
                    call: tc.env.call.clone(),
                })));
            }
            if self.steps & HEAP_CHECK_MASK == 0 {
                let bytes = self.heap_bytes() + tc.st.terms.scratch_bytes_since(scratch_start);
                if bytes > HEAP_BUDGET_BYTES {
                    return Err(TCErr::OutOfMemory(Box::new(BudgetErrorData {
                        what: "reduction heap bytes",
                        budget: HEAP_BUDGET_BYTES,
                        call: tc.env.call.clone(),
                    })));
                }
            }
            // §6.1 item 3 and PORTING.md's "no unbounded recursion on
            // user-controlled depth": one `if` on an explicit stack is the
            // whole reason §4.1 requires a machine.
            if self.ctrl.len() as u32 > tc.st.depth_limit() {
                return Err(TCErr::DepthExceeded(Box::new(DepthErrorData {
                    what: "reduction control stack",
                    limit: tc.st.depth_limit(),
                    call: tc.env.call.clone(),
                })));
            }
            focus = match focus {
                Focus::Eval { term, env, spine } => self.step_eval(tc, term, env, spine)?,
                Focus::Match(m) => self.step_match(tc, *m)?,
                Focus::Value { term, why, blocker } => match self.ctrl.pop() {
                    None => {
                        return Ok(if blocker.is_always() {
                            Blocked::NotBlocked(why, term)
                        } else {
                            Blocked::Blocked(blocker, term)
                        })
                    }
                    Some(Frame::UpdateThunk(ps)) => {
                        for p in ps {
                            self.thunks[p.0 as usize].state = ThunkState::Whnf(term);
                            self.thunks[p.0 as usize].quoted = Some(term);
                        }
                        Focus::Value { term, why, blocker }
                    }
                    Some(Frame::Apply(spine)) => {
                        if spine.is_empty() {
                            Focus::Value { term, why, blocker }
                        } else {
                            Focus::Eval {
                                term,
                                env: NIL_ENV,
                                spine,
                            }
                        }
                    }
                    Some(Frame::CaseArg(fr)) => {
                        let CaseArgFrame {
                            mut st,
                            idx,
                            thunk,
                        } = *fr;
                        self.thunks[thunk.0 as usize].state = ThunkState::Whnf(term);
                        self.thunks[thunk.0 as usize].quoted = Some(term);
                        st.spine[idx].reduced = Some(if blocker.is_always() {
                            Blocked::NotBlocked(why, ())
                        } else {
                            Blocked::Blocked(blocker, ())
                        });
                        Focus::Match(Box::new(st))
                    }
                    Some(Frame::PrimArg(fr)) => {
                        let PrimArgFrame {
                            p,
                            f,
                            arity,
                            mut spine,
                            idx,
                            thunk,
                        } = *fr;
                        self.thunks[thunk.0 as usize].state = ThunkState::Whnf(term);
                        self.thunks[thunk.0 as usize].quoted = Some(term);
                        spine[idx].reduced = Some(if blocker.is_always() {
                            Blocked::NotBlocked(why, ())
                        } else {
                            Blocked::Blocked(blocker, ())
                        });
                        self.step_prim(tc, p, f, arity, spine)?
                    }
                    Some(Frame::ListWalk(fr)) => self.list_walk_resume(tc, *fr, term, why, blocker)?,
                    Some(Frame::SucInc(k, c, ci)) => self.suc_inc_resume(tc, k, c, ci, term, why, blocker)?,
                    Some(Frame::IntSub(fr)) => self.int_sub_resume(tc, *fr, term, why, blocker)?,
                },
            };
        }
    }

    /// `reduceIApply'` (`Reduce.hs:567`):
    ///
    /// ```haskell
    /// reduceIApply' red d (IApply x y r : es) = do
    ///   view <- intervalView'
    ///   r <- reduceB' r
    ///   case view (ignoreBlocking r) of
    ///    IZero -> red (applyE x es)
    ///    IOne  -> red (applyE y es)
    ///    _     -> fmap (<* r) (reduceIApply' red d es)
    /// reduceIApply' red d (_ : es) = reduceIApply' red d es
    /// reduceIApply' _   d [] = d
    /// ```
    ///
    /// `p i0` is `x` and `p i1` is `y` for *any* `p : PathP A x y`, whatever
    /// `p`'s head is: this is the rule that makes a neutral path agree with its
    /// type's endpoints, and without it `sym p = λ i → p (~ i)` does not
    /// check.  `Some` is the endpoint's continuation; `None` means no `IApply`
    /// in the spine is at an endpoint and the caller carries on as before.
    ///
    /// # Deviation from the Haskell original
    ///
    /// The interval argument is reduced by a nested [`whnf`] rather than on
    /// this machine's own stack: interval expressions are small and do not
    /// recurse into user definitions in a way that could nest deeply, and it
    /// keeps the change local.  Upstream's `<* r` -- blocking the stuck result
    /// on `r`'s blocker -- is not reproduced; the stuck term is returned
    /// unblocked, which can make a conversion fail where upstream would have
    /// postponed it (an over-rejection), never succeed where upstream fails.
    fn iapply_endpoint(&mut self, tc: &mut Tc<'_>, all: &Spine) -> TCM<Option<Focus>> {
        if !all.iter().any(|s| matches!(s.elim, SElim::IApply(..))) {
            return Ok(None);
        }
        for (k, s) in all.iter().enumerate() {
            let SElim::IApply(x, y, r) = s.elim else {
                continue;
            };
            let rt = self.quote(&mut tc.st.terms, r);
            let rr = whnf(tc, rt)?.ignore();
            let pick = match crate::conversion::cubical::interval_view(tc, rr) {
                crate::conversion::cubical::IntervalView::IZero => x,
                crate::conversion::cubical::IntervalView::IOne => y,
                _ => continue,
            };
            let rest: Spine = all.iter().skip(k + 1).cloned().collect();
            return self.force(pick, rest).map(Some);
        }
        Ok(None)
    }

    fn value(&self, term: TermId) -> Focus {
        Focus::Value {
            term,
            why: NotBlocked::ReallyNotBlocked,
            blocker: Blocker::always(),
        }
    }

    /* -- Eval ---------------------------------------------------------- */

    fn step_eval(
        &mut self,
        tc: &mut Tc<'_>,
        term: TermId,
        env: EnvId,
        spine: Spine,
    ) -> TCM<Focus> {
        match tc.st.terms.term(term) {
            /* ---- a variable: the environment, or the ambient context ---- */
            Term::Var(i, _) => {
                let all = self.spine_of(tc, term, env, spine);
                let n = self.env_len(env);
                if i < n {
                    let p = self.env_nth(env, i).expect("i < env_len");
                    self.force(p, all)
                } else {
                    if let Some(f) = self.iapply_endpoint(tc, &all)? {
                        return Ok(f);
                    }
                    let es = self.quote_spine(&mut tc.st.terms, &all);
                    let v = tc.st.terms.var(Tier::Scratch, i - n, &es);
                    Ok(self.value(v))
                }
            }

            /* ---- beta ---- */
            Term::Lam(info, b) => {
                if let Some(first) = spine.first().cloned() {
                    let Some(p) = first.elim.applied() else {
                        // `applyE`'s impossible case.  §8 risk 7: a real
                        // error, never a panic.
                        return Err(TCErr::NotImplemented("projection applied to a lambda"));
                    };
                    let rest: Spine = spine.into_iter().skip(1).collect();
                    // `NoAbs` means the body does not mention the binder, so
                    // the argument is dropped — which is the whole reason the
                    // flag is worth a bit (§1.6).
                    let env2 = match b.kind {
                        AbsKind::NoAbs => env,
                        AbsKind::Abs => self.push_env(p, env),
                    };
                    Ok(Focus::Eval {
                        term: b.body,
                        env: env2,
                        spine: rest,
                    })
                } else {
                    let rho = self.env_substitution(&mut tc.st.terms, env);
                    let rho1 = crate::substitute::lift_s(&mut tc.st.terms, 1, rho);
                    let body = apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho1, b.body);
                    let v = tc.st.terms.lam(
                        Tier::Scratch,
                        info,
                        Abs {
                            kind: b.kind,
                            name: b.name,
                            body,
                        },
                    );
                    Ok(self.value(v))
                }
            }

            /* ---- iota: a projection applied to a record value ---- */
            Term::Con(c, ci, _) => {
                let all = self.spine_of(tc, term, env, spine);
                // `Con c ci es -> flip reduceIApply es $ …`: a path
                // constructor applied at an endpoint is its boundary.
                if let Some(f) = self.iapply_endpoint(tc, &all)? {
                    return Ok(f);
                }
                if let Some(f) = self.project(tc, c, &all)? {
                    return Ok(f);
                }
                if all.iter().any(|s| matches!(s.elim, SElim::Proj(..))) {
                    // A `Con` node's spine holds only applications, so this
                    // term cannot even be built.  Upstream's `applyE` reaches
                    // `__IMPOSSIBLE__` here; §8 risk 7 says report, never
                    // panic.
                    return Err(TCErr::NotImplemented(
                        "a projection that is not a field of the constructor it eliminates",
                    ));
                }
                // `traverse reduceNat v` (`Reduce.hs:630`).
                if let Some(f) = self.reduce_nat(tc, c, ci, &all) {
                    return f;
                }
                let es = self.quote_spine(&mut tc.st.terms, &all);
                let v = tc.st.terms.con(Tier::Scratch, c, ci, &es);
                Ok(self.value(v))
            }

            /* ---- delta ---- */
            Term::Def(f, _) => {
                let all = self.spine_of(tc, term, env, spine);
                // `Def f es -> flip reduceIApply es $ unfoldDefinitionE …`:
                // the endpoint rule is tried *before* unfolding.
                if let Some(fo) = self.iapply_endpoint(tc, &all)? {
                    return Ok(fo);
                }
                self.unfold_def(tc, f, all)
            }

            /* ---- metavariables: §4.5's only source of `Blocked` ---- */
            Term::MetaV(m, _) => {
                let all = self.spine_of(tc, term, env, spine);
                let es = self.quote_spine(&mut tc.st.terms, &all);
                match tc.st.meta(m).instantiation.clone() {
                    MetaInstantiation::InstV(id) => {
                        let v = expand_instantiation(tc, id, &es)?;
                        Ok(Focus::Eval {
                            term: v,
                            env: NIL_ENV,
                            spine: SmallVec::new(),
                        })
                    }
                    _ => {
                        // `MetaV x es -> iapp es`.
                        if let Some(f) = self.iapply_endpoint(tc, &all)? {
                            return Ok(f);
                        }
                        let v = tc.st.terms.meta_v(Tier::Scratch, m, &es);
                        Ok(Focus::Value {
                            term: v,
                            why: NotBlocked::ReallyNotBlocked,
                            blocker: Blocker::UnblockOnMeta(m),
                        })
                    }
                }
            }

            /* ---- inert heads ---- */
            Term::Lit(_) | Term::Pi(..) | Term::Sort(_) | Term::Level(_) | Term::DontCare(_) => {
                if !spine.is_empty() {
                    return Err(TCErr::NotImplemented(
                        "eliminating a literal, sort, level, function type or DontCare",
                    ));
                }
                let rho = self.env_substitution(&mut tc.st.terms, env);
                let v = apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, term);
                Ok(self.value(v))
            }
            Term::Dummy(k, _) => {
                let all = self.spine_of(tc, term, env, spine);
                let es = self.quote_spine(&mut tc.st.terms, &all);
                let v = match k {
                    DummyKind::DummyNamed(s) => tc.st.terms.dummy(Tier::Scratch, s, &es),
                    DummyKind::DummyBrave(u) => tc.st.terms.dummy_brave(Tier::Scratch, u, &es),
                };
                Ok(self.value(v))
            }
        }
    }

    /// The stored spine of `term` under `env`, with the incoming spine appended.
    fn spine_of(&mut self, tc: &Tc<'_>, term: TermId, env: EnvId, mut spine: Spine) -> Spine {
        let stored: SmallVec<[Elim; 6]> = tc.st.terms.spine(term).to_vec().into();
        let mut all = self.slots_of(&stored, env);
        all.extend(spine.drain(..));
        all
    }

    /// `Con c vs `applyE` (Proj f : es)`: a record projection redex.
    ///
    /// The constructor's arguments are the record's fields, so the field name
    /// gives the position; the *last* `|fields|` applications are taken,
    /// because a `Con` spine may carry erased parameters in front.
    fn project(&mut self, tc: &mut Tc<'_>, c: ConHeadId, all: &Spine) -> TCM<Option<Focus>> {
        let Some(pos) = all.iter().position(|s| matches!(s.elim, SElim::Proj(..))) else {
            return Ok(None);
        };
        let SElim::Proj(_, field) = all[pos].elim else {
            unreachable!()
        };
        let (nfields, idx) = {
            let ch = tc.st.terms.con_head(c);
            (
                ch.fields.len(),
                ch.fields.iter().position(|a| *a.un_arg() == field),
            )
        };
        let Some(idx) = idx else { return Ok(None) };
        let applies: SmallVec<[usize; 8]> = all[..pos]
            .iter()
            .enumerate()
            .filter(|(_, s)| s.elim.applied().is_some())
            .map(|(i, _)| i)
            .collect();
        if applies.len() < nfields {
            return Ok(None);
        }
        let at = applies[applies.len() - nfields + idx];
        let p = all[at].elim.applied().expect("filtered to applications");
        let rest: Spine = all[pos + 1..].iter().cloned().collect();
        Ok(Some(self.force(p, rest)?))
    }

    /// Force a thunk, then apply `spine` to the result.
    fn force(&mut self, p: ThunkId, spine: Spine) -> TCM<Focus> {
        match self.thunks[p.0 as usize].state {
            ThunkState::BlackHole => Err(TCErr::GenericException(
                "reduction loop: a thunk was forced while it was already being forced".into(),
            )),
            ThunkState::Whnf(v) => Ok(Focus::Eval {
                term: v,
                env: NIL_ENV,
                spine,
            }),
            ThunkState::Unevaled => {
                let slot = self.thunks[p.0 as usize];
                self.thunks[p.0 as usize].state = ThunkState::BlackHole;
                // Order matters: the value written back into the thunk must be
                // the thunk's *own* value, so the `Apply` frame goes on first
                // and the update pops before it.
                if !spine.is_empty() {
                    self.ctrl.push(Frame::Apply(spine));
                }
                match self.ctrl.last_mut() {
                    Some(Frame::UpdateThunk(ps)) if ps.len() < 4 => ps.push(p),
                    _ => self.ctrl.push(Frame::UpdateThunk(SmallVec::from_buf_and_len(
                        [p, p, p, p],
                        1,
                    ))),
                }
                Ok(Focus::Eval {
                    term: slot.term,
                    env: slot.env,
                    spine: SmallVec::new(),
                })
            }
        }
    }

    /* -- delta and the case tree --------------------------------------- */

    fn unfold_def(&mut self, tc: &mut Tc<'_>, f: QNameId, spine: Spine) -> TCM<Focus> {
        // One immutable borrow window: decide everything about the definition
        // before touching the arena again.
        #[allow(clippy::type_complexity)]
        let decision: Option<(bool, Option<CCId>, bool, Option<Rc<CompiledClauses>>)> =
            match tc.st.def_id(f) {
                None => None,
                Some(d) => {
                    let probe: &Tc<'_> = tc;
                    probe.st.definition(d).map(|def| {
                        (
                            may_unfold(probe, f, def),
                            def_compiled(def),
                            matches!(&def.the_def, Defn::Function(fd) if fd.clauses.is_empty()),
                            copy_clause_tree(def),
                        )
                    })
                }
            };
        let Some((unfoldable, compiled, no_clauses, copy_tree)) = decision else {
            return self.stuck_def(tc, f, &spine, NotBlocked::ReallyNotBlocked, Blocker::always());
        };
        if !unfoldable {
            return self.stuck_def(tc, f, &spine, NotBlocked::ReallyNotBlocked, Blocker::always());
        }
        // `unfoldDefinitionStep`'s `Primitive{ primClauses = [] }` arm: a
        // primitive with no Agda-side clauses reduces through
        // `primFunImplementation`, not through a case tree.  This has to come
        // *before* the case tree, because `bindBuiltinNoDef` gives `Partial`
        // the compiled body `Done 0 [] (Def Partial [])` — a deliberate fixed
        // point that loops forever unless the primitive intercepts it.
        if let Some(p) = self.primitive_of(tc, f) {
            return self.enter_prim(tc, p, f, spine);
        }
        let root = compiled.and_then(|cc| tc.st.cc_tree(cc)).or(copy_tree);
        let Some(root) = root else {
            // No case tree: an axiom, a data or record type, or a function
            // whose clauses have not been compiled.  `MissingClauses` is the
            // reason the lhs and coverage checkers read, so report it when the
            // function genuinely has none yet.
            let why = if no_clauses {
                NotBlocked::MissingClauses(f)
            } else {
                NotBlocked::ReallyNotBlocked
            };
            return self.stuck_def(tc, f, &spine, why, Blocker::always());
        };
        Ok(Focus::Match(Box::new(MatchState {
            f,
            root,
            path: SmallVec::new(),
            orig: spine.clone(),
            spine,
            catchalls: Vec::new(),
            why: NotBlocked::ReallyNotBlocked,
            blocker: Blocker::always(),
        })))
    }

    /* -- primFunImplementation ----------------------------------------- */

    /// Which primitive, if any, `f` is — and only when this port actually has
    /// an implementation or a refusal for it.
    ///
    /// A `Defn::Primitive` whose name is not a `PrimitiveId` this port knows
    /// (the `PrimitiveSort` definitions `bindBuiltinNoDef` installs are named
    /// after a `BuiltinId`, not a `PrimitiveId`) falls through to the case
    /// tree, which is exactly what makes `Set`/`Prop`/`IUniv` reduce to their
    /// sorts.
    fn primitive_of(
        &self,
        tc: &Tc<'_>,
        f: QNameId,
    ) -> Option<agda_syntax::builtin::PrimitiveId> {
        use agda_syntax::builtin::PrimitiveId;
        let d = tc.st.def_id(f)?;
        let def = tc.st.definition(d)?;
        let Defn::Primitive(pd) = &def.the_def else {
            return None;
        };
        // Only if there are no Agda-side clauses: upstream's
        // `Primitive{ primClauses = cls }` with `cls` non-empty runs the
        // clauses, not the implementation.
        if !pd.clauses.is_empty() {
            return None;
        }
        let p = PrimitiveId::by_id(agda_utils::resolve(pd.name))?;
        if crate::primitive::computes(p) || must_refuse_rather_than_stick(p) {
            Some(p)
        } else {
            None
        }
    }

    /// Start a primitive reduction: check that the first `arity` eliminations
    /// are `Apply`s and that there are that many, then hand over to
    /// [`Machine::step_prim`].
    fn enter_prim(
        &mut self,
        tc: &mut Tc<'_>,
        p: agda_syntax::builtin::PrimitiveId,
        f: QNameId,
        spine: Spine,
    ) -> TCM<Focus> {
        let arity = prim_arity(p);
        // `Underapplied`: upstream's `unfoldDefinitionStep` only calls the
        // implementation when `length es >= primFunArity`.
        if (spine.len() as u32) < arity {
            return self.stuck_def(tc, f, &spine, NotBlocked::Underapplied, Blocker::always());
        }
        for s in spine.iter().take(arity as usize) {
            if !matches!(s.elim, SElim::Apply(..)) {
                return self.stuck_def(
                    tc,
                    f,
                    &spine,
                    NotBlocked::ReallyNotBlocked,
                    Blocker::always(),
                );
            }
        }
        self.step_prim(tc, p, f, arity, spine)
    }

    /// Force spine slot `idx` and re-enter [`Machine::step_prim`].  Upstream's
    /// `reduceB' x` inside a primitive body.
    fn prim_force(
        &mut self,
        p: agda_syntax::builtin::PrimitiveId,
        f: QNameId,
        arity: u32,
        spine: Spine,
        idx: usize,
    ) -> TCM<Focus> {
        let Some(thunk) = spine[idx].elim.applied() else {
            // Guarded by `enter_prim`.
            return crate::monad::base::impossible();
        };
        self.ctrl.push(Frame::PrimArg(Box::new(PrimArgFrame {
            p,
            f,
            arity,
            spine,
            idx,
            thunk,
        })));
        self.force(thunk, SmallVec::new())
    }

    /// Has spine slot `idx` already been reduced?
    fn prim_reduced(&self, spine: &Spine, idx: usize) -> bool {
        spine[idx].reduced.is_some()
    }

    /// The whnf term in spine slot `idx`, which must have been forced.
    fn prim_arg(&mut self, tc: &mut Tc<'_>, spine: &Spine, idx: usize) -> TermId {
        let thunk = spine[idx].elim.applied().expect("prim arg is an Apply");
        self.quote(&mut tc.st.terms, thunk)
    }

    /// `redReturn v`: the primitive fired, and the *remaining* eliminations —
    /// everything past the `arity` it consumed — are applied to the result.
    fn prim_return(&mut self, v: TermId, arity: u32, spine: Spine) -> TCM<Focus> {
        let rest: Spine = spine.into_iter().skip(arity as usize).collect();
        Ok(Focus::Eval {
            term: v,
            env: NIL_ENV,
            spine: rest,
        })
    }

    /// The `Literal` in spine slot `idx`, which must already have been forced.
    ///
    /// `None` is `fromLiteral`'s non-`Lit` case, i.e. upstream's
    /// `NoReduction (reduced b)`.
    fn prim_literal(
        &mut self,
        tc: &mut Tc<'_>,
        spine: &Spine,
        idx: usize,
    ) -> Option<Literal> {
        let t = self.prim_arg(tc, spine, idx);
        match tc.st.terms.term(t) {
            Term::Lit(l) => Some(tc.st.terms.literal(l).clone()),
            _ => None,
        }
    }

    /// Go stuck the way `redBind`'s failure continuation does: the primitive
    /// does not fire, and the blocking information of the argument that
    /// refused to decode is what the result is blocked on.
    ///
    /// Passing `Blocker::always()` here instead would be a silent
    /// over-rejection: a primitive applied to an unsolved metavariable would
    /// report "stuck for no reason" rather than "stuck on `?0`", and the
    /// constraint waiting on `?0` would never be woken when it is solved.
    fn prim_stuck_on(
        &mut self,
        tc: &mut Tc<'_>,
        f: QNameId,
        spine: &Spine,
        idx: usize,
    ) -> TCM<Focus> {
        let (why, blocker) = match &spine[idx].reduced {
            Some(Blocked::Blocked(b, ())) => (NotBlocked::ReallyNotBlocked, b.clone()),
            Some(Blocked::NotBlocked(w, ())) => (*w, Blocker::always()),
            None => (NotBlocked::ReallyNotBlocked, Blocker::always()),
        };
        self.stuck_def(tc, f, spine, why, blocker)
    }



    /* -- reduceNat ------------------------------------------------------ */

    /// The `zero` and `suc` constructor names of `BUILTIN NATURAL`, from the
    /// evaluator's own registry (`ReduceCache::nat_constructors`), which
    /// binding the pragmas writes and which the whnf memo's generation counter
    /// already keeps in step.  The same registry `split_nat_literal` and
    /// `conversion::atom` read.
    fn nat_con_names(tc: &mut Tc<'_>) -> (Option<QNameId>, Option<QNameId>) {
        match tc.st.reduce_cache_mut().nat_constructors() {
            Some((z, s)) => (Some(z), Some(s)),
            None => (None, None),
        }
    }

    /// `reduceNat` (`Reduce.hs:646`), applied to a constructor value:
    ///
    /// ```haskell
    /// reduceNat v@(Con c ci []) = …  -- `zero` -> Lit (LitNat 0)
    /// reduceNat v@(Con c ci [Apply a]) | visible a && isRelevant a = do
    ///   … if c is `suc` -> inc <$!> reduce' (unArg a)
    ///   where inc (Lit (LitNat n)) = Lit (LitNat (n + 1))
    ///         inc w                = Con c ci [Apply (defaultArg w)]
    /// reduceNat v = return v
    /// ```
    ///
    /// `None` means "not a natural-number constructor, carry on". Upstream's
    /// note says `reduceNat` "can traverse the entire term"; here the `suc`
    /// case suspends on a [`Frame::SucInc`], so a user-written chain of any
    /// length is walked iteratively on the machine's control stack.
    ///
    /// Without this, `primShowNat (suc (suc zero))` was stuck where `agda`
    /// computes `"2"`: every `Nat`-consuming primitive read only literals, and
    /// whnf never produced one from constructor form.
    fn reduce_nat(
        &mut self,
        tc: &mut Tc<'_>,
        c: crate::syntax_internal::ConHeadId,
        ci: crate::syntax_internal::ConInfo,
        all: &Spine,
    ) -> Option<TCM<Focus>> {
        let name = tc.st.terms.con_head(c).name;
        let (zero, suc) = Self::nat_con_names(tc);
        if Some(name) == zero && all.is_empty() {
            let id = tc.st.terms.intern_literal(Literal::LitNat(0u32.into()));
            let v = tc.st.terms.lit(Tier::Scratch, id);
            return Some(Ok(self.value(v)));
        }
        if Some(name) != suc || all.len() != 1 {
            return None;
        }
        let SElim::Apply(info, thunk) = all[0].elim else {
            return None;
        };
        let ai = tc.st.terms.arg_info(info);
        if !agda_syntax::common::visible(ai) || !agda_syntax::common::is_relevant(ai) {
            return None;
        }
        // One frame per `suc`.  Merging consecutive ones into a count was tried
        // and is not possible here: `force` pushes an `UpdateThunk` frame
        // before evaluating, so the top of the control stack is never the
        // outer `SucInc` when the inner `suc` arrives, and merging across the
        // `UpdateThunk` would skip caching the inner thunk's value.  The cost
        // is two heap frames per level, on the machine's control stack, not the
        // Rust stack -- still iterative, and bounded by `HEAP_BUDGET_BYTES`.
        self.ctrl.push(Frame::SucInc(1, c, ci));
        Some(self.force(thunk, SmallVec::new()))
    }

    /// The argument of `k` pending `suc`s came back: `inc`, `k` times.
    #[allow(clippy::too_many_arguments)]
    fn suc_inc_resume(
        &mut self,
        tc: &mut Tc<'_>,
        k: u64,
        c: crate::syntax_internal::ConHeadId,
        ci: crate::syntax_internal::ConInfo,
        term: TermId,
        why: NotBlocked,
        blocker: Blocker,
    ) -> TCM<Focus> {
        if let Term::Lit(l) = tc.st.terms.term(term) {
            if let Literal::LitNat(n) = tc.st.terms.literal(l).clone() {
                let id = tc.st.terms.intern_literal(Literal::LitNat(n + k));
                let v = tc.st.terms.lit(Tier::Scratch, id);
                return Ok(self.value(v));
            }
        }
        // `inc w = Con c ci [Apply (defaultArg w)]`, once per pending `suc`.
        // The value is still not blocked *by* the rebuilt constructors, only by
        // whatever blocked `w`, so that is what is passed on.
        let info = tc
            .st
            .terms
            .intern_arg_info(agda_syntax::common::default_arg_info());
        let mut v = term;
        for _ in 0..k {
            v = tc.st.terms.con(
                Tier::Scratch,
                c,
                ci,
                &[crate::syntax_internal::Elim::Apply(info, v)],
            );
        }
        Ok(Focus::Value { term: v, why, blocker })
    }
    /* -- primStringFromList: `FromTerm [Char]` ------------------------- */

    /// `isCon` on a builtin constructor term (`Primitive.hs:388`): peel the
    /// lambdas a parameterised constructor may be stored under, then read the
    /// constructor's name.  `None` if the builtin is unbound or is not a
    /// constructor, in which case nothing can decode and the walk goes stuck.
    fn builtin_con_name(
        tc: &mut Tc<'_>,
        id: agda_syntax::builtin::BuiltinId,
    ) -> Option<QNameId> {
        let mut t = crate::monad::builtin::get_builtin_(tc.st, id).ok()?;
        loop {
            match tc.st.terms.term(t) {
                Term::Lam(_, abs) => t = abs.body,
                Term::Con(ch, _, _) => return Some(tc.st.terms.con_head(ch).name),
                _ => return None,
            }
        }
    }

    /// One step of `mkList` on a cell that has just been reduced to whnf.
    ///
    /// ```haskell
    /// case unArg t of
    ///   Con c ci [] | c == nil  -> return $ YesReduction NoSimplification []
    ///   Con c ci es | c == cons, Just [x,xs] <- allApplyElims es ->
    ///     redBind (toA x) … $ \y -> redBind (mkList … xs) … $ \ys -> redReturn (y : ys)
    ///   _ -> return $ NoReduction (reduced b)
    /// ```
    ///
    /// `[]` finishes the walk; `x ∷ xs` suspends to reduce `x`, remembering
    /// `xs`; anything else — a neutral, a metavariable — is `NoReduction`, so
    /// the application goes stuck on whatever the cell was blocked on.  The
    /// element is reduced *before* it is read and the tail *before* it is
    /// matched, exactly as upstream; walking the unreduced spine instead would
    /// read `primStringFromList (f x)` wrongly for any `f` that computes a list.
    fn list_walk_cell(
        &mut self,
        tc: &mut Tc<'_>,
        mut fr: ListWalkFrame,
        cell: TermId,
        why: NotBlocked,
        blocker: Blocker,
    ) -> TCM<Focus> {
        use agda_syntax::builtin::BuiltinId;
        let Term::Con(ch, _, es) = tc.st.terms.term(cell) else {
            return self.stuck_def(tc, fr.f, &fr.spine, why, blocker);
        };
        let name = tc.st.terms.con_head(ch).name;
        let nil = Self::builtin_con_name(tc, BuiltinId::BuiltinNil);
        let cons = Self::builtin_con_name(tc, BuiltinId::BuiltinCons);
        if Some(name) == nil && es.is_empty() {
            // `YesReduction … []`, then `redReturn =<< fromC (T.pack xs)`.
            let s = std::mem::take(&mut fr.acc);
            let v = crate::primitive::scalar::encode(tc, crate::primitive::scalar::Out::Text(s))?;
            return self.prim_return(v, fr.arity, fr.spine);
        }
        if Some(name) == cons {
            let spine: Vec<crate::syntax_internal::Elim> =
                tc.st.terms.elims(Tier::of(cell.raw()), es).to_vec();
            if let Some(args) = crate::conversion::all_apply_elims(&spine) {
                if let [(_, x), (_, xs)] = args[..] {
                    fr.pending_tail = Some(xs);
                    self.ctrl.push(Frame::ListWalk(Box::new(fr)));
                    return Ok(Focus::Eval {
                        term: x,
                        env: NIL_ENV,
                        spine: Spine::new(),
                    });
                }
            }
        }
        self.stuck_def(tc, fr.f, &fr.spine, why, blocker)
    }

    /// `FromTerm Integer`'s case split on the reduced argument `v`:
    /// `Con c ci [Apply u]` with `c` the builtin `pos` or `negsuc` suspends to
    /// reduce `u`; anything else is `NoReduction`.  The spine must be exactly
    /// one `Apply`, as upstream's pattern is.
    #[allow(clippy::too_many_arguments)]
    fn int_decode(
        &mut self,
        tc: &mut Tc<'_>,
        f: QNameId,
        arity: u32,
        spine: Spine,
        v: TermId,
        why: NotBlocked,
        blocker: Blocker,
    ) -> TCM<Focus> {
        use agda_syntax::builtin::BuiltinId;
        let Term::Con(ch, _, es) = tc.st.terms.term(v) else {
            return self.stuck_def(tc, f, &spine, why, blocker);
        };
        let name = tc.st.terms.con_head(ch).name;
        let negative = if Some(name) == Self::builtin_con_name(tc, BuiltinId::BuiltinIntegerPos) {
            false
        } else if Some(name) == Self::builtin_con_name(tc, BuiltinId::BuiltinIntegerNegSuc) {
            true
        } else {
            return self.stuck_def(tc, f, &spine, why, blocker);
        };
        let elims: Vec<crate::syntax_internal::Elim> =
            tc.st.terms.elims(Tier::of(v.raw()), es).to_vec();
        let [crate::syntax_internal::Elim::Apply(_, u)] = elims[..] else {
            return self.stuck_def(tc, f, &spine, why, blocker);
        };
        self.ctrl.push(Frame::IntSub(Box::new(IntSubFrame {
            f,
            arity,
            spine,
            negative,
        })));
        Ok(Focus::Eval {
            term: u,
            env: NIL_ENV,
            spine: Spine::new(),
        })
    }

    /// The subterm came back to a [`Frame::IntSub`]: `FromTerm Nat` accepts
    /// only a `LitNat` (a `zero`/`suc` chain has become one by `reduceNat`),
    /// and anything else is `NoReduction` on whatever the subterm was blocked
    /// on.  `prettyShow` on an `Integer` is `show`.
    fn int_sub_resume(
        &mut self,
        tc: &mut Tc<'_>,
        fr: IntSubFrame,
        term: TermId,
        why: NotBlocked,
        blocker: Blocker,
    ) -> TCM<Focus> {
        let n = match tc.st.terms.term(term) {
            Term::Lit(l) => match tc.st.terms.literal(l) {
                Literal::LitNat(n) => Some(n.clone()),
                _ => None,
            },
            _ => None,
        };
        let Some(n) = n else {
            return self.stuck_def(tc, fr.f, &fr.spine, why, blocker);
        };
        let s = if fr.negative {
            format!("-{}", n + 1u32)
        } else {
            n.to_string()
        };
        let v = crate::primitive::scalar::encode(tc, crate::primitive::scalar::Out::Text(s))?;
        self.prim_return(v, fr.arity, fr.spine)
    }

    /// A value came back to a [`Frame::ListWalk`]: either an element (decode it
    /// with `FromTerm Char`, then reduce the remembered tail) or a cell (hand
    /// it to [`Machine::list_walk_cell`]).
    fn list_walk_resume(
        &mut self,
        tc: &mut Tc<'_>,
        mut fr: ListWalkFrame,
        term: TermId,
        why: NotBlocked,
        blocker: Blocker,
    ) -> TCM<Focus> {
        let Some(tail) = fr.pending_tail.take() else {
            return self.list_walk_cell(tc, fr, term, why, blocker);
        };
        // `toA x` at `Char`: `fromLiteral`, i.e. a `LitChar` or nothing.
        let c = match tc.st.terms.term(term) {
            Term::Lit(l) => match tc.st.terms.literal(l) {
                Literal::LitChar(c) => char::from_u32(*c),
                _ => None,
            },
            _ => None,
        };
        let Some(c) = c else {
            return self.stuck_def(tc, fr.f, &fr.spine, why, blocker);
        };
        fr.acc.push(c);
        self.ctrl.push(Frame::ListWalk(Box::new(fr)));
        Ok(Focus::Eval {
            term: tail,
            env: NIL_ENV,
            spine: Spine::new(),
        })
    }
    /// `mkPrimFun1` / `mkPrimFun2`, as a state machine over which arguments
    /// have been forced.
    ///
    /// Upstream's shape is a `redBind` chain:
    ///
    /// ```haskell
    /// mkPrimFun2 f = ... $ \ts -> case ts of
    ///   [v,w] -> redBind (toA v) (\v' -> pure [v', notReduced w]) $ \x ->
    ///            redBind (toB w) (\w' -> ...)                     $ \y ->
    ///            redReturn =<< fromC (f x y)
    /// ```
    ///
    /// Two properties of that chain are load-bearing and are why this is a
    /// left-to-right loop rather than "force everything, then decide":
    ///
    /// * The arguments are forced **in order**, and the chain stops at the
    ///   first one that does not decode — `mkPrimFun2`'s failure continuation
    ///   for `v` passes `w` on as `notReduced w`.  Forcing `w` anyway would be
    ///   extra work on a term upstream never evaluates, and on a diverging one
    ///   it would be a hang where upstream goes stuck.
    /// * A failure is `NoReduction`, never an error: `primCharToNat x` for a
    ///   variable `x` is a perfectly good neutral term.
    fn step_prim_scalar(
        &mut self,
        tc: &mut Tc<'_>,
        p: agda_syntax::builtin::PrimitiveId,
        f: QNameId,
        arity: u32,
        spine: Spine,
    ) -> TCM<Focus> {
        let mut args: SmallVec<[Literal; 2]> = SmallVec::new();
        for idx in 0..arity as usize {
            if !self.prim_reduced(&spine, idx) {
                return self.prim_force(p, f, arity, spine, idx);
            }
            let Some(l) = self.prim_literal(tc, &spine, idx) else {
                return self.prim_stuck_on(tc, f, &spine, idx);
            };
            args.push(l);
        }
        match crate::primitive::scalar::apply(p, &args) {
            Some(out) => {
                let v = crate::primitive::scalar::encode(tc, out)?;
                self.prim_return(v, arity, spine)
            }
            // `fromLiteral`'s `Nothing`: a literal of the wrong variant, which
            // a well-typed term cannot produce.  Stuck, not an error.
            None => self.prim_stuck_on(tc, f, &spine, 0),
        }
    }

    /// `primFunImplementation`, for the primitives this port computes.
    ///
    /// Re-entrant: every `reduceB'` upstream does becomes a
    /// [`Frame::PrimArg`] and a return here with the slot's `reduced` flag
    /// set, so the function is a small state machine over "which arguments
    /// have I already forced".  That is what keeps the recursion off the Rust
    /// stack (PORTING.md: iterative on user-sized data).
    fn step_prim(
        &mut self,
        tc: &mut Tc<'_>,
        p: agda_syntax::builtin::PrimitiveId,
        f: QNameId,
        arity: u32,
        spine: Spine,
    ) -> TCM<Focus> {
        use crate::conversion::cubical::IntervalView as IV;
        use agda_syntax::builtin::PrimitiveId as P;

        // A primitive this port declares but does not compute must **refuse**,
        // never approximate: `transp` or `hcomp` reducing to the wrong face is
        // a wrong accept, and the entire content of a Kan operation is that it
        // computes.  See `crate::primitive::computes`.
        if !crate::primitive::computes(p) {
            return Err(TCErr::NotImplemented(kan_op_unimplemented(p)));
        }

        // The `mkPrimFun1`/`mkPrimFun2` rows — `Agda.Builtin.{Char,Word,String}`
        // — are a separate state machine, because their shape is not the
        // cubical one: force the first `arity` arguments, decode each as a
        // `Literal`, and either fire or go stuck on the argument that refused
        // to decode.  See `Machine::step_prim_scalar`.
        if crate::primitive::scalar::is_scalar_row(p) {
            return self.step_prim_scalar(tc, p, f, arity, spine);
        }

        match p {
            // `mkPrimFun1 T.pack` over `FromTerm [Char]`: reduce the list,
            // then walk it in `Frame::ListWalk`.
            P::PrimStringFromList => {
                if !self.prim_reduced(&spine, 0) {
                    return self.prim_force(p, f, arity, spine, 0);
                }
                let cell = self.prim_arg(tc, &spine, 0);
                let (why, blocker) = match &spine[0].reduced {
                    Some(Blocked::Blocked(b, ())) => (NotBlocked::ReallyNotBlocked, b.clone()),
                    Some(Blocked::NotBlocked(w, ())) => (*w, Blocker::always()),
                    None => (NotBlocked::ReallyNotBlocked, Blocker::always()),
                };
                let fr = ListWalkFrame {
                    f,
                    arity,
                    spine,
                    acc: String::new(),
                    pending_tail: None,
                };
                self.list_walk_cell(tc, fr, cell, why, blocker)
            }
            // `mkPrimFun1 (T.pack . prettyShow :: Integer -> Text)` over
            // `FromTerm Integer`: reduce the argument, match `pos u` or
            // `negsuc u`, then reduce `u` in `Frame::IntSub`.
            P::PrimShowInteger => {
                if !self.prim_reduced(&spine, 0) {
                    return self.prim_force(p, f, arity, spine, 0);
                }
                let v = self.prim_arg(tc, &spine, 0);
                let (why, blocker) = match &spine[0].reduced {
                    Some(Blocked::Blocked(b, ())) => (NotBlocked::ReallyNotBlocked, b.clone()),
                    Some(Blocked::NotBlocked(w, ())) => (*w, Blocker::always()),
                    None => (NotBlocked::ReallyNotBlocked, Blocker::always()),
                };
                self.int_decode(tc, f, arity, spine, v, why, blocker)
            }
            // `primPartial'` / `primPartialP'`: arity 0, `redReturn v` for a
            // fixed `v`.
            P::PrimPartial => {
                let v = crate::primitive::cubical::partial_value(tc)?;
                self.prim_return(v, 0, spine)
            }
            P::PrimPartialP => {
                let v = crate::primitive::cubical::partial_p_value(tc)?;
                self.prim_return(v, 0, spine)
            }

            // `primINeg'`: De Morgan.
            P::PrimINeg => {
                if !self.prim_reduced(&spine, 0) {
                    return self.prim_force(p, f, arity, spine, 0);
                }
                let x = self.prim_arg(tc, &spine, 0);
                match crate::conversion::cubical::interval_view(tc, x) {
                    // "We force the argument in case it happens to be an
                    // interval expression, but it's quite possible that it's
                    // _not_.  In those cases, negation is stuck."
                    IV::OTerm(_) => {
                        self.stuck_def(tc, f, &spine, NotBlocked::ReallyNotBlocked, Blocker::always())
                    }
                    v => {
                        let Some(t) = de_morgan_view(tc, v) else {
                            return self.stuck_def(
                                tc,
                                f,
                                &spine,
                                NotBlocked::ReallyNotBlocked,
                                Blocker::always(),
                            );
                        };
                        self.prim_return(t, arity, spine)
                    }
                }
            }

            // `primIBin unit absorber`, shared by `primIMin'` (unit `i1`,
            // absorber `i0`) and `primIMax'` (unit `i0`, absorber `i1`).
            P::PrimIMin | P::PrimIMax => {
                let min = p == P::PrimIMin;
                let is_absorber = |v: &IV| {
                    if min {
                        matches!(v, IV::IZero)
                    } else {
                        matches!(v, IV::IOne)
                    }
                };
                let is_unit = |v: &IV| {
                    if min {
                        matches!(v, IV::IOne)
                    } else {
                        matches!(v, IV::IZero)
                    }
                };
                // "Evaluation here is short-circuiting: if the LHS is either
                // the absorbing or unit element, then the RHS does not
                // matter."
                if !self.prim_reduced(&spine, 0) {
                    return self.prim_force(p, f, arity, spine, 0);
                }
                let x = self.prim_arg(tc, &spine, 0);
                let ix = crate::conversion::cubical::interval_view(tc, x);
                if is_absorber(&ix) {
                    let Some(t) = crate::conversion::cubical::interval_unview(tc, ix) else {
                        return self.stuck_def(
                            tc,
                            f,
                            &spine,
                            NotBlocked::ReallyNotBlocked,
                            Blocker::always(),
                        );
                    };
                    return self.prim_return(t, arity, spine);
                }
                if is_unit(&ix) {
                    let y = self.prim_arg_unreduced(tc, &spine, 1);
                    return self.prim_return(y, arity, spine);
                }
                // "And in the case where the LHS is stuck, we can make
                // progress by comparing the LHS to the absorbing/unit
                // elements."
                if !self.prim_reduced(&spine, 1) {
                    return self.prim_force(p, f, arity, spine, 1);
                }
                let y = self.prim_arg(tc, &spine, 1);
                let iy = crate::conversion::cubical::interval_view(tc, y);
                if is_absorber(&iy) {
                    let Some(t) = crate::conversion::cubical::interval_unview(tc, iy) else {
                        return self.stuck_def(
                            tc,
                            f,
                            &spine,
                            NotBlocked::ReallyNotBlocked,
                            Blocker::always(),
                        );
                    };
                    return self.prim_return(t, arity, spine);
                }
                if is_unit(&iy) {
                    return self.prim_return(x, arity, spine);
                }
                self.stuck_def(tc, f, &spine, NotBlocked::ReallyNotBlocked, Blocker::always())
            }

            // `primPOr`: `[l, i, j, A, u, v]`.
            P::PrimPOr => {
                if !self.prim_reduced(&spine, 1) {
                    return self.prim_force(p, f, arity, spine, 1);
                }
                let i = self.prim_arg(tc, &spine, 1);
                match crate::conversion::cubical::interval_view(tc, i) {
                    IV::IOne => {
                        let u = self.prim_arg_unreduced(tc, &spine, 4);
                        self.prim_return(u, arity, spine)
                    }
                    IV::IZero => {
                        let v = self.prim_arg_unreduced(tc, &spine, 5);
                        self.prim_return(v, arity, spine)
                    }
                    _ => {
                        if !self.prim_reduced(&spine, 2) {
                            return self.prim_force(p, f, arity, spine, 2);
                        }
                        let j = self.prim_arg(tc, &spine, 2);
                        match crate::conversion::cubical::interval_view(tc, j) {
                            IV::IOne => {
                                let v = self.prim_arg_unreduced(tc, &spine, 5);
                                self.prim_return(v, arity, spine)
                            }
                            IV::IZero => {
                                let u = self.prim_arg_unreduced(tc, &spine, 4);
                                self.prim_return(u, arity, spine)
                            }
                            _ => self.stuck_def(
                                tc,
                                f,
                                &spine,
                                NotBlocked::ReallyNotBlocked,
                                Blocker::always(),
                            ),
                        }
                    }
                }
            }

            // `primTransHComp` (`TypeChecking/Primitive/Cubical.hs`), for both
            // commands: the `IOne` case, the `NoReduction` fallback, and the
            // dispatch on the family's head.  See `reduce/kan.rs`.
            P::PrimTrans | P::PrimHComp => self.trans_hcomp(tc, p, f, arity, spine),

            // `primComp`: the `IOne` short-circuit, and otherwise `mkComp`,
            // i.e. `hcomp` of `transp`s.  See `reduce/kan.rs`.
            P::PrimComp => self.prim_comp(tc, p, f, arity, spine),

            // ```haskell
            // [a,bA,phi,u,x] -> do
            //   sphi <- reduceB' phi
            //   case view (unArg (ignoreBlocking sphi)) of
            //     IOne -> redReturn =<< (return (unArg u) <..> getTerm … BuiltinItIsOne)
            //     _ -> do
            //       sx <- reduceB' x
            //       mSubIn <- getBuiltinName' builtinSubIn
            //       case unArg (ignoreBlocking sx) of
            //         Def q [_,_,_, Apply t] | Just q == mSubIn -> redReturn (unArg t)
            //         _ -> NoReduction …
            // ```
            //
            // **Both equations, so this one is not partial.**  That is why the
            // `_` arm here goes *stuck* rather than refusing: upstream's
            // `NoReduction` is the whole of the remaining behaviour, so
            // reproducing it is faithful rather than approximate, and
            // `primSubOut` is correspondingly off
            // [`must_refuse_rather_than_stick`].
            P::PrimSubOut => {
                if !self.prim_reduced(&spine, 2) {
                    return self.prim_force(p, f, arity, spine, 2);
                }
                let phi = self.prim_arg(tc, &spine, 2);
                if matches!(crate::conversion::cubical::interval_view(tc, phi), IV::IOne) {
                    let u = self.prim_arg_unreduced(tc, &spine, 3);
                    let one = crate::monad::builtin::get_builtin_(
                        tc.st,
                        agda_syntax::builtin::BuiltinId::BuiltinItIsOne,
                    )?;
                    let mut i = agda_syntax::common::default_arg_info();
                    agda_syntax::common::LensRelevance::set_relevance(
                        &mut i,
                        agda_syntax::common::irrelevant(),
                    );
                    let o = tc.st.terms.intern_arg_info(i);
                    let v = apply_elims(
                        &mut tc.st.terms,
                        Tier::Scratch,
                        u,
                        &[Elim::Apply(o, one)],
                    );
                    return self.prim_return(v, arity, spine);
                }
                if !self.prim_reduced(&spine, 4) {
                    return self.prim_force(p, f, arity, spine, 4);
                }
                let x = self.prim_arg(tc, &spine, 4);
                let sub_in = crate::monad::builtin::get_builtin_name(
                    tc.st,
                    agda_syntax::builtin::BuiltinId::BuiltinSubIn,
                );
                if let Term::Def(q, _) = tc.st.terms.term(x) {
                    // `Def q [_,_,_, Apply t]`: exactly four eliminations, the
                    // last an `Apply`.  Upstream's pattern is positional, so a
                    // `subIn` that is not saturated does **not** match and the
                    // primitive stays stuck.
                    let es: Vec<Elim> = tc.st.terms.spine(x).to_vec();
                    if Some(q) == sub_in && es.len() == 4 {
                        if let Some(t) = es[3].is_apply() {
                            return self.prim_return(t, arity, spine);
                        }
                    }
                }
                self.stuck_def(tc, f, &spine, NotBlocked::ReallyNotBlocked, Blocker::always())
            }

            // ```haskell
            // primGlue' … primFun 6 $ \case
            //   [la,lb,a,phi,t,e] -> do
            //     sphi <- reduceB' phi
            //     case view $ unArg $ ignoreBlocking $ sphi of
            //       -- "If @φ = i1@ then we reduce to @T 1=1@, since @Glue@ is
            //       -- also a Kan operation."
            //       IOne -> redReturn $ unArg t `apply` [argN one]
            //       -- "Otherwise we're a regular ol' type."
            //       _    -> return (NoReduction …)
            // ```
            //
            // **Both equations, so this one is not partial**, and the `_` arm
            // goes stuck rather than refusing.  `Glue φ A (T , e)` at `φ ≠ i1`
            // genuinely *is* a neutral type former — there is no face for it to
            // land on and nothing for it to compute — so `NoReduction` is
            // upstream's whole remaining behaviour and reproducing it is
            // faithful.  That is `primSubOut`'s argument, not `primHComp`'s.
            P::PrimGlue => {
                if !self.prim_reduced(&spine, 3) {
                    return self.prim_force(p, f, arity, spine, 3);
                }
                let phi = self.prim_arg(tc, &spine, 3);
                if matches!(crate::conversion::cubical::interval_view(tc, phi), IV::IOne) {
                    let t = self.prim_arg_unreduced(tc, &spine, 4);
                    let v = apply_it_is_one(tc, t, false)?;
                    return self.prim_return(v, arity, spine);
                }
                self.stuck_def(tc, f, &spine, NotBlocked::ReallyNotBlocked, Blocker::always())
            }

            // ```haskell
            // prim_glue' … primFun 8 $ \case
            //   [la, lb, bA, phi, bT, e, t, a] -> do
            //     sphi <- reduceB' phi
            //     case view $ unArg $ ignoreBlocking $ sphi of
            //       -- "When @φ = 1@ then @t : T@ is totally defined."
            //       IOne -> redReturn $ unArg t `apply` [argN one]
            //       -- "Otherwise we'll just wait to get unglued."
            //       _    -> return (NoReduction …)
            // ```
            //
            // **Both equations.**  `glue t a` at `φ ≠ i1` is a constructor and
            // not a computation; see the `PrimGlue` arm above.  Note the index:
            // `t` is argument **6**, not 4 — `prim^glue` takes `bT` and `e`
            // hidden before the partial element, so a transcription that reused
            // `primGlue`'s slot numbers would return the *type family* where the
            // element belongs, and it would be well-typed nowhere and caught at
            // once; the danger in this family is elsewhere.
            P::Prim_glue => {
                if !self.prim_reduced(&spine, 3) {
                    return self.prim_force(p, f, arity, spine, 3);
                }
                let phi = self.prim_arg(tc, &spine, 3);
                if matches!(crate::conversion::cubical::interval_view(tc, phi), IV::IOne) {
                    let t = self.prim_arg_unreduced(tc, &spine, 6);
                    let v = apply_it_is_one(tc, t, false)?;
                    return self.prim_return(v, arity, spine);
                }
                self.stuck_def(tc, f, &spine, NotBlocked::ReallyNotBlocked, Blocker::always())
            }

            // ```haskell
            // prim_unglue' … primFun 7 $ \case
            //   [la, lb, bA, phi, bT, e, b] -> do
            //     sphi <- reduceB' phi
            //     case view $ unArg $ ignoreBlocking $ sphi of
            //       IOne -> do
            //         let argOne = setRelevance irrelevant $ argN one
            //         tEFun <- getTerm (getBuiltinId builtin_unglue) builtinEquivFun
            //         redReturn $ tEFun `apply`
            //           [lb, la, argH $ unArg bT `apply` [argOne], bA,
            //            argN $ unArg e `apply` [argOne], b]
            //       _ -> do
            //         sb <- reduceB' b
            //         case unArg $ ignoreBlocking $ sb of
            //           -- 1. unglue (glue a) = a
            //           Def q es | Just [_,_,_,_,_,_,_,a] <- allApplyElims es
            //                    , Just q == mglue -> redReturn $ unArg a
            //           -- 2. unglue (transp (λ i → Glue …) r u0)
            //           Def q [Apply l, Apply bA, Apply r, Apply u0] | Just q == mtransp -> …
            //           -- 3. unglue (hcomp u u0)
            //           Def q [Apply l,Apply bA,Apply r,Apply u,Apply u0] | Just q == mhcomp -> …
            //           _ -> return (NoReduction …)
            // ```
            //
            // All four are here.  Cases 2 and 3 defer to `doGlueKanOp` at
            // `TermPosition::Eliminated` (`cub::glue::do_glue_kan_op`), through
            // [`unglue_kan_case`], whose doc has the one deviation (the
            // fallback keeps the `unglue`'s own arguments).
            P::Prim_unglue => {
                if !self.prim_reduced(&spine, 3) {
                    return self.prim_force(p, f, arity, spine, 3);
                }
                let phi = self.prim_arg(tc, &spine, 3);
                if matches!(crate::conversion::cubical::interval_view(tc, phi), IV::IOne) {
                    let la = self.prim_arg_full(tc, &spine, 0);
                    let lb = self.prim_arg_full(tc, &spine, 1);
                    let ba = self.prim_arg_full(tc, &spine, 2);
                    let bt = self.prim_arg_unreduced(tc, &spine, 4);
                    let e = self.prim_arg_unreduced(tc, &spine, 5);
                    let bv = self.prim_arg_full(tc, &spine, 6);
                    let v = unglue_at_one(tc, la, lb, ba, bt, e, bv)?;
                    return self.prim_return(v, arity, spine);
                }
                if !self.prim_reduced(&spine, 6) {
                    return self.prim_force(p, f, arity, spine, 6);
                }
                let b = self.prim_arg(tc, &spine, 6);
                if let Term::Def(q, _) = tc.st.terms.term(b) {
                    let es: Vec<Elim> = tc.st.terms.spine(b).to_vec();
                    let name = |n| crate::monad::builtin::get_primitive_name(tc.st, n);
                    // Case 1: `unglue (glue t a) = a`.  Upstream's guard is
                    // `Just [_,_,_,_,_,_,_,a] <- allApplyElims es` — **eight
                    // eliminations and every one of them an `Apply`**, not just
                    // the eighth.  `all_apply_elims` here is that, and it
                    // matters: the base is read positionally, so a spine with a
                    // projection in it would put some other term in slot 7.
                    if Some(q) == name(P::Prim_glue) {
                        if let Some(vs) = all_apply_elims(&es) {
                            if vs.len() == 8 {
                                return self.prim_return(vs[7], arity, spine);
                            }
                        }
                    }
                    // Cases 2 and 3: defer to `doGlueKanOp … Eliminated`.
                    let (m_trans, m_hcomp) = (name(P::PrimTrans), name(P::PrimHComp));
                    let m_glue = name(P::PrimGlue);
                    if let Some(v) =
                        unglue_kan_case(tc, q, &es, m_trans, m_hcomp, |tc, g| match g {
                            UnglueFam::Transp(r, u0, fam) => {
                                let (Term::Def(h, _), Some(gs)) =
                                    (tc.st.terms.term(fam), all_apply_elims(tc.st.terms.spine(fam)))
                                else {
                                    return Ok(None);
                                };
                                if Some(h) != m_glue || gs.len() != 6 {
                                    return Ok(None);
                                }
                                let op = KanOperation::TranspOp { cofib: r, base: u0 };
                                let g6 = [gs[0], gs[1], gs[2], gs[3], gs[4], gs[5]];
                                kan_eliminated(cub::glue::do_glue_kan_op(
                                    tc,
                                    op,
                                    true,
                                    g6,
                                    TermPosition::Eliminated,
                                )?)
                            }
                            UnglueFam::HComp(r, u, u0, fam) => {
                                let (Term::Def(h, _), Some(gs)) =
                                    (tc.st.terms.term(fam), all_apply_elims(tc.st.terms.spine(fam)))
                                else {
                                    return Ok(None);
                                };
                                if Some(h) != m_glue || gs.len() != 6 {
                                    return Ok(None);
                                }
                                let op = KanOperation::HCompOp { cofib: r, sides: u, base: u0 };
                                let g6 = [gs[0], gs[1], gs[2], gs[3], gs[4], gs[5]];
                                kan_eliminated(cub::glue::do_glue_kan_op(
                                    tc,
                                    op,
                                    false,
                                    g6,
                                    TermPosition::Eliminated,
                                )?)
                            }
                        })?
                    {
                        return match v {
                            Ok(v) => self.prim_return(v, arity, spine),
                            Err(blk) => self.stuck_def(tc, f, &spine, blk.0, blk.1),
                        };
                    }
                }
                self.stuck_def(tc, f, &spine, NotBlocked::ReallyNotBlocked, Blocker::always())
            }

            // ```haskell
            // prim_glueU' … primFun 6 $ \ts -> case ts of
            //   [la,phi,bT,bA,t,a] -> do
            //     sphi <- reduceB' phi
            //     case view $ unArg $ ignoreBlocking $ sphi of
            //       IOne -> redReturn $ unArg t `apply` [argN one]
            //       _    -> return (NoReduction …)
            // ```
            //
            // **Both equations**, as `prim^glue`'s are, and for the same
            // reason.  `t` is argument 4 here.
            //
            // # Unreachable today, and deliberately kept
            //
            // `prim^glueU` is **withheld** — `crate::primitive::computes` does
            // not list it and `primitive_impl` does not answer for it — so no
            // file can declare it and nothing reaches this arm.  See
            // `crate::primitive::cubical::hcompu`'s header: what is missing is
            // not this reduction but a `checkPrimitive` that can match the
            // ported *type* against `HCompU.agda`'s own declaration.  The arm
            // stays because it is complete and because turning the primitive on
            // must not also mean re-deriving it; the `computes` gate at the top
            // of `step_prim` is what keeps it dormant, and that is one place,
            // not two.
            P::Prim_glueU => {
                if !self.prim_reduced(&spine, 1) {
                    return self.prim_force(p, f, arity, spine, 1);
                }
                let phi = self.prim_arg(tc, &spine, 1);
                if matches!(crate::conversion::cubical::interval_view(tc, phi), IV::IOne) {
                    let t = self.prim_arg_unreduced(tc, &spine, 4);
                    let v = apply_it_is_one(tc, t, false)?;
                    return self.prim_return(v, arity, spine);
                }
                self.stuck_def(tc, f, &spine, NotBlocked::ReallyNotBlocked, Blocker::always())
            }

            // ```haskell
            // prim_unglueU' … primFun 5 $ \case
            //   [la,phi,bT,bA,b] -> do
            //     sphi <- reduceB' phi
            //     case view $ unArg $ ignoreBlocking $ sphi of
            //       -- "Case where the hcomp has reduced away: Transport
            //       -- backwards along the partial element we've glued."
            //       IOne -> redReturn <=< runNamesT [] $
            //         pure tTransp <#> lam "i" (\ _ -> la)
            //                      <@> lam "i" (\ i -> bT <@> ineg i <..> pure one)
            //                      <@> pure iZ <@> b
            //       _ -> do
            //         sb <- reduceB' b
            //         case unArg $ ignoreBlocking $ sb of
            //           Def q es | Just [_,_,_,_,_,a] <- allApplyElims es
            //                    , Just q == mglueU -> redReturn $ unArg a
            //           Def q [Apply l, Apply bA, Apply r, Apply u0] | Just q == mtransp -> …
            //           Def q [Apply l,Apply bA,Apply r,Apply u,Apply u0] | Just q == mhcomp -> …
            //           _ -> return (NoReduction …)
            // ```
            //
            // All four, exactly as `prim^unglue`; the two deferring cases go
            // to `doHCompUKanOp … Eliminated` (`cub::hcompu::do_hcomp_u_kan_op`).
            //
            // Note what the `IOne` equation does **not** do: it builds a
            // `primTransp` term and returns it, it does not evaluate one.  No
            // face is decided here; `primTransp`'s own arm does that.
            P::Prim_unglueU => {
                if !self.prim_reduced(&spine, 1) {
                    return self.prim_force(p, f, arity, spine, 1);
                }
                let phi = self.prim_arg(tc, &spine, 1);
                if matches!(crate::conversion::cubical::interval_view(tc, phi), IV::IOne) {
                    let la = self.prim_arg_unreduced(tc, &spine, 0);
                    let bt = self.prim_arg_unreduced(tc, &spine, 2);
                    let bv = self.prim_arg_unreduced(tc, &spine, 4);
                    let v = unglue_u_at_one(tc, la, bt, bv)?;
                    return self.prim_return(v, arity, spine);
                }
                if !self.prim_reduced(&spine, 4) {
                    return self.prim_force(p, f, arity, spine, 4);
                }
                let b = self.prim_arg(tc, &spine, 4);
                if let Term::Def(q, _) = tc.st.terms.term(b) {
                    let es: Vec<Elim> = tc.st.terms.spine(b).to_vec();
                    let name = |n| crate::monad::builtin::get_primitive_name(tc.st, n);
                    // `Just [_,_,_,_,_, a] <- allApplyElims es`; see the same
                    // case in `Prim_unglue` on why it is every elimination and
                    // not only the last.
                    if Some(q) == name(P::Prim_glueU) {
                        if let Some(vs) = all_apply_elims(&es) {
                            if vs.len() == 6 {
                                return self.prim_return(vs[5], arity, spine);
                            }
                        }
                    }
                    // Transport and compose: defer to `doHCompUKanOp …
                    // Eliminated`.  Upstream's family test is
                    // `Def h es | Just [la,_,phi,bT,bA] <- allApplyElims es,
                    // Just h == mHCompU` — the `hcomp`'s own level, and *no*
                    // check that its type argument is a universe; both as
                    // written (see `do_hcomp_u_kan_op`'s "Levels").
                    let (m_trans, m_hcomp) = (name(P::PrimTrans), name(P::PrimHComp));
                    let hcu = |tc: &mut Tc<'_>, fam: TermId| -> Option<[TermId; 4]> {
                        let Term::Def(h, _) = tc.st.terms.term(fam) else {
                            return None;
                        };
                        let gs = all_apply_elims(tc.st.terms.spine(fam))?;
                        (Some(h) == m_hcomp && gs.len() == 5).then(|| [gs[0], gs[2], gs[3], gs[4]])
                    };
                    if let Some(v) =
                        unglue_kan_case(tc, q, &es, m_trans, m_hcomp, |tc, g| match g {
                            UnglueFam::Transp(r, u0, fam) => {
                                let Some(h4) = hcu(tc, fam) else { return Ok(None) };
                                let op = KanOperation::TranspOp { cofib: r, base: u0 };
                                kan_eliminated(cub::hcompu::do_hcomp_u_kan_op(
                                    tc,
                                    op,
                                    true,
                                    h4,
                                    TermPosition::Eliminated,
                                )?)
                            }
                            UnglueFam::HComp(r, u, u0, fam) => {
                                let Some(h4) = hcu(tc, fam) else { return Ok(None) };
                                let op = KanOperation::HCompOp { cofib: r, sides: u, base: u0 };
                                kan_eliminated(cub::hcompu::do_hcomp_u_kan_op(
                                    tc,
                                    op,
                                    false,
                                    h4,
                                    TermPosition::Eliminated,
                                )?)
                            }
                        })?
                    {
                        return match v {
                            Ok(v) => self.prim_return(v, arity, spine),
                            Err(blk) => self.stuck_def(tc, f, &spine, blk.0, blk.1),
                        };
                    }
                }
                self.stuck_def(tc, f, &spine, NotBlocked::ReallyNotBlocked, Blocker::always())
            }

            // ```haskell
            // primFaceForall' … primFun 1 $ \case
            //   [phi] -> do
            //     sphi <- reduceB' phi
            //     case unArg $ ignoreBlocking $ sphi of
            //       Lam _ t -> do
            //         t <- reduce' t
            //         case t of
            //           NoAbs _ t -> redReturn t
            //           Abs _ t -> maybe (return $ NoReduction [reduced sphi]) redReturn
            //                        =<< toFaceMapsPrim t
            //       _ -> return (NoReduction [reduced sphi])
            // ```
            //
            // **All four equations.**  `∀ i. φ` is a face-lattice operation and
            // not a Kan operation: it decides no face and returns no element, so
            // a stuck `primFaceForall` is a genuine neutral of `I` and the two
            // `NoReduction`s are faithful rather than approximate.
            //
            // # Deviation from the Haskell original
            //
            // `reduce' t` on the `Abs`, upstream, reduces *under the binder*.
            // This machine reduces to whnf and the spine slot it already forced
            // is the lambda, so the body arrives unreduced.  The consequence is
            // one-sided: `decomposeInterval` sees fewer interval expressions in
            // `IntervalView` form and puts more of them in the leftover-neutral
            // list, where they are `∀`-wrapped rather than solved.  That is a
            // **coarser** `∀`, i.e. one that is `i0` at least as often as
            // upstream's, so a face this port computes is a face upstream also
            // computes.  It is recorded here rather than hidden because it is
            // the kind of asymmetry that has to be argued, not assumed.
            P::PrimFaceForall => {
                if !self.prim_reduced(&spine, 0) {
                    return self.prim_force(p, f, arity, spine, 0);
                }
                let phi = self.prim_arg(tc, &spine, 0);
                let Term::Lam(_, body) = tc.st.terms.term(phi) else {
                    return self.stuck_def(
                        tc,
                        f,
                        &spine,
                        NotBlocked::ReallyNotBlocked,
                        Blocker::always(),
                    );
                };
                match body.kind {
                    // `NoAbs _ t -> redReturn t`: the family is constant, so
                    // `∀ i. φ` is `φ`.
                    AbsKind::NoAbs => self.prim_return(body.body, arity, spine),
                    AbsKind::Abs => match face_forall(tc, body.body)? {
                        Some(v) => self.prim_return(v, arity, spine),
                        None => self.stuck_def(
                            tc,
                            f,
                            &spine,
                            NotBlocked::ReallyNotBlocked,
                            Blocker::always(),
                        ),
                    },
                }
            }

            // `computes` is the only gate, and it is a `matches!` over the
            // arms above; anything else reaching here is a bug in that
            // function rather than a gap, so it refuses rather than guessing.
            _ => Err(TCErr::NotImplemented(
                "a primitive crate::primitive::computes claims but reduce.rs does not implement",
            )),
        }
    }

    /// The term in spine slot `idx` **without** forcing it — upstream's
    /// `unArg u`, which is the *unreduced* argument.
    fn prim_arg_unreduced(&mut self, tc: &mut Tc<'_>, spine: &Spine, idx: usize) -> TermId {
        let thunk = spine[idx].elim.applied().expect("prim arg is an Apply");
        self.quote(&mut tc.st.terms, thunk)
    }

    /// The spine slot as upstream's `Arg Term`: the `ArgInfo` it arrived with,
    /// together with the **unreduced** term.
    ///
    /// For the sites that pass an argument straight through — `prim^unglue`'s
    /// `tEFun `apply` [lb, la, …, bA, …, b]` is the only one today — where
    /// upstream applies the `Arg` from `ts` and so keeps its hiding.  Writing
    /// `argN` there instead would make `equivFun`'s four implicit arguments
    /// explicit and the application would be ill-formed.
    fn prim_arg_full(
        &mut self,
        tc: &mut Tc<'_>,
        spine: &Spine,
        idx: usize,
    ) -> (ArgInfoId, TermId) {
        // `enter_prim` has already checked that the first `arity` eliminations
        // are `Apply`s, and every caller of this is inside that prefix.
        let SElim::Apply(info, thunk) = spine[idx].elim else {
            unreachable!("prim arg {idx} is an Apply")
        };
        (info, self.quote(&mut tc.st.terms, thunk))
    }

    fn stuck_def(
        &mut self,
        tc: &mut Tc<'_>,
        f: QNameId,
        spine: &Spine,
        why: NotBlocked,
        blocker: Blocker,
    ) -> TCM<Focus> {
        let es = self.quote_spine(&mut tc.st.terms, spine);
        let v = tc.st.terms.def(Tier::Scratch, f, &es);
        Ok(Focus::Value {
            term: v,
            why,
            blocker,
        })
    }

    /// `match'`: one step of the case-tree walk.
    fn step_match(&mut self, tc: &mut Tc<'_>, m: MatchState) -> TCM<Focus> {
        let node = match resolve(&m.root, &m.path) {
            Some(n) => n.clone(),
            None => return self.backtrack(tc, m),
        };
        match node {
            CompiledClauses::Fail(_) => {
                let why = m.why.join(NotBlocked::AbsurdMatch);
                let blocker = m.blocker.clone();
                self.stuck_def(tc, m.f, &m.orig, why, blocker)
            }
            CompiledClauses::Done(d) => self.finish_done(tc, &m, &d),
            CompiledClauses::Case(arg, bs) => {
                let n = arg.thing as usize;
                if n >= m.spine.len() {
                    let why = m.why.join(NotBlocked::Underapplied);
                    let blocker = m.blocker.clone();
                    return self.stuck_def(tc, m.f, &m.orig, why, blocker);
                }
                match m.spine[n].elim {
                    SElim::Proj(_, p) => self.split_proj(tc, m, n, &bs, p),
                    SElim::Apply(_, thunk) | SElim::IApply(_, _, thunk) => {
                        if m.spine[n].reduced.is_none() {
                            // Suspend.  This is the frame that keeps
                            // `f (f (f ...))` off the Rust stack.
                            let fr = CaseArgFrame {
                                st: m,
                                idx: n,
                                thunk,
                            };
                            self.ctrl.push(Frame::CaseArg(Box::new(fr)));
                            return self.force(thunk, SmallVec::new());
                        }
                        self.split_value(tc, m, n, &bs, thunk)
                    }
                }
            }
        }
    }

    fn split_proj(
        &mut self,
        tc: &mut Tc<'_>,
        mut m: MatchState,
        n: usize,
        bs: &Case<CompiledClauses>,
        p: QNameId,
    ) -> TCM<Focus> {
        if let Ok(at) = bs.con_branches.binary_search_by_key(&p, |(k, _)| *k) {
            self.push_catchall(&mut m, bs);
            m.spine.remove(n);
            m.path.push(PathStep::Con(at));
            return Ok(Focus::Match(Box::new(m)));
        }
        self.take_catchall_or_backtrack(tc, m, bs)
    }

    fn split_value(
        &mut self,
        tc: &mut Tc<'_>,
        mut m: MatchState,
        n: usize,
        bs: &Case<CompiledClauses>,
        thunk: ThunkId,
    ) -> TCM<Focus> {
        let v = match self.thunks[thunk.0 as usize].state {
            ThunkState::Whnf(v) => v,
            _ => self.quote(&mut tc.st.terms, thunk),
        };
        let arg_blocked = m.spine[n].reduced.clone();

        // An eta-record branch matches anything: expand and take it.  The
        // invariant recorded on `Case::eta_branch` is that it excludes
        // constructor and literal branches, so this test comes first.
        if let Some(eta) = bs.eta_branch.clone() {
            let (c, wa) = (eta.0, eta.1);
            if let Some(args) = self.eta_expand(tc, c, v) {
                self.push_catchall(&mut m, bs);
                self.splice(&mut m, n, &args, wa.arity as usize);
                m.path.push(PathStep::Eta);
                return Ok(Focus::Match(Box::new(m)));
            }
        }

        match tc.st.terms.term(v) {
            Term::Con(c, _, _) => {
                let cname = tc.st.terms.con_head(c).name;
                if let Ok(at) = bs.con_branches.binary_search_by_key(&cname, |(k, _)| *k) {
                    let arity = bs.con_branches[at].1.arity as usize;
                    let stored: SmallVec<[Elim; 6]> = tc.st.terms.spine(v).to_vec().into();
                    let args = self.slots_of(&stored, NIL_ENV);
                    self.push_catchall(&mut m, bs);
                    self.splice(&mut m, n, &args, arity);
                    m.path.push(PathStep::Con(at));
                    return Ok(Focus::Match(Box::new(m)));
                }
                self.take_catchall_or_backtrack(tc, m, bs)
            }
            Term::Lit(l) => {
                if let Ok(at) = bs.lit_branches.binary_search_by_key(&l, |(k, _)| *k) {
                    self.push_catchall(&mut m, bs);
                    m.spine.remove(n);
                    m.path.push(PathStep::Lit(at));
                    return Ok(Focus::Match(Box::new(m)));
                }
                if let Some(f) = self.split_nat_literal(tc, &mut m, n, bs, l)? {
                    return Ok(f);
                }
                self.take_catchall_or_backtrack(tc, m, bs)
            }
            _ => {
                // Neutral or blocked.  `fallThrough` says a non-canonical
                // scrutinee may still take the catch-all.
                if crate::monad::base::debug_constraints_enabled() {
                    eprintln!(
                        "[match] stuck scrutinee in {:?}: fall_through={:?} catchall={} cons={}",
                        m.f,
                        bs.fall_through,
                        bs.catchall_branch.is_some(),
                        bs.con_branches.len()
                    );
                }
                if bs.fall_through == Some(true) && bs.catchall_branch.is_some() {
                    return self.take_catchall_or_backtrack(tc, m, bs);
                }
                let slot = m.spine[n].clone();
                let elim = self.quote_slot(&mut tc.st.terms, &slot);
                let (why, blocker) = match arg_blocked {
                    // §4.5: a bare instantiated-`MetaV` head is the only thing
                    // that becomes `Blocked` from plain reduction.
                    Some(Blocked::Blocked(b, ())) => (m.why, m.blocker.clone().both(b)),
                    Some(Blocked::NotBlocked(w, ())) => {
                        (m.why.join(w).stuck_on(elim), m.blocker.clone())
                    }
                    None => (m.why.stuck_on(elim), m.blocker.clone()),
                };
                self.stuck_def(tc, m.f, &m.orig, why, blocker)
            }
        }
    }

    /// §4.2's literal/constructor duality for naturals.
    ///
    /// > `Lit (LitNat 0)` matches a `zero` branch, `Lit (LitNat n)` matches
    /// > `suc` by subtracting one and pushing a literal onto the spine.
    /// > Without this, `1000000 + 1` unary-expands.
    ///
    /// Inert until [`ReduceCache::set_nat_constructors`] has been told which
    /// names those are; see the module's "what is stubbed".
    fn split_nat_literal(
        &mut self,
        tc: &mut Tc<'_>,
        m: &mut MatchState,
        n: usize,
        bs: &Case<CompiledClauses>,
        l: crate::syntax_internal::LitId,
    ) -> TCM<Option<Focus>> {
        let Some((zero, suc)) = tc.st.reduce_cache_mut().nat_constructors() else {
            return Ok(None);
        };
        let Literal::LitNat(k) = tc.st.terms.literal(l).clone() else {
            return Ok(None);
        };
        let is_zero = k == BigInt::from(0u32);
        let want = if is_zero { zero } else { suc };
        let Ok(at) = bs.con_branches.binary_search_by_key(&want, |(k, _)| *k) else {
            return Ok(None);
        };
        self.push_catchall(m, bs);
        if is_zero {
            m.spine.remove(n);
        } else {
            let lid = tc.st.terms.intern_literal(Literal::LitNat(k - BigInt::from(1u32)));
            let t = tc.st.terms.lit(Tier::Scratch, lid);
            let p = self.value_thunk(t);
            let info = tc
                .st
                .terms
                .intern_arg_info(agda_syntax::common::default_arg_info());
            let args: Spine = SmallVec::from_vec(vec![Slot {
                elim: SElim::Apply(info, p),
                reduced: Some(Blocked::not_blocked(())),
            }]);
            self.splice(m, n, &args, 1);
        }
        m.path.push(PathStep::Con(at));
        Ok(Some(Focus::Match(Box::new(m.clone()))))
    }

    /// Replace slot `n` by the last `arity` of `args`.
    ///
    /// The case tree's arity is authoritative: a `Con` spine may carry erased
    /// data parameters in front of the constructor's own arguments.
    fn splice(&mut self, m: &mut MatchState, n: usize, args: &Spine, arity: usize) {
        let mut spine: Spine = SmallVec::with_capacity(m.spine.len() + arity);
        spine.extend(m.spine[..n].iter().cloned());
        let start = args.len().saturating_sub(arity);
        spine.extend(args[start..].iter().cloned());
        spine.extend(m.spine[n + 1..].iter().cloned());
        m.spine = spine;
    }

    fn push_catchall(&mut self, m: &mut MatchState, bs: &Case<CompiledClauses>) {
        if bs.catchall_branch.is_some() {
            let mut path = m.path.clone();
            path.push(PathStep::Catchall);
            m.catchalls.push(CatchAll {
                path,
                spine: m.spine.clone(),
            });
        }
    }

    fn take_catchall_or_backtrack(
        &mut self,
        tc: &mut Tc<'_>,
        mut m: MatchState,
        bs: &Case<CompiledClauses>,
    ) -> TCM<Focus> {
        if bs.catchall_branch.is_some() {
            // Take this node's own catch-all.  Nothing is popped: the stack
            // holds the catch-alls of the nodes we descended *through*, which
            // are still live alternatives if this branch fails deeper.
            m.path.push(PathStep::Catchall);
            return Ok(Focus::Match(Box::new(m)));
        }
        self.backtrack(tc, m)
    }

    fn backtrack(&mut self, tc: &mut Tc<'_>, mut m: MatchState) -> TCM<Focus> {
        match m.catchalls.pop() {
            Some(CatchAll { path, spine }) => {
                m.path = path;
                m.spine = spine;
                Ok(Focus::Match(Box::new(m)))
            }
            None => {
                let why = m.why.join(NotBlocked::MissingClauses(m.f));
                let blocker = m.blocker.clone();
                self.stuck_def(tc, m.f, &m.orig, why, blocker)
            }
        }
    }

    /// `Done xs t`: substitute the matched arguments into the body.
    fn finish_done(&mut self, tc: &mut Tc<'_>, m: &MatchState, d: &CCDone<TermId>) -> TCM<Focus> {
        let n = d.bound_vars.len();
        if m.spine.len() < n {
            let why = m.why.join(NotBlocked::Underapplied);
            let blocker = m.blocker.clone();
            return self.stuck_def(tc, m.f, &m.orig, why, blocker);
        }
        // `applySubst (parallelS (reverse (take n args))) body`: the *last*
        // bound variable is de Bruijn 0.
        let mut us: SmallVec<[TermId; 8]> = SmallVec::with_capacity(n);
        for s in m.spine[..n].iter().rev() {
            let Some(p) = s.elim.applied() else {
                return Err(TCErr::NotImplemented(
                    "a projection where a pattern variable was expected",
                ));
            };
            let u = self.quote(&mut tc.st.terms, p);
            us.push(u);
        }
        let rho = parallel_s(&mut tc.st.terms, &us);
        let body = apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, d.body);
        let rest: Spine = m.spine[n..].iter().cloned().collect();
        Ok(Focus::Eval {
            term: body,
            env: NIL_ENV,
            spine: rest,
        })
    }

    /// Eta-expand `v` at record constructor `c`: `c (v .f1) .. (v .fk)`.
    ///
    /// `None` means the eta branch must not be taken after all; see the head
    /// test below.
    ///
    /// # This used to build `Def f [Apply v]`, and that never reduces here
    ///
    /// Upstream's `CompiledClause/Match.hs` builds
    ///
    /// ```haskell
    /// Apply $ Arg ai $ relToDontCare ai $ v0 `applyE` [Proj ProjSystem f]
    /// ```
    ///
    /// — a **`Proj` elimination**, not an application of the projection as a
    /// function.  The two are interchangeable upstream because upstream gives
    /// every projection a defining clause `f (c x₀ … xₙ) = xᵢ` and compiles
    /// it, so `Def f [Apply v]` unfolds.  This port deliberately does *not*
    /// build that clause (`rules::record`, "The projection's defining clause
    /// is deliberately not built"): a projection here has no clauses and no
    /// case tree, and `Def f [Apply v]` is inert for ever.  Writing the elim
    /// the other way is also wrong for a *parameterised* record, whose
    /// projection takes the parameters before the record value — a `Proj`
    /// elim needs none of them.
    ///
    /// So the whole eta branch was dead in two ways at once: nothing built
    /// one, and had anything built one the expansion would not have reduced.
    ///
    /// # Deviation from the Haskell original
    ///
    /// `relToDontCare ai` is not applied, for the same reason
    /// [`crate::substitute`]'s `con_app` does not apply it: neither
    /// `reduce::project` nor `con_app` re-wraps an irrelevant field's value in
    /// `DontCare`, and doing it in one place only would make the three
    /// disagree.  The direction is over-rejection.
    fn eta_expand(&mut self, tc: &mut Tc<'_>, c: ConHeadId, v: TermId) -> Option<Spine> {
        // `apply_elims` panics on a head that can carry no spine and on a
        // `Lam` eliminated by a projection.  All of those are ill-typed at a
        // record type, and §8 risk 7 says report rather than panic — here
        // "report" is declining the branch, which leaves the case tree stuck
        // exactly as it was before the branch existed.  `DontCare` is declined
        // too because `apply_elims` recurses through it into a head this test
        // has not seen.
        match tc.st.terms.term(v) {
            Term::Var(..) | Term::Def(..) | Term::Con(..) | Term::MetaV(..) | Term::Dummy(..) => {}
            _ => return None,
        }
        let fields: SmallVec<[(ArgInfoId, QNameId); 8]> = {
            let raw: SmallVec<[(agda_syntax::common::ArgInfo, QNameId); 8]> = tc
                .st
                .terms
                .con_head(c)
                .fields
                .iter()
                .map(|a| (a.info.clone(), *a.un_arg()))
                .collect();
            raw.into_iter()
                .map(|(i, q)| (tc.st.terms.intern_arg_info(i), q))
                .collect()
        };
        let mut out: Spine = SmallVec::with_capacity(fields.len());
        for (info, q) in fields {
            let proj = crate::substitute::apply_elims(
                &mut tc.st.terms,
                Tier::Scratch,
                v,
                &[Elim::Proj(ProjOrigin::ProjSystem, q)],
            );
            let p = self.new_thunk(proj, NIL_ENV);
            out.push(Slot {
                elim: SElim::Apply(info, p),
                reduced: None,
            });
        }
        Some(out)
    }
}

/* -------------------------------------------------------------------------- */
/* Helpers                                                                    */
/* -------------------------------------------------------------------------- */

/// `defClauses` for a **module-application copy** of a data type or a record,
/// as a one-leaf case tree.
///
/// ```haskell
/// defClauses Defn{theDef = Datatype{dataClause = Just c}} = [c]
/// defClauses Defn{theDef = Record  {recClause  = Just c}} = [c]
/// ```
///
/// # Why this is here and not in `compiled_clause.rs`
///
/// `Monad/Signature.hs`'s `copyDef` gives a copied `Datatype`/`Record` a
/// `dataClause`/`recClause` — the single clause `M'.D xs = M.D args xs` — and
/// upstream reduces it through `unfoldDefinitionStep`'s generic arm, which
/// reads `defClauses info` and `defCompiled info`; for a `Datatype` the second
/// is `Nothing`, so the raw clause is what runs.  There is no `dataCompiled`
/// field to put a case tree in, here or upstream.
///
/// Without this, `module M' = M Nat` followed by `x : M'.D` would leave `M'.D`
/// and `M.D Nat` as two distinct rigid heads and the conversion checker would
/// reject a program `agda` accepts.  It is an **over**-rejection rather than a
/// wrong accept, which is why it is worth saying plainly that this is the one
/// place the port's "case trees only" evaluator grows a second entry point.
///
/// The clause a copy carries is `n` variable patterns and a body — that is all
/// `applySection` ever builds — so the tree is a single `Done` and the
/// existing `finish_done` does the substitution.  Anything else returns `None`
/// and the definition stays stuck, which is the safe answer.
///
/// Gated on [`Definition::copy`] first: that is one `bool` read on a path
/// every axiom and every data type takes.
fn copy_clause_tree(def: &Definition) -> Option<Rc<CompiledClauses>> {
    if !def.copy {
        return None;
    }
    let cl = match &def.the_def {
        Defn::Datatype(d) => d.clause.as_ref()?,
        Defn::Record(r) => r.clause.as_ref()?,
        _ => return None,
    };
    let body = cl.body?;
    let mut bound: Vec<agda_syntax::common::Arg<agda_utils::Symbol>> =
        Vec::with_capacity(cl.named_pats.len());
    for p in cl.named_pats.iter() {
        // Only variable patterns: a copy does not match.
        let crate::syntax_internal::Pattern::VarP(_, v) = &p.thing.thing else {
            return None;
        };
        bound.push(agda_syntax::common::Arg::new(p.info.clone(), v.name));
    }
    Some(Rc::new(CompiledClauses::Done(crate::compiled_clause::CCDone {
        clause_number: 0,
        clause_recursive: crate::syntax_internal::ClauseRecursive::NotRecursive,
        bound_vars: bound.into_boxed_slice(),
        body,
    })))
}

/* -------------------------------------------------------------------------- */
/* The cubical primitives                                                     */
/* -------------------------------------------------------------------------- */

/// `primFunArity`, for the primitives [`Machine::step_prim`] can reach.
///
/// This duplicates the arities in `crate::primitive::cubical` rather than
/// looking them up, because the lookup builds the primitive's *type* and that
/// is far too much work for the inner loop of the evaluator.  The two are kept
/// in step by `arities_agree`, below.
pub(crate) fn prim_arity(p: agda_syntax::builtin::PrimitiveId) -> u32 {
    use agda_syntax::builtin::PrimitiveId as P;
    // The `mkPrimFunN` rows keep their arity next to their body, where the `N`
    // is; duplicating it here is what `everything_that_computes_has_an_arity`
    // exists to catch, and one copy cannot drift from itself.
    if crate::primitive::scalar::is_scalar_row(p) {
        return crate::primitive::scalar::arity(p);
    }
    match p {
        P::PrimPartial | P::PrimPartialP => 0,
        P::PrimINeg => 1,
        P::PrimIMin | P::PrimIMax => 2,
        P::PrimTrans => 4,
        P::PrimHComp | P::PrimComp | P::PrimSubOut => 5,
        P::PrimPOr | P::PrimGlue => 6,
        P::Prim_unglue => 7,
        P::Prim_glue => 8,
        P::Prim_glueU => 6,
        P::Prim_unglueU => 5,
        P::PrimFaceForall => 1,
        // `mkPrimFun1 T.pack`.
        P::PrimStringFromList => 1,
        P::PrimShowInteger => 1,
        // Anything else never reaches `enter_prim`, because `primitive_of`
        // only answers for names `is_upstream_primitive` accepts and every one
        // of those that this port can *declare* is listed above.  A 0 here
        // makes such a primitive fire immediately and then refuse, which is
        // the right answer for one that does not compute.
        _ => 0,
    }
}

/// Which primitives must **refuse** rather than stay stuck when a reduction
/// needs them.
///
/// This is deliberately *not* "every primitive upstream implements".  It was,
/// for one commit, and the corpus caught it within the hour: `primLevelMax` is
/// an upstream primitive, `{-# BUILTIN LEVELMAX _⊔_ #-}` makes it a
/// `Defn::Primitive`, and it reduces here through the level machinery in
/// [`crate::conversion::levels`] and its compiled clauses — not through
/// `primFunImplementation`.  Refusing it turned `Set (a ⊔ ℓ)` into
/// `unimplemented`, which took `test/Common/Level.agda` with it and with that
/// a slice of the whole corpus.  Seven `Fail` cases that had been rejected with
/// their golden's error name went to exit 86.
///
/// So the set is the cubical operations whose *whole content* is that they
/// compute and for which a stuck term would be an approximation rather than a
/// neutral.  It once held the two Kan operations, `comp`, `Sub`'s eliminator
/// and the `Glue` family; each left it as its equations were ported whole, and
/// today it is empty (see the comment in the body).  Everything else falls
/// through to the case tree it already used.
pub(crate) fn must_refuse_rather_than_stick(p: agda_syntax::builtin::PrimitiveId) -> bool {
    use agda_syntax::builtin::PrimitiveId as P;
    matches!(
        p,
        // `primSubOut` is **not** here: both of its equations are ported, so
        // `NoReduction` is its real behaviour and not an approximation.
        //
        // Neither is the `Glue` family, and that is a *narrowing* of this set
        // rather than a relaxation of the rule it encodes.  `primGlue`,
        // `prim^glue` and `prim^glueU` have two equations each upstream and
        // both are now ported; `prim^unglue` and `prim^unglueU` have four each
        // and all four are, the two `doGlueKanOp`/`doHCompUKanOp` cases
        // included.  `primFaceForall` is ported
        // whole.  What decides membership here is not "is it cubical" but "is a
        // stuck term an approximation of an answer this port owes": a `Glue`
        // type at `φ ≠ i1` is a type former with no face to land on, so going
        // stuck there is upstream's own behaviour.
        //
        // And, since `reduce/kan.rs`, neither are `primTransp`, `primHComp` and
        // `primComp`: `primTransHComp` and `primComp` are ported whole, so the
        // `NoReduction` they give back is upstream's `NoReduction` — a real
        // neutral, not an approximation.  The one piece of them that is *not*
        // ported (the record/constructor kit applications) refuses from inside
        // `kan.rs`'s own arms.  The set is empty today; it is
        // kept, with its rule, for the next primitive that needs it.
        P::PrimTrans | P::PrimHComp | P::PrimComp if false
    )
}


/// `u <@> primIOne <..> primItIsOne`, i.e. a system applied at `i1` and at the
/// proof that `i1` is `1`.
///
/// `irrelevant` selects between `<..>` (`gApply' defaultIrrelevantArgInfo`,
/// which is what `primHComp`'s `IOne` case uses) and `argN` (which is what
/// `primComp`'s uses).  The two upstream sites genuinely differ, so the choice
/// is a parameter rather than a guess.
fn apply_one_is_one(tc: &mut Tc<'_>, u: TermId, irrelevant: bool) -> TCM<TermId> {
    use agda_syntax::builtin::BuiltinId;
    let io = crate::monad::builtin::get_builtin_(tc.st, BuiltinId::BuiltinIOne)?;
    let one = crate::monad::builtin::get_builtin_(tc.st, BuiltinId::BuiltinItIsOne)?;
    let n = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    let o = if irrelevant {
        let mut i = agda_syntax::common::default_arg_info();
        agda_syntax::common::LensRelevance::set_relevance(
            &mut i,
            agda_syntax::common::irrelevant(),
        );
        tc.st.terms.intern_arg_info(i)
    } else {
        n
    };
    Ok(apply_elims(
        &mut tc.st.terms,
        Tier::Scratch,
        u,
        &[Elim::Apply(n, io), Elim::Apply(o, one)],
    ))
}

/// `u `apply` [argN one]`: a partial element applied to `itIsOne` and to
/// nothing else, where [`apply_one_is_one`] applies it to `i1` *and* to
/// `itIsOne`.
///
/// `irrelevant` picks between `argN one` — which is what `primGlue`,
/// `prim^glue` and `prim^glueU` write — and
/// `setRelevance irrelevant $ argN one`, which is what `primSubOut` and
/// `prim^unglue`'s two `bT`/`e` applications write.  The sites genuinely
/// differ upstream and each is transcribed as written rather than normalised
/// to one of them.
fn apply_it_is_one(tc: &mut Tc<'_>, u: TermId, irrelevant: bool) -> TCM<TermId> {
    let one = crate::monad::builtin::get_builtin_(
        tc.st,
        agda_syntax::builtin::BuiltinId::BuiltinItIsOne,
    )?;
    let mut i = agda_syntax::common::default_arg_info();
    if irrelevant {
        agda_syntax::common::LensRelevance::set_relevance(
            &mut i,
            agda_syntax::common::irrelevant(),
        );
    }
    let info = tc.st.terms.intern_arg_info(i);
    Ok(apply_elims(
        &mut tc.st.terms,
        Tier::Scratch,
        u,
        &[Elim::Apply(info, one)],
    ))
}

/// `prim^unglue` at `φ = i1`:
///
/// ```haskell
/// let argOne = setRelevance irrelevant $ argN one
/// tEFun `apply` [lb, la, argH $ unArg bT `apply` [argOne], bA,
///                argN $ unArg e `apply` [argOne], b]
/// ```
///
/// "When `φ = i1` we have `Glue i1 A (T , e) = T` so `b : T`, and we must
/// produce `unglue b : A [ i1 → e b ]`.  But that's just `e b`!"
///
/// `la`, `lb`, `bA` and `b` are passed with **the `ArgInfo` they arrived
/// with**, which is upstream's `apply` on the `Arg`s of `ts`; only the two
/// computed arguments get an info written here.  Note the order `lb` before
/// `la`: `equivFun : {ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'} → A ≃ B → A → B` and the
/// equivalence in hand is `T o ≃ A`, so the *glued* level comes first.
fn unglue_at_one(
    tc: &mut Tc<'_>,
    la: (ArgInfoId, TermId),
    lb: (ArgInfoId, TermId),
    ba: (ArgInfoId, TermId),
    bt: TermId,
    e: TermId,
    b: (ArgInfoId, TermId),
) -> TCM<TermId> {
    use agda_syntax::builtin::BuiltinId;
    let efun = crate::monad::builtin::get_builtin_(tc.st, BuiltinId::BuiltinEquivFun)?;
    let t_at_one = apply_it_is_one(tc, bt, true)?;
    let e_at_one = apply_it_is_one(tc, e, true)?;
    let hidden = {
        let mut i = agda_syntax::common::default_arg_info();
        i.hiding = agda_syntax::common::Hiding::Hidden;
        tc.st.terms.intern_arg_info(i)
    };
    let visible = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    Ok(apply_elims(
        &mut tc.st.terms,
        Tier::Scratch,
        efun,
        &[
            Elim::Apply(lb.0, lb.1),
            Elim::Apply(la.0, la.1),
            Elim::Apply(hidden, t_at_one),
            Elim::Apply(ba.0, ba.1),
            Elim::Apply(visible, e_at_one),
            Elim::Apply(b.0, b.1),
        ],
    ))
}

/// `prim^unglueU` at `φ = i1`:
///
/// ```haskell
/// pure tTransp <#> lam "i" (\ _ -> la)
///              <@> lam "i" (\ i -> bT <@> ineg i <..> pure one)
///              <@> pure iZ <@> b
/// ```
///
/// "Case where the hcomp has reduced away: transport backwards along the
/// partial element we've glued."
///
/// This **builds** a `primTransp` term; it does not evaluate one, and it
/// decides no face.  If the transport then needs an equation this port has not
/// got, `primTransp`'s own arm refuses — which is where that obligation
/// belongs.
///
/// Both lambdas are `Abs` with their bodies raised by one, which is what
/// `runNamesT`'s `lam` produces: a `NoAbs` would be convertible but would not
/// be the same term, and the one place that difference is load-bearing is
/// `prim^unglue`'s own case 2, which pattern-matches `Lam _ t` and then takes
/// `absBody t`.
fn unglue_u_at_one(tc: &mut Tc<'_>, la: TermId, bt: TermId, b: TermId) -> TCM<TermId> {
    use agda_syntax::builtin::{BuiltinId, PrimitiveId};
    let transp = crate::monad::builtin::get_primitive_term_(tc, PrimitiveId::PrimTrans)?;
    let iz = crate::monad::builtin::get_builtin_(tc.st, BuiltinId::BuiltinIZero)?;
    let one = crate::monad::builtin::get_builtin_(tc.st, BuiltinId::BuiltinItIsOne)?;

    let visible = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    let hidden = {
        let mut i = agda_syntax::common::default_arg_info();
        i.hiding = agda_syntax::common::Hiding::Hidden;
        tc.st.terms.intern_arg_info(i)
    };
    let irr = {
        let mut i = agda_syntax::common::default_arg_info();
        agda_syntax::common::LensRelevance::set_relevance(
            &mut i,
            agda_syntax::common::irrelevant(),
        );
        tc.st.terms.intern_arg_info(i)
    };
    let sym_i = agda_utils::intern("i");

    // `lam "i" (\ _ -> la)`
    let la_up = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, la);
    let lvl_fam = tc
        .st
        .terms
        .lam(Tier::Scratch, visible, Abs::abs(sym_i, la_up));

    // `lam "i" (\ i -> bT <@> ineg i <..> pure one)`
    let bt_up = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, bt);
    let i_var = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let neg_i = crate::primitive::cubical::base::ineg(tc, i_var)?;
    let body = apply_elims(
        &mut tc.st.terms,
        Tier::Scratch,
        bt_up,
        &[Elim::Apply(visible, neg_i), Elim::Apply(irr, one)],
    );
    let t_fam = tc
        .st
        .terms
        .lam(Tier::Scratch, visible, Abs::abs(sym_i, body));

    Ok(apply_elims(
        &mut tc.st.terms,
        Tier::Scratch,
        transp,
        &[
            Elim::Apply(hidden, lvl_fam),
            Elim::Apply(visible, t_fam),
            Elim::Apply(visible, iz),
            Elim::Apply(visible, b),
        ],
    ))
}

/// `primFaceForall'`'s `toFaceMapsPrim`: rebuild `∀ i. φ` from the disjunctive
/// normal form of `φ`, dropping every conjunct that mentions the bound `i`.
///
/// ```haskell
/// toFaceMapsPrim t = do
///   us' <- decomposeInterval t
///   fr <- getTerm … PrimFaceForall
///   let
///     us = [ map Left (IntMap.toList bsm) ++ map Right ts
///          | (bsm, ts) <- us', 0 `IntMap.notMember` bsm ]
///     fm (i, b) = if b then var (i - 1) else unview (INeg (argN (var $ i - 1)))
///     ffr t = fr `apply` [argN $ Lam defaultArgInfo $ Abs "i" t]
///     conjuncts [] = unview IOne
///     conjuncts [x] = either fm ffr x
///     conjuncts (x:xs) =
///       foldr (\ x r -> unview (IMin (argN (either fm ffr x)) (argN r)))
///         (either fm ffr x) xs
///     disjuncts = foldr
///       (\ conj rest -> unview (IMax (argN (conjuncts conj)) (argN rest)))
///       (unview IZero) us
///   return $ case us' of
///     [(m, [_])] | null m -> Nothing
///     _ -> Just disjuncts
/// ```
///
/// `t` is the body of the lambda, so de Bruijn 0 is the quantified `i` and
/// every other variable is one closer than it will be in the result — hence
/// the `i - 1` in `fm`.  A conjunct that *does* mention `i` is simply dropped:
/// `∀ i` of something that constrains `i` is `i0` unless it holds for both
/// endpoints, and a leftover neutral that mentions `i` is handled instead by
/// `ffr`, which re-wraps it and leaves the `∀` in the term.
///
/// # Deviation from the Haskell original
///
/// `Nothing` here means "stay stuck", and the `us' == [(∅, [_])]` guard is the
/// one case it fires on: a `φ` that decomposed to a single conjunct which is a
/// single opaque neutral and no variable constraints, i.e. one that
/// `disjuncts` would rebuild as `∀ i. φ` — the very term being reduced.
/// Returning it would be a loop, which is why upstream refuses to.
///
/// Iterative throughout: `conjuncts` and `disjuncts` are right folds and are
/// written as reverse loops, because the DNF of an interval expression is
/// user-sized (PORTING.md: recursion iterative on user-sized data).
fn face_forall(tc: &mut Tc<'_>, t: TermId) -> TCM<Option<TermId>> {
    use crate::primitive::cubical::base::{imax, imin, ineg};

    // One literal of the DNF, already rebuilt as a term in the *outer* scope.
    // Upstream's `Either (Int, Bool) Term` is resolved by `fm`/`ffr` at the
    // point of use; doing it eagerly here costs one pass and saves carrying the
    // sum type through two folds.
    let decomposed = crate::conversion::cubical::decompose_interval(tc, t)?;

    // `decomposeInterval` (unprimed) = `decomposeInterval'` with the
    // inconsistent mappings dropped: a variable constrained to *both*
    // endpoints in one conjunct makes that conjunct unsatisfiable.
    let mut us_prime: Vec<(Vec<(u32, bool)>, Vec<TermId>)> = Vec::new();
    'conj: for (bsm, ts) in decomposed {
        let mut m = Vec::with_capacity(bsm.len());
        for (v, bs) in bsm {
            match bs.to_singleton() {
                Some(b) => m.push((v, b)),
                None => continue 'conj,
            }
        }
        us_prime.push((m, ts));
    }

    // `case us' of [(m, [_])] | null m -> Nothing`.  Computed on `us'`, before
    // the `0 ∉ bsm` filter, exactly as upstream.
    if us_prime.len() == 1 && us_prime[0].0.is_empty() && us_prime[0].1.len() == 1 {
        return Ok(None);
    }

    let fr = crate::monad::builtin::get_primitive_term_(
        tc,
        agda_syntax::builtin::PrimitiveId::PrimFaceForall,
    )?;
    let visible = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    let sym_i = agda_utils::intern("i");

    // `foldr (\conj rest -> IMax (conjuncts conj) rest) (unview IZero) us`,
    // as a reverse loop over the conjuncts that survive `0 ∉ bsm`.
    let mut disjuncts = crate::primitive::cubical::base::prim_izero(tc)?;
    for (m, ts) in us_prime.into_iter().rev() {
        if m.iter().any(|&(v, _)| v == 0) {
            continue;
        }
        // The literals of this conjunct, in upstream's order: the variable
        // constraints (ascending, as `IntMap.toList` gives them) and then the
        // leftover neutrals.
        let mut lits: Vec<TermId> = Vec::with_capacity(m.len() + ts.len());
        for (v, b) in m {
            // `fm (i, b) = if b then var (i - 1) else INeg (var (i - 1))`
            let x = tc.st.terms.var(Tier::Scratch, v - 1, &[]);
            lits.push(if b { x } else { ineg(tc, x)? });
        }
        for u in ts {
            // `ffr t = fr `apply` [argN $ Lam defaultArgInfo $ Abs "i" t]`
            let lam = tc.st.terms.lam(Tier::Scratch, visible, Abs::abs(sym_i, u));
            lits.push(apply_elims(
                &mut tc.st.terms,
                Tier::Scratch,
                fr,
                &[Elim::Apply(visible, lam)],
            ));
        }
        // `conjuncts`.  Upstream unfolds one step of the `foldr` to avoid a
        // trailing `∧ i1`, so the empty conjunct is `i1`, a one-literal
        // conjunct is that literal, and `[x0, x1, …, xn]` is
        // `x1 ∧ (x2 ∧ (… ∧ x0))` — the head ends up *innermost*.  Transcribed
        // as written: `∧` is associative and commutative up to conversion, but
        // the term this builds is compared syntactically in places.
        let conj = match lits.len() {
            0 => crate::primitive::cubical::base::prim_ione(tc)?,
            1 => lits[0],
            _ => {
                let mut acc = lits[0];
                for &x in lits[1..].iter().rev() {
                    acc = imin(tc, x, acc)?;
                }
                acc
            }
        };
        disjuncts = imax(tc, conj, disjuncts)?;
    }
    Ok(Some(disjuncts))
}

/// The refusal for a cubical primitive that declares but does not compute.
fn kan_op_unimplemented(p: agda_syntax::builtin::PrimitiveId) -> &'static str {
    use agda_syntax::builtin::PrimitiveId as P;
    match p {
        P::PrimTrans => {
            "primTransp has to compute (TypeChecking/Primitive/Cubical.hs primTransHComp); \
             this port declares it so that Agda.Primitive.Cubical loads, and refuses here \
             rather than reducing it to the wrong face"
        }
        P::PrimHComp => {
            "primHComp has to compute (TypeChecking/Primitive/Cubical.hs primTransHComp); \
             this port declares it so that Agda.Primitive.Cubical loads, and refuses here \
             rather than reducing it to the wrong face"
        }
        P::PrimComp => {
            "primComp has to compute (TypeChecking/Primitive/Cubical.hs mkComp, which is \
             primHComp and primTransp and therefore no more available than they are)"
        }
        P::PrimSubOut => "primSubOut (TypeChecking/Primitive/Cubical.hs primSubOut')",
        // Unreachable: `primitive_of` only answers for `computes` (handled
        // above this call) or `must_refuse_rather_than_stick` (every arm of
        // which is named above).  The primitive's own name is the honest
        // fallback rather than a claim about which module is missing.
        _ => p.as_str(),
    }
}

/// `ineg = fmap (unview . f . view)`, De Morgan's laws, as an explicit
/// post-order walk.
///
/// ```haskell
/// f ix = case ix of
///   IZero    -> IOne
///   IOne     -> IZero
///   IMin x y -> IMax (ineg x) (ineg y)
///   IMax x y -> IMin (ineg x) (ineg y)
///   INeg x   -> OTerm (unArg x)
///   OTerm t  -> INeg (Arg defaultArgInfo t)
/// ```
///
/// # Why this is not the three-line recursion it looks like
///
/// `ineg` descends into the *unreduced* subterms of an interval expression,
/// whose depth is the depth the user wrote.  `primINeg (i ∧ (j ∧ (k ∧ …)))`
/// would then be one Rust frame per `∧`.  PORTING.md's rule is explicit that
/// recursion on user-sized data is iterative, so this is a work list with an
/// explicit post-order stack.  `None` means an interval constructor this
/// state has no name for, i.e. `intervalUnview` returned `Nothing`; the caller
/// gets stuck, which is sound.
fn de_morgan_view(tc: &mut Tc<'_>, top: crate::conversion::cubical::IntervalView) -> Option<TermId> {
    use crate::conversion::cubical::{interval_unview, interval_view, IntervalView as IV};

    enum Task {
        /// Negate this term.
        Neg(TermId),
        /// Both operands are on the value stack; combine them.
        Max,
        Min,
        // There is no `Done(TermId)` task: `seed` pushes a finished term
        // straight onto `vals`, so nothing ever queued one.  It was a variant
        // with a consumer and no producer.
    }

    let mut tasks: Vec<Task> = Vec::new();
    let mut vals: Vec<TermId> = Vec::new();

    // The top level is a *view* already (of the reduced argument), so it is
    // seeded directly rather than through `Task::Neg`.
    seed(tc, top, &mut tasks, &mut vals)?;

    fn seed(
        tc: &mut Tc<'_>,
        v: IV,
        tasks: &mut Vec<Task>,
        vals: &mut Vec<TermId>,
    ) -> Option<()> {
        match v {
            IV::IZero => vals.push(interval_unview(tc, IV::IOne)?),
            IV::IOne => vals.push(interval_unview(tc, IV::IZero)?),
            IV::IMin(x, y) => {
                tasks.push(Task::Max);
                tasks.push(Task::Neg(y));
                tasks.push(Task::Neg(x));
            }
            IV::IMax(x, y) => {
                tasks.push(Task::Min);
                tasks.push(Task::Neg(y));
                tasks.push(Task::Neg(x));
            }
            // `INeg x -> OTerm (unArg x)`: double negation cancels.
            IV::INeg(x) => vals.push(x),
            IV::OTerm(t) => vals.push(interval_unview(tc, IV::INeg(t))?),
        }
        Some(())
    }

    while let Some(t) = tasks.pop() {
        match t {
            Task::Neg(x) => {
                let v = interval_view(tc, x);
                seed(tc, v, &mut tasks, &mut vals)?;
            }
            Task::Max | Task::Min => {
                let y = vals.pop()?;
                let x = vals.pop()?;
                let v = if matches!(t, Task::Max) {
                    IV::IMax(x, y)
                } else {
                    IV::IMin(x, y)
                };
                vals.push(interval_unview(tc, v)?);
            }
        }
    }
    debug_assert_eq!(vals.len(), 1);
    vals.pop()
}

fn def_compiled(def: &Definition) -> Option<CCId> {
    fn go(d: &Defn) -> Option<CCId> {
        match d {
            Defn::Function(fd) => fd.compiled,
            Defn::Primitive(pd) => pd.compiled,
            Defn::AbstractDefn(inner) => go(inner),
            _ => None,
        }
    }
    go(&def.the_def)
}

fn resolve<'t>(root: &'t CompiledClauses, path: &[PathStep]) -> Option<&'t CompiledClauses> {
    let mut cur = root;
    for step in path {
        let CompiledClauses::Case(_, bs) = cur else {
            return None;
        };
        cur = match *step {
            PathStep::Con(i) => &bs.con_branches.get(i)?.1.content,
            PathStep::Eta => &bs.eta_branch.as_ref()?.1.content,
            PathStep::Lit(i) => &bs.lit_branches.get(i)?.1,
            PathStep::Catchall => bs.catchall_branch.as_ref()?,
        };
    }
    Some(cur)
}

/// `instantiate'`'s specification, implemented: it handles under- *and*
/// over-application against the instantiation's telescope.
///
/// ```text
/// instantiate (MetaV m es) =
///   let (es1, es2) = splitAt |tel| es
///       vs1        = reverse (map unArg (allApplyElims es1))
///       rho        = vs1 ++# wkS |vs1| idS
///   in applySubst rho (foldr mkLam body (drop |es1| tel)) `applyE` es2
/// ```
fn expand_instantiation(tc: &mut Tc<'_>, id: InstantiationId, es: &[Elim]) -> TCM<TermId> {
    let (tel, body) = {
        let i = tc.st.instantiation(id);
        (i.tel.clone(), i.body.get())
    };
    let split = es.len().min(tel.len());
    let (es1, es2) = es.split_at(split);
    let mut vs1: SmallVec<[TermId; 8]> = SmallVec::with_capacity(es1.len());
    for e in es1.iter().rev() {
        match e.is_apply() {
            Some(u) => vs1.push(u),
            None => {
                return Err(TCErr::NotImplemented(
                    "projection in a metavariable's instantiation spine",
                ))
            }
        }
    }
    // Under-application: the leftover telescope entries become lambdas.
    let mut lam_body = body;
    for entry in tel[split..].iter().rev() {
        let info = tc.st.terms.intern_arg_info(entry.info.clone());
        let name = entry.thing;
        let kind = binder_kind(&tc.st.terms, lam_body);
        lam_body = tc.st.terms.lam(
            Tier::Scratch,
            info,
            Abs {
                kind,
                name,
                body: lam_body,
            },
        );
    }
    // `vs1 ++# wkS |vs1| idS`: `vs1[0]` must end up at index 0, so cons from
    // the back.
    let k = vs1.len() as u32;
    let mut rho = wk_s(&mut tc.st.terms, k, id_s());
    for u in vs1.iter().rev() {
        rho = cons_s(&mut tc.st.terms, *u, rho);
    }
    let inst = apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, lam_body);
    Ok(apply_elims(&mut tc.st.terms, Tier::Scratch, inst, es2))
}

/// What `prim^unglue`'s and `prim^unglueU`'s deferring cases found under the
/// `unglue`: the Kan operation's data, with the family already reduced.
enum UnglueFam {
    /// `transp {l} bA r u0` with `bA = λ i → t`: `(r, u0, whnf t)`, the body
    /// in `Γ, i`.
    Transp(TermId, TermId, TermId),
    /// `hcomp {l} {bA} {r} u u0`: `(r, u, u0, whnf bA)`.
    HComp(TermId, TermId, TermId, TermId),
}

/// The `Blocked` of a nested reduction, as the pair [`Machine::stuck_def`]
/// takes.
fn stuck_pair(b: Blocked<()>) -> (NotBlocked, Blocker) {
    match b {
        Blocked::Blocked(x, ()) => (NotBlocked::ReallyNotBlocked, x),
        Blocked::NotBlocked(w, ()) => (w, Blocker::always()),
    }
}

/// `redReturn . fromMaybe __IMPOSSIBLE__ =<< doGlueKanOp … Eliminated`: at
/// `Eliminated`, `headStop` is `False`, so the builders always answer.
fn kan_eliminated(v: Option<TermId>) -> TCM<Option<TermId>> {
    match v {
        Some(v) => Ok(Some(v)),
        None => crate::monad::base::impossible(),
    }
}

/// Cases 2 and 3 of `prim^unglue` and `prim^unglueU`, the shared part:
///
/// ```haskell
/// Def q [Apply l, Apply bA, Apply r, Apply u0] | Just q == mtransp -> do
///   sbA <- reduceB' bA
///   case unArg $ ignoreBlocking sbA of
///     Lam _ t -> do
///       st <- reduceB' (absBody t)
///       case ignoreBlocking st of
///         <the family's head> -> redReturn … doGlueKanOp (TranspOp (notBlocked r) u0) … Eliminated
///         _ -> fallback (st *> sbA)
///     _ -> fallback sbA
/// Def q [Apply l,Apply bA,Apply r,Apply u,Apply u0] | Just q == mhcomp -> do
///   sbA <- reduceB' bA
///   case unArg $ ignoreBlocking sbA of
///     <the family's head> -> redReturn … doGlueKanOp (HCompOp (notBlocked r) u u0) … Eliminated
///     _ -> fallback sbA
/// ```
///
/// `k` is the `<the family's head>` test together with the builder call;
/// `Ok(None)` from it is "not the right head".  The answer is `None` when `b`
/// is neither a saturated `transp` nor a saturated `hcomp` (the caller's own
/// final `NoReduction`), `Some(Ok(v))` for a reduct, and `Some(Err(..))` for
/// the `fallback`, with the blocking of the family reductions.
///
/// # Deviations from the Haskell original
///
/// * `bA` is not an argument of the `unglue`, so it is reduced by a nested
///   [`whnf`], as `reduce/kan.rs` reduces a `transp`'s family.
/// * **The fallback keeps the `unglue`'s own arguments.**  Upstream's
///   `fallback sbA` puts `reduced sbA` — the reduced family of the *`transp`
///   or `hcomp`* — into the `unglue`'s own `bA` slot, which rebuilds a
///   different (and ill-typed) stuck term.  Here only the blocking of `sbA`
///   and `st` is kept and the stuck term is the `unglue` as it was.  A stuck
///   term spelled differently can only make a later comparison fail, never
///   succeed, so this errs on the side of rejecting.
fn unglue_kan_case(
    tc: &mut Tc<'_>,
    q: QNameId,
    es: &[Elim],
    m_trans: Option<QNameId>,
    m_hcomp: Option<QNameId>,
    k: impl FnOnce(&mut Tc<'_>, UnglueFam) -> TCM<Option<TermId>>,
) -> TCM<Option<Result<TermId, (NotBlocked, Blocker)>>> {
    let Some(args) = all_apply_elims(es) else {
        return Ok(None);
    };
    if Some(q) == m_trans && args.len() == 4 {
        let (ba, r, u0) = (args[1], args[2], args[3]);
        let sba = whnf(tc, ba)?;
        let sba_b = kan::blocked_of(&sba);
        let Term::Lam(_, body) = tc.st.terms.term(sba.ignore()) else {
            return Ok(Some(Err(stuck_pair(sba_b))));
        };
        let t = crate::primitive::cubical::abs_body_term(tc, body);
        let st = whnf(tc, t)?;
        let st_b = kan::blocked_of(&st);
        return Ok(Some(match k(tc, UnglueFam::Transp(r, u0, st.ignore()))? {
            Some(v) => Ok(v),
            None => Err(stuck_pair(kan::join_blocked(st_b, sba_b))),
        }));
    }
    if Some(q) == m_hcomp && args.len() == 5 {
        let (ba, r, u, u0) = (args[1], args[2], args[3], args[4]);
        let sba = whnf(tc, ba)?;
        let sba_b = kan::blocked_of(&sba);
        return Ok(Some(match k(tc, UnglueFam::HComp(r, u, u0, sba.ignore()))? {
            Some(v) => Ok(v),
            None => Err(stuck_pair(sba_b)),
        }));
    }
    Ok(None)
}

mod kan;

#[cfg(test)]
mod tests;

/// `allApplyElims = mapM isApplyElim`: the arguments, if no elimination is a
/// projection.  `isApplyElim (IApply _ _ r) = Just (defaultArg r)`, so an
/// `IApply` counts as applying `r`, as upstream.
///
/// `Nothing` for a spine with a projection anywhere in it.  The distinction is
/// load-bearing wherever a spine is read *positionally*, which is how both
/// `prim^unglue` cases recognise a `glue` underneath them: with a projection
/// in the spine, slot 7 is no longer the base.
fn all_apply_elims(es: &[Elim]) -> Option<Vec<TermId>> {
    let mut out = Vec::with_capacity(es.len());
    for e in es {
        match e {
            Elim::Apply(_, t) | Elim::IApply(_, _, t) => out.push(*t),
            Elim::Proj(..) => return None,
        }
    }
    Some(out)
}
