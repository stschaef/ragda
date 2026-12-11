//! `Agda.TypeChecking.Reduce`: the one evaluator.
//!
//! Upstream has two reducers, `Reduce.hs` and the 1477-line
//! `Reduce/Fast.hs`, and porting both is the liability not to inherit.  This
//! module is the single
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
//! | `unfoldDefinitionStep`'s permission test | [`may_unfold`] — **the only copy** |
//! | `match'` / `runAM'`'s `Match` | [`Focus::Match`], one implementation |
//! | `MaybeReduced` | [`Slot::reduced`] |
//!
//! # The machine
//!
//! Three focus states and one control stack:
//!
//! * [`Focus::Eval`] — an unevaluated closure: a term, an environment of
//!   thunks, and a spine.
//! * [`Focus::Value`] — a weak-head normal form, with the reason it
//!   stopped: a [`Val`], `Fast.hs`'s value closure over the machine's own
//!   thunks, decoded to a [`TermId`] only where
//!   something reads a term and, once, at the end of the run.
//! * [`Focus::Match`] — walking a definition's case tree against a spine.
//!
//! Points carried over from `Fast.hs` verbatim because they are measured
//! wins: `BlackHole` on force (a reduction loop becomes an error, not a
//! hang), batched `UpdateThunk`, `MaybeReduced`
//! on every spine slot, and the literal/constructor duality for naturals.
//!
//! Everything the machine allocates goes in the **scratch** tier, so a
//! reduction that makes a million dead nodes costs one
//! [`Terms::truncate_scratch`].  [`whnf_promoting`] makes that explicit:
//! mark, reduce, promote the single survivor, truncate.
//!
//! # Deviations from the design's sketch, and why
//!
//! * **The environment is a cons list, not `(start, len)` into a slab.**  The design
//!   proposed `envs: Vec<ThunkId>` with `EnvId = (start, len)`.  Extending an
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
//!   arena.**  The design had the trees "live in a per-signature arena addressed by
//!   `CCId(u32)`"; the `compiled_clause` module that actually landed made
//!   `CompiledClauses` recursive-with-`Box`, so a `CCId` names a whole tree.
//!   The machine therefore navigates by a [`Path`] from the root rather than
//!   by child ids.
//!
//! # What is stubbed
//!
//! * **Primitives** (`primitive.rs`) — a `Primitive` definition with a
//!   compiled case tree reduces like a function; one without is neutral.  No
//!   `primNatPlus`, no `primForce`, no `hcomp`.
//! * **Rewrite rules** — consulted in [`Machine::stuck_def`] through
//!   [`crate::rewriting::rewrite`], for the fragment that module builds.
//! * **Records** (`records.rs`) — eta-expansion at a
//!   [`Case::eta_branch`] is implemented from the `ConHead`'s field list,
//!   which is all the machine needs; `etaContractRecord` is not here.  The
//!   branches themselves are produced by
//!   [`crate::compiled_clause::compile_clauses`]' record-pattern translation,
//!   which until it landed meant nothing ever reached this rule.
//! * **`reduceIApply`** is no longer stubbed: [`Machine::reduce_iapply`]
//!   sends an `IApply x y r` whose `r` reduces to an endpoint to `x`/`y`, for a
//!   variable, definition, constructor or meta head, before unfolding.
//! * **Literal/constructor duality for naturals** is *implemented* but inert
//!   until something says which `QName` is `zero` and which is `suc`:
//!   `Monad/Builtin.hs` is unported, so there is no builtin table to ask.
//!   Call [`TCState::set_nat_constructors`] and the rule switches on; the
//!   tests do exactly that.

use crate::compiled_clause::{CCDone, Case, CompiledClauses};
use crate::monad::base::{
    AllowedReductions, BudgetErrorData, DepthErrorData, MetaInstantiation,
    ReduceDefs, TCErr, TCM,
};
use crate::monad::state::{CCId, Defn, Definition, FunctionFlags, InstantiationId};
use crate::monad::Tc;
use crate::substitute::{apply_elims, apply_subst_term, binder_kind, id_s, parallel_s, wk_s};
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
/* The caches upstream cannot have                                            */
/* -------------------------------------------------------------------------- */

/// The whnf memo table, plus its statistics counters.
///
/// Keyed on *persistent* (interned) [`TermId`]s only, because only those have
/// canonical identity — a scratch id is a bump-allocated address, and two
/// structurally equal scratch terms get different ids.  That is also the whole
/// argument for interning: it is what turns "the same `isEquiv` subterm
/// reduced in a thousand different problems" into a thousand hits.
///
/// Invalidation is by generation.  Every meta assignment and every
/// signature change bumps [`crate::monad::state::TCState::reduce_generation`],
/// and the table is dropped wholesale when the generation moves.  Dropping
/// beats per-entry validation here, because a meta assignment invalidates
/// almost everything anyway and per-entry stamps cost a word per entry
/// forever.
#[derive(Debug)]
pub struct ReduceCache {
    map: FxHashMap<CacheKey, CacheEntry>,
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

/// The memo key: the term, the allowed reductions, and [`red_env_key`].
///
/// Whether a definition unfolds depends on the environment as well as on the
/// term (`may_unfold`): the allowed reductions, `envReduceDefs` (a narrowed
/// one bypasses the memo, see [`whnf_with`]), and the three fields
/// `isAccessibleDef` reads, abstract mode, current module and current opaque
/// block.  All of them are in the key, so an `abstract` or `opaque`
/// definition unfolded inside its block is never served back unfolded
/// outside it (an abstraction leak, i.e. a wrong accept), nor a stuck one
/// back inside.  The generation bumps on every signature change would
/// separate most such uses anyway (a block's definitions are added between
/// them); the key does not rely on that.  Rows: `abstract-memo-oracle`.
type CacheKey = (TermId, u16, u32);

/// The [`crate::monad::base::RedEnv`] part of [`CacheKey`]: `0` for the
/// common environment, `ConcreteMode` outside any opaque block, where
/// `isAccessibleDef` reads neither the module nor anything else (abstract
/// and opaque definitions are all hidden); otherwise the interned `RedEnv`,
/// plus one.
fn red_env_key(tc: &mut Tc<'_>) -> u32 {
    let cold = &tc.env.cold;
    if cold.abstract_mode == crate::monad::base::AbstractMode::ConcreteMode
        && cold.current_opaque_id.is_none()
    {
        return 0;
    }
    let r = crate::monad::base::RedEnv::of(&tc.env);
    tc.st.side.intern_red_env(r).0 + 1
}

#[derive(Clone, Debug)]
struct CacheEntry {
    value: TermId,
    blocker: Blocker,
    why: NotBlocked,
}

/// The statistics counters.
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

    fn lookup(&mut self, generation: u64, key: CacheKey) -> Option<Blocked<TermId>> {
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

    fn insert(&mut self, generation: u64, key: CacheKey, v: &Blocked<TermId>) {
        self.sync(generation);
        // Invalidation alone does not bound the size, and it needs a bound:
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
    /// the literal/constructor duality.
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
        let Term::MetaV(m, _) = tc.st.terms.view(t) else {
            return Ok(t);
        };
        let id = match tc.st.meta(m).instantiation {
            MetaInstantiation::InstV(id) => id,
            // ```haskell
            // _ | Just m' <- mvTwin mv, blocking -> instantiate' (MetaV m' es)
            // OpenMeta _ -> return t
            // BlockedConst u | blocking  -> instantiate' . unBrave $ BraveTerm u `applyE` es
            // ```
            //
            // (`Reduce.hs:221-228`), `blocking` being `stInstantiateBlocking`,
            // which only printing sets
            // ([`crate::meta_vars::instantiate_full::instantiate_blocking_full`]).
            _ if tc.st.flag(crate::monad::state::StateFlag::InstantiateBlocking) => {
                let es: SmallVec<[Elim; 6]> = smallvec::SmallVec::from_slice(tc.st.terms.spine(t));
                if let Some(m2) = tc.st.meta(m).twin {
                    t = tc.st.terms.meta_v(Tier::Scratch, m2, &es);
                    continue;
                }
                let MetaInstantiation::BlockedConst(u) = tc.st.meta(m).instantiation.clone() else {
                    return Ok(t);
                };
                // The body is stored in the meta's context, not abstracted
                // over it (`meta_vars::block_term_on_problem`): its
                // telescope plays `abstract tel`'s part.
                let tel = crate::meta_vars::meta_teletype(tc, m).tel;
                let tel = crate::meta_vars::tele_to_args(tc, &tel);
                t = expand_body(tc, &tel, u.get(), &es)?;
                continue;
            }
            _ => return Ok(t),
        };
        let es: SmallVec<[Elim; 6]> = smallvec::SmallVec::from_slice(tc.st.terms.spine(t));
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
    let s = tc.st.terms.force_sort(s);
    let Sort::MetaS(m, _) = tc.st.terms.view_sort(s) else {
        return Ok(s);
    };
    let es: SmallVec<[Elim; 6]> = smallvec::SmallVec::from_slice(tc.st.terms.view_sort_spine(s));
    let t = tc.st.terms.meta_v(Tier::Scratch, m, &es);
    let t = instantiate(tc, t)?;
    Ok(match tc.st.terms.view(t) {
        Term::Sort(s2) => s2,
        Term::MetaV(m2, _) if m2 != m => {
            let es2: SmallVec<[Elim; 6]> = smallvec::SmallVec::from_slice(tc.st.terms.spine(t));
            tc.st.terms.meta_s(Tier::Scratch, m2, &es2)
        }
        Term::Def(d, _) => {
            let es2: SmallVec<[Elim; 6]> = smallvec::SmallVec::from_slice(tc.st.terms.spine(t));
            tc.st.terms.def_s(Tier::Scratch, d, &es2)
        }
        // Upstream has `__IMPOSSIBLE__` here.  Returning the sort unchanged is
        // the conservative reading: it is what the caller saw before this
        // function existed, so a surprise cannot turn into a wrong answer.
        _ => s,
    })
}

/// `reduceB'`: weak-head normalise, reporting what blocked.
///
/// The result lives in the **scratch** tier unless it came out of the cache.
/// Callers that need it to survive a `reclaim_scratch` want
/// [`whnf_promoting`].
pub fn whnf(tc: &mut Tc<'_>, t: TermId) -> TCM<Blocked<TermId>> {
    let allowed = tc.env.allowed_reductions;
    whnf_with(tc, t, allowed)
}

/// [`whnf`] of the `unEl` of a *type*: upstream's `reduce`/`reduceB` on a
/// `Type` runs under `workOnTypes` (`Reduce.hs:451`), whose
/// `typeLevelReductions` restores `allReductions` inside `onlyReduceTypes`.
/// The identity on the default reductions.
pub fn whnf_type(tc: &mut Tc<'_>, t: TermId) -> TCM<Blocked<TermId>> {
    let allowed = tc.env.allowed_reductions.type_level();
    whnf_with(tc, t, allowed)
}

/// [`whnf`] with an explicit [`AllowedReductions`] rather than the
/// environment's.
pub fn whnf_with(tc: &mut Tc<'_>, t: TermId, allowed: AllowedReductions) -> TCM<Blocked<TermId>> {
    crate::stats::bump(crate::stats::Counter::Whnf);
    if tc.st.terms.scratch_index_space_low() {
        return Err(TCErr::NotImplemented(
            "the scratch term arena's index space is nearly exhausted (a refusal, not a crash)",
        ));
    }
    // The cache's cheap probe first.  Only persistent ids have the canonical
    // identity that makes a memo table sound.
    // Not under the confluence probe: a cached answer would skip the
    // declined-unfolding test below (`crate::confluence::trip`).
    //
    // Nor under a narrowed `envReduceDefs` (`ReduceDefs::OnlyReduceDefs`,
    // `DontReduceDefs`): `may_unfold` reads it and the key does not hold it,
    // so a reduction under `OnlyReduceDefs {f}` (a copy's one-step unfold,
    // `rules::term`) memoised every *other* definition it met as stuck, and
    // the stale entry was then read back under `Everything`.  stdlib
    // `Text.Format.Generic`: `Level.0ℓ` inside `X.pure`'s copied type stayed
    // folded, and `0 ⊔ 0ℓ ⊔ 0 = 0` failed (UnequalTerms).  Upstream has no
    // such memo, so not caching there is the faithful reading.
    let cacheable = !t.is_scratch()
        && !tc.env.flags.confluence_probe()
        && matches!(tc.env.cold.reduce_defs, ReduceDefs::Everything);
    let key = (t, allowed.0, red_env_key(tc));
    if cacheable {
        let gen = tc.st.reduce_generation();
        if let Some(hit) = tc.st.reduce_cache_mut().lookup(gen, key) {
            crate::stats::bump(crate::stats::Counter::WhnfCacheHit);
            return Ok(hit);
        }
    }
    let res = tc.scoped(
        |e| e.allowed_reductions = allowed,
        |tc| Machine::new().run(tc, t),
    )?;
    if cacheable {
        // Promote only survivors: the whole intermediate graph stays in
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
    let (mark, stamp) = tc.st.query_mark();
    let res = whnf(tc, t)?;
    let value = tc.st.terms.promote(*res.value()).get();
    // The reduction may have extended long-lived state with scratch handles
    // (a checkpoint under a binder): `TCState::truncate_query_scratch`.
    tc.st.truncate_query_scratch(&mark, stamp);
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
/// "No unbounded recursion on user-controlled depth" and "deep terms
/// produce an error rather than a stack overflow" apply to
/// `normalise` exactly as much as to `whnf`.
pub fn normalise(tc: &mut Tc<'_>, t: TermId) -> TCM<TermId> {
    normalise_with(tc, t, false, false, |_, _, _| false)
}

/// [`normalise`] with the sorts normalised too: upstream's `normalise'` is
/// structural, `instance Normalise Type` is `El <$> normalise' s <*>
/// normalise' t` and `instance Normalise Sort` (`Reduce.hs:1360-1374`)
/// normalises the level of a `Univ`.  [`normalise`] keeps the sort of a `Pi`'s
/// domain and codomain and a `Sort` term as they stand, which every consumer
/// but one can afford: `withFunctionType` (`With.hs:148`) abstracts the
/// with-expressions *syntactically* from the normal form, sorts included
/// (`AbsTerm Type`), and a domain `⟦ δ r c .snd ⟧ m` whose sort `Set (lv (δ r
/// c .snd))` was left folded kept its `d ≟ c` when the type beside it lost
/// it (grammars `Regex.Derivative`, `δ-sound ⟨ d ⟩r c with d ≟ c`).
pub fn normalise_with_sorts(tc: &mut Tc<'_>, t: TermId) -> TCM<TermId> {
    normalise_with(tc, t, false, true, |_, _, _| false)
}

/// `instance Normalise Sort` (`Reduce.hs:1360-1374`), as far as `Univ u l`:
/// the sort is reduced and a universe's level normalised (atoms by
/// [`normalise`], `lzero`/`lsuc`/`_⊔_` decoded, rebuilt by `levelMax`).  A
/// `PiSort`/`FunSort`/`UnivSort` that `reduce` leaves stuck is kept as it is
/// (upstream normalises its components).
pub fn normalise_sort(
    tc: &mut Tc<'_>,
    s: crate::syntax_internal::SortId,
) -> TCM<crate::syntax_internal::SortId> {
    let s = crate::conversion::sorts::reduce_sort(tc, s)?.ignore();
    if !matches!(tc.st.terms.view_sort(s), crate::syntax_internal::Sort::Univ(..)) {
        return Ok(s);
    }
    let t = tc.st.terms.sort_term(Tier::Scratch, s);
    let t2 = crate::conversion::levels::display_level_term(tc, t, false)?;
    Ok(match tc.st.terms.view(t2) {
        Term::Sort(s2) => s2,
        _ => s,
    })
}

/// [`normalise`] for a consumer that never looks at some arguments:
/// `forced(tc, f, i)` returning `false` for the `i`-th elimination of a
/// `Def f` (a spine without projections) leaves that argument as it stands
/// instead of normalising it.
///
/// This is what upstream's laziness gives such a consumer for free:
/// `normalise` there returns a term whose subterms are thunks, and a subterm
/// the consumer skips is never reduced.  `Positivity/OccurrenceAnalysis.hs:818`'s
/// `occurrences =<< normalise tel1` is the case that needs it: the walker
/// skips every `Unused` argument of a definition (`occurrencesInDefArg`,
/// `:391`), so agda never normalises the endpoints of an identity type in a
/// record field (`TypeTopology`'s `Categories.Adjoint`,
/// `first-axiom : εF N∘ Fη ＝ …`), and normalising them here ran out of
/// memory.  The result agrees with [`normalise`] on every argument `forced`
/// keeps, which is everything such a consumer reads.
pub fn normalise_demanded(
    tc: &mut Tc<'_>,
    t: TermId,
    forced: &mut dyn FnMut(&Tc<'_>, QNameId, usize) -> bool,
) -> TCM<TermId> {
    normalise_with(tc, t, false, false, |tc: &Tc<'_>, f, i| !forced(tc, f, i))
}

/// [`normalise`] for printing: also normalises the levels of the sorts and
/// levels it meets and decodes `lzero`/`lsuc`/`_⊔_`, as upstream's
/// `normalise'` does (see [`crate::conversion::levels::display_level_term`]).
/// Interaction commands only; type checking uses [`normalise`].
pub fn normalise_display(tc: &mut Tc<'_>, t: TermId) -> TCM<TermId> {
    normalise_with(tc, t, true, false, |_, _, _| false)
}

/// [`normalise`] given the `whnf` of some handles already: `seed[t]` must be
/// what [`whnf`] returns for `t` in the current context, unblocked, so the
/// result is [`normalise`]'s.  The occurs check's unfolding pass reduces
/// every node of the term it checks and hands its reducts on here
/// (`meta_vars::occurs::occurs_check`).
pub fn normalise_seeded(
    tc: &mut Tc<'_>,
    t: TermId,
    seed: rustc_hash::FxHashMap<u32, TermId>,
) -> TCM<TermId> {
    normalise_with_seed(tc, t, false, false, |_, _, _| false, seed)
}

/// `skip(tc, f, i)`: leave the `i`-th elimination of a projection-free
/// `Def f` spine unnormalised (see [`normalise_demanded`]).
fn normalise_with<F: FnMut(&Tc<'_>, QNameId, usize) -> bool>(
    tc: &mut Tc<'_>,
    t: TermId,
    display: bool,
    sorts: bool,
    skip: F,
) -> TCM<TermId> {
    normalise_with_seed(tc, t, display, sorts, skip, rustc_hash::FxHashMap::default())
}

fn normalise_with_seed<F: FnMut(&Tc<'_>, QNameId, usize) -> bool>(
    tc: &mut Tc<'_>,
    t: TermId,
    display: bool,
    sorts: bool,
    mut skip: F,
    seed: rustc_hash::FxHashMap<u32, TermId>,
) -> TCM<TermId> {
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
        /// Push this term as it stands: an argument the consumer skips.
        Keep(TermId),
        /// Pop `holes` results and rebuild.
        Rebuild {
            head: Head,
            /// The original spine; its term slots are refilled from the value
            /// stack, left to right.
            elims: SmallVec<[Elim; 6]>,
            holes: usize,
        },
        /// The value on top of the stack is the normal form of this handle:
        /// record it in `memo`.
        Memo(u32),
    }

    let mut jobs: Vec<Job> = vec![Job::Norm(t)];
    let mut vals: Vec<TermId> = Vec::new();
    // The normal form of each handle met, for the rest of this call.  A term
    // arena is a dag: a subterm shared by many paths (a Kan operation's
    // family and faces, every copy of an unfolded argument) is one handle,
    // and upstream's `normalise'`, a tree traversal, would normalise it once
    // per path.  Within one call the answer cannot change: nothing here
    // assigns a meta, and the walk does not extend the context under
    // binders, so `whnf` of a handle is the same wherever it is met.  The
    // result is the same term; only the repeated work goes (cubical
    // `ZCohomology.Groups.Torus`, where an occurs check's normal form
    // revisited shared subterms millions of times).
    let mut memo: rustc_hash::FxHashMap<u32, TermId> = rustc_hash::FxHashMap::default();
    // The job stack is on the heap, so the normal form's depth costs memory
    // only, as upstream's does; non-termination is `whnf`'s step budget.
    while let Some(job) = jobs.pop() {
        match job {
            Job::Memo(k) => {
                if let Some(&r) = vals.last() {
                    memo.insert(k, r);
                }
            }
            Job::Norm(t) => {
                if let Some(&r) = memo.get(&t.raw()) {
                    vals.push(r);
                    continue;
                }
                jobs.push(Job::Memo(t.raw()));
                let t = match seed.get(&t.raw()) {
                    Some(&r) => r,
                    None => whnf(tc, t)?.ignore(),
                };
                let node = tc.st.terms.view(t);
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
                    Term::Lit(_) => {
                        vals.push(t);
                        continue;
                    }
                    // `Level l -> levelTm <$> normalise' l` (`Reduce.hs:1390`),
                    // as far as `levelTm`'s collapse goes: `Max 0 [Plus 0 a]`
                    // is the atom `a`, normalised.  A Kan operation builds a
                    // level line `λ i → Level (Max 0 [Plus 0 ℓ])` where the
                    // elaborator has `λ i → ℓ`, and with-abstraction compares
                    // the two normal forms syntactically (`equalSy`; 1lab
                    // `Homotopy.Space.Rose`).
                    //
                    // Any other level: `normalise' (Max m as) = levelMax m
                    // <$> normalise' as` (`Reduce.hs:1403`), the atoms
                    // normalised and the level rebuilt canonically.  An
                    // elaborated level whose metas were solved afterwards is
                    // `Max 0 [0, 0, 0]` until then, where the same level in a
                    // checked definition's body is `0`, and with-abstraction
                    // has to find the one in the other (1lab
                    // `Cat.Instances.FinSets.Omega`: `cardinality {A = …}`
                    // against the unfolding of `fin-name`).
                    Term::Level(_) if !display => {
                        let u = crate::conversion::levels::un_level(&tc.st.terms, t);
                        if u == t {
                            let t2 = crate::conversion::levels::display_level_term(tc, t, false)?;
                            vals.push(t2);
                        } else {
                            jobs.push(Job::Norm(u));
                        }
                        continue;
                    }
                    // `Sort s -> Sort <$> normalise' s` (`Reduce.hs:1391`).
                    Term::Sort(s) if sorts => {
                        let s2 = normalise_sort(tc, s)?;
                        let t2 = if s2 == s {
                            t
                        } else {
                            tc.st.terms.sort_term(Tier::Scratch, s2)
                        };
                        vals.push(t2);
                        continue;
                    }
                    Term::Sort(_) | Term::Level(_) => {
                        let t = if display {
                            crate::conversion::levels::display_level_term(tc, t, false)?
                        } else {
                            t
                        };
                        vals.push(t);
                        continue;
                    }
                };
                let elims: SmallVec<[Elim; 6]> = smallvec::SmallVec::from_slice(tc.st.terms.spine(t));
                if elims.is_empty() {
                    let t = if display && matches!(head, Head::Def(_)) {
                        crate::conversion::levels::display_level_term(tc, t, false)?
                    } else {
                        t
                    };
                    vals.push(t);
                    continue;
                }
                // An argument the consumer skips is kept as it stands.  Only a
                // `Def` spine without projections is asked about, so the
                // elimination index is the consumer's argument index.
                let lazy_head = match head {
                    Head::Def(f) if !elims.iter().any(|e| matches!(e, Elim::Proj(..))) => {
                        Some(f)
                    }
                    _ => None,
                };
                let mut subs: SmallVec<[Job; 8]> = SmallVec::new();
                for (i, e) in elims.iter().enumerate() {
                    let keep = lazy_head.is_some_and(|f| skip(tc, f, i));
                    let job = |u| if keep { Job::Keep(u) } else { Job::Norm(u) };
                    match *e {
                        Elim::Apply(_, u) => subs.push(job(u)),
                        Elim::Proj(..) => {}
                        Elim::IApply(x, y, r) => {
                            subs.push(job(x));
                            subs.push(job(y));
                            subs.push(job(r));
                        }
                    }
                }
                let holes = subs.len();
                jobs.push(Job::Rebuild { head, elims, holes });
                // LIFO: push in reverse so the results land left to right.
                for j in subs.into_iter().rev() {
                    jobs.push(j);
                }
            }
            Job::Keep(t) => vals.push(t),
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
                    Head::Def(f) => {
                        let v = tc.st.terms.def(Tier::Scratch, f, &out);
                        if display {
                            crate::conversion::levels::display_level_term(tc, v, false)?
                        } else {
                            v
                        }
                    }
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
                        let mut cod_sort = cod.body.sort;
                        if sorts {
                            // `El <$> normalise' s <*> normalise' t` at the
                            // domain and at the codomain.
                            if let Some(ds) = dom.sort {
                                dom.sort = Some(normalise_sort(tc, ds)?);
                            }
                            cod_sort = normalise_sort(tc, cod_sort)?;
                        }
                        let d = tc.st.terms.alloc_dom(Tier::Scratch, dom);
                        let cod = Abs {
                            body: crate::syntax_internal::Type {
                                sort: cod_sort,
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
/* The reduction-permission gate.  Exactly one copy.                          */
/* -------------------------------------------------------------------------- */

/// Which [`AllowedReductions`] flag governs unfolding this definition.
///
/// Upstream's `unfoldDefinitionStep` decides this inline and `compactDef`
/// decides it again, differently, which is one of the reasons not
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

/// Upstream's `unfoldDefinitionStep` permission test, in one place:
/// there must be exactly one copy of it in the tree.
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
/// 4. the definition is `abstract` and not accessible here — `ConcreteMode`,
///    or `AbstractMode` outside the defining module and its children;
/// 5. the definition is `opaque` and not in the current block's unfolding
///    set.  4 and 5 are [`crate::opacity::is_accessible_def`];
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
    // 4 and 5 together: upstream's `unfoldDefinitionStep` reads the
    // definition through `getConstInfo`, which wraps an inaccessible one in
    // `AbstractDefn` (`TypeChecking/Opacity.hs`'s `isAccessibleDef`), and an
    // `AbstractDefn` has no clauses and no case tree, so it does not step.
    // `def` here is the *raw* signature entry, so the same test is made
    // directly.  An `AbstractDefn` stored in the signature itself (only an
    // interface decoder writes one) is never unfolded either: upstream's
    // `defClauses`/`defCompiled` of it are empty.
    if !crate::opacity::is_accessible_def(&tc.env, tc.st, def) {
        return false;
    }
    // `dontUnfold = … || (isIrrelevant info)` (`Reduce.hs:742`), and
    // `allowReduce = … && (not (isIrrelevant def))` (`Reduce/Fast.hs:156`):
    // an irrelevant definition never unfolds.  Without it `.ack x = x`
    // made `id' (ack ⊥) b : ⊥` check (a wrong accept with or without
    // `--irrelevant-projections`; `Fail/Issue610-module` with it).
    if agda_syntax::common::is_irrelevant(&def.modality) {
        return false;
    }
    let inner = match &def.the_def {
        Defn::AbstractDefn(_) => return false,
        d => d,
    };
    if let Defn::Function(fd) = inner {
        match fd.terminates {
            Some(false) if !allowed.contains(AllowedReductions::NON_TERMINATING) => return false,
            None if !allowed.contains(AllowedReductions::UNCONFIRMED) => return false,
            _ => {}
        }
    }
    allowed.contains(reduction_kind(def))
}

/// Does a constructor's rewrite rules fire here?  agda 2.9.0 reduces with
/// `Reduce/Fast.hs` (`shouldTryFastReduce = optFastReduce`, `Reduce.hs:588`),
/// whose `compactDef` keeps a symbol's rules only when `allowReduce`
/// (`cdefRewriteRules = if allowReduce then rewr else []`, `Fast.hs:339`).
/// For a constructor (`isConOrProj`; `definitelyNonRecursive_` is `False`,
/// `getMutual_` of a `Constructor` being `Nothing`) that is
///
/// ```haskell
/// shouldReduce && (RecursiveReductions ∈ allowed || ProjectionReductions ∈ allowed)
///   && not (defNonterminating def) && not (isProp $ getSort $ defType def)
///   && not (isIrrelevant def)
/// ```
///
/// so under `onlyReduceTypes` (the confluence checker) a constructor is not
/// rewritten outside a type (`Fail/Issue3848`).
fn con_may_rewrite(tc: &Tc<'_>, c: QNameId) -> bool {
    let should_reduce = match &tc.env.cold.reduce_defs {
        ReduceDefs::Everything => true,
        ReduceDefs::OnlyReduceDefs(s) => s.contains(&c),
        ReduceDefs::DontReduceDefs(s) => !s.contains(&c),
    };
    let allowed = tc.env.allowed_reductions;
    if !should_reduce
        || !(allowed.contains(AllowedReductions::RECURSIVE) || allowed.contains(AllowedReductions::PROJECTION))
    {
        return false;
    }
    let Some(def) = tc.st.def_id(c).and_then(|d| tc.st.definition(d)) else {
        return true;
    };
    if agda_syntax::common::is_irrelevant(&def.modality) {
        return false;
    }
    let s = def.ty.get().sort;
    !tc.st.terms.sort(s).is_prop()
}

/// A definition [`may_unfold`] declines *only* because it is not accessible
/// here (abstract outside its block, or opaque) still goes to its rewrite
/// rules.  Upstream's `getConstInfo` hands `unfoldDefinitionStep` an
/// `AbstractDefn` wrapper (`Monad/Signature.hs` `alwaysMakeAbstract`), which
/// is neither non-terminating (`defNonterminating` reads a `Function`) nor
/// `definitelyNonRecursive_` (`getMutual_` of it is `Nothing`), so it takes
/// the catch-all arm when `RecursiveReductions` is allowed, and
/// `reduceNormalE` with no clauses and the head's rules rewrites
/// (`Reduce.hs:758-773, 812-818`).  `envReduceDefs` (`defOk`) still stops it.
pub fn may_rewrite_inaccessible(tc: &Tc<'_>, f: QNameId, def: &Definition) -> bool {
    let defs_ok = match &tc.env.cold.reduce_defs {
        ReduceDefs::Everything => true,
        ReduceDefs::OnlyReduceDefs(s) => s.contains(&f),
        ReduceDefs::DontReduceDefs(s) => !s.contains(&f),
    };
    defs_ok
        && !crate::opacity::is_accessible_def(&tc.env, tc.st, def)
        && tc.env.allowed_reductions.contains(AllowedReductions::RECURSIVE)
}

/// `unfoldDefinitionStep`'s `prp <- runBlocked $ isPropM $ defType info` and
/// `dontUnfold = … || (prp == Right True)` (`Reduce.hs:729,741`): a definition
/// whose type lives in `Prop` is never unfolded.  Without it a
/// `{-# TERMINATING #-}` loop into `Prop` (`Succeed/Issue4120`,
/// `Succeed/Issue4122`) unfolds until the reduction budget runs out.
///
/// A blocked sort (`Left _`) is not `Right True`, so it does not stop the
/// unfolding, as upstream; only unblocked answers are memoised
/// ([`crate::monad::state::TCState::prop_valued_defs`]).
fn def_type_is_prop(tc: &mut Tc<'_>, f: QNameId) -> TCM<bool> {
    Ok(def_type_is_prop_final(tc, f)?.0)
}

/// [`def_type_is_prop`], and whether the answer is final: the same for the
/// rest of the signature's life (no definition, an already-reduced sort, or
/// an unblocked reduction, which `TCState::prop_valued_defs` memoises the
/// same way).  A re-entrant or blocked answer is not final.  The machine
/// keeps final answers for the rest of its run ([`UnfoldMemo::prop`]).
fn def_type_is_prop_final(tc: &mut Tc<'_>, f: QNameId) -> TCM<(bool, bool)> {
    let Some(ty) = tc.st.def_id(f).and_then(|d| tc.st.definition(d)).map(|d| d.ty.get()) else {
        return Ok((false, true));
    };
    // The common case, without touching the memo: an already-reduced sort.
    if let crate::syntax_internal::Sort::Univ(u, _) = tc.st.terms.view_sort(ty.sort) {
        return Ok((u == crate::syntax_internal::Univ::UProp, true));
    }
    if let Some(&b) = tc.st.prop_valued_defs.get(&f) {
        return Ok((b, true));
    }
    // Re-entrant: reducing `f`'s sort unfolded `f` again.  Answer as for a
    // blocked sort; see `TCState::prop_in_progress`.
    if tc.st.prop_in_progress.contains(&f) {
        return Ok((false, false));
    }
    tc.st.prop_in_progress.push(f);
    let r = crate::conversion::sorts::reduce_sort(tc, ty.sort);
    tc.st.prop_in_progress.pop();
    match r? {
        crate::syntax_internal::Blocked::Blocked(..) => Ok((false, false)),
        crate::syntax_internal::Blocked::NotBlocked(_, s) => {
            let b = tc.st.terms.view_sort(s).is_prop();
            tc.st.prop_valued_defs.insert(f, b);
            Ok((b, true))
        }
    }
}

/// The reduction half of `tryReduceNonRecursiveClause`
/// (`Termination/TermCheck.hs:1109-1144`):
///
/// ```haskell
/// def <- getConstInfo g
/// r <- liftTCM $
///   modifyAllowedReductions (SmallSet.delete UnconfirmedReductions) $
///   runReduceM $ appDefE_ g v0 (defClauses def) (defCompiled def) [] (map' notReduced es)
/// case r of
///   NoReduction{}    -> fallback
///   YesReduction _ v -> continue v
/// ```
///
/// `Some(v)` is `YesReduction _ v`; `None` is `NoReduction`.  The caller has
/// already checked that `g` is in the SCC being checked.
///
/// What `appDefE_` does, and how each part is carried here:
///
/// * It matches `g`'s **case tree** (`defCompiled`), one step: the leaf's body
///   is substituted and applied to the leftover eliminations, and *not*
///   evaluated further.  The match runs on [`Machine`] with a [`TopGate`]; the
///   outermost match's `Done` is [`Machine::finish_top_done`].
/// * At that leaf, `Match.hs`'s guard refuses a clause that `couldBeRecursive`
///   of a function whose termination is unconfirmed — so for a member of the
///   SCC under check, only its **non-recursive** clauses fire (a member that
///   an earlier `termFunction` in the same block already confirmed fires all
///   of them, as upstream).
/// * The arguments are matched against with `UnconfirmedReductions` deleted
///   from the allowed set.  Nested unfoldings go through [`may_unfold`], which
///   refuses an unconfirmed function outright where upstream would still let
///   its non-recursive leaves fire; that only makes a match stuck, and a stuck
///   match is `NoReduction`, whose fallback extracts the call itself.
/// * `getConstInfo` inside `inConcreteOrAbstractMode` hides an inaccessible
///   definition as `AbstractDefn`, which has neither clauses nor a case tree;
///   [`crate::opacity::is_accessible_def`] is that test.
///
/// Not carried: `appDefE_`'s clause-list arm (`appDefE''`), which runs when
/// `defCompiled` is `Nothing`.  A data or record type copied by a module
/// application is the one such definition that reaches here — its
/// `dataClause`/`recClause` is upstream's whole `defClauses` — and
/// [`copy_clause_tree`] gives it the equivalent one-leaf tree, stamped
/// `NotRecursive` as `copyDef` stamps the clause (`Monad/Signature.hs:787`).
/// A *function* without a case tree is not reduced (`None`): every function
/// in a block has been compiled by the time the termination checker runs.
/// `envReduceDefs` is consulted although `appDefE_` does not; that too can
/// only make the answer `None`.
pub fn try_reduce_non_recursive_clause(
    tc: &mut Tc<'_>,
    g: QNameId,
    es: &[Elim],
) -> TCM<Option<TermId>> {
    let decision: Option<(Rc<CompiledClauses>, bool, Box<[crate::syntax_internal::ClauseRecursive]>)> = {
        let probe: &Tc<'_> = tc;
        let reduce_defs_ok = match &probe.env.cold.reduce_defs {
            ReduceDefs::Everything => true,
            ReduceDefs::OnlyReduceDefs(s) => s.contains(&g),
            ReduceDefs::DontReduceDefs(s) => !s.contains(&g),
        };
        match probe.st.def_id(g).and_then(|d| probe.st.definition(d)) {
            Some(def) if reduce_defs_ok && crate::opacity::is_accessible_def(&probe.env, probe.st, def) => {
                match &def.the_def {
                    Defn::Function(fd) => fd
                        .compiled
                        .and_then(|cc| probe.st.cc_tree(cc))
                        .map(|root| {
                            (
                                root,
                                // `defTerminationUnconfirmed`: `funTerminates /= Just True`.
                                fd.terminates != Some(true),
                                fd.clauses.iter().map(|c| c.recursive).collect(),
                            )
                        }),
                    // `defTerminationUnconfirmed _ = False` for a non-function.
                    Defn::Datatype(_) | Defn::Record(_) => {
                        copy_clause_tree(def).map(|root| (root, false, Box::from([])))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    };
    let Some((root, unconfirmed, recursive)) = decision else {
        return Ok(None);
    };
    let allowed = AllowedReductions(tc.env.allowed_reductions.0 & !AllowedReductions::UNCONFIRMED.0);
    tc.scoped(
        |e| e.allowed_reductions = allowed,
        |tc| {
            let mut mach = Machine::new();
            mach.top = Some(TopGate {
                f: g,
                mode: TopMode::Termination { unconfirmed, recursive },
                reduct: None,
                simpl: false,
            });
            let spine = mach.slots_of(es, NIL_ENV);
            let base = mach.push_spine(&spine);
            let focus = Focus::Match(Box::new(MatchState {
                f: g,
                root,
                path: SmallVec::new(),
                orig: None,
                base,
                catchalls: Vec::new(),
                why: NotBlocked::ReallyNotBlocked,
                blocker: Blocker::always(),
                simpl: false,
            }));
            mach.run_focus(tc, focus)?;
            Ok(mach.top.take().and_then(|t| t.reduct))
        },
    )
}

/* -------------------------------------------------------------------------- */
/* The machine                                                                */
/* -------------------------------------------------------------------------- */

/// A thunk handle into [`Machine::thunks`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
struct ThunkId(u32);

/// A push-only vector stored in fixed-size chunks, for the machine's two
/// heaps.
///
/// A `Vec` grows by reallocating, and for a heap of megabytes that is a
/// copy into fresh pages every time it doubles: glibc serves a large block
/// from `mmap` (and grows it in place) only until the first large block is
/// freed, after which blocks of that size come from the main heap, where
/// two heaps growing side by side cannot extend in place.  Each doubling
/// then leaves a hole the next one cannot use.  Measured on
/// `Succeed/Issue2159` in lazy mode (thunks and environment cells both
/// growing): 66.7 MB peak, against 56.7 MB with the `mmap` threshold pinned.
/// Chunks never move, and a freed chunk is exactly what the next one needs.
///
/// [`Heap::capacity`] is the capacity a `Vec` filled by the same pushes
/// would have, so [`Machine::heap_bytes`], and with it every budget and
/// collection point, is what it was with a `Vec`.
struct Heap<T> {
    /// The first [`HEAP_FIRST`] entries, grown as a `Vec` grows: nearly
    /// every machine stays inside it, and an index into it costs one
    /// comparison more than a `Vec`'s.
    first: Vec<T>,
    /// Everything after, in chunks of [`HEAP_CHUNK`].
    rest: Vec<Vec<T>>,
    len: usize,
    vec_cap: usize,
}

const HEAP_FIRST: usize = 1 << 16;
const HEAP_CHUNK_BITS: u32 = 12;
const HEAP_CHUNK: usize = 1 << HEAP_CHUNK_BITS;

impl<T> Heap<T> {
    fn new() -> Heap<T> {
        Heap::with_capacity(0)
    }

    /// As `Vec::with_capacity(n)` for [`Heap::capacity`]; nothing is
    /// allocated.
    fn with_capacity(n: usize) -> Heap<T> {
        Heap {
            first: Vec::new(),
            rest: Vec::new(),
            len: 0,
            vec_cap: n,
        }
    }

    /// An empty heap whose first segment reuses `buf`'s allocation
    /// ([`MachinePool`]).  [`Heap::capacity`] is still that of a fresh `Vec`:
    /// the budget does not see the reuse.
    fn from_buffer(mut buf: Vec<T>) -> Heap<T> {
        buf.clear();
        Heap { first: buf, rest: Vec::new(), len: 0, vec_cap: 0 }
    }

    /// The first segment's allocation, emptied, leaving the heap empty.
    fn take_buffer(&mut self) -> Vec<T> {
        let mut buf = std::mem::take(&mut self.first);
        buf.clear();
        self.rest.clear();
        self.len = 0;
        self.vec_cap = 0;
        buf
    }

    #[inline]
    fn len(&self) -> usize {
        self.len
    }

    fn capacity(&self) -> usize {
        self.vec_cap
    }

    #[inline]
    fn push(&mut self, x: T) {
        if self.len == self.vec_cap {
            // `RawVec::grow_amortized`: double, at least 4.
            self.vec_cap = (self.vec_cap * 2).max(4);
        }
        if self.len < HEAP_FIRST {
            self.first.push(x);
        } else {
            self.push_rest(x);
        }
        self.len += 1;
    }

    #[inline(never)]
    fn push_rest(&mut self, x: T) {
        let at = self.len - HEAP_FIRST;
        if at & (HEAP_CHUNK - 1) == 0 {
            self.rest.push(Vec::with_capacity(HEAP_CHUNK));
        }
        // Chunks fill in order: the last one is `at >> HEAP_CHUNK_BITS`.
        match self.rest.last_mut() {
            Some(chunk) => chunk.push(x),
            None => unreachable!("a chunk was pushed at offset 0"),
        }
    }

    #[inline]
    fn get(&self, i: usize) -> Option<&T> {
        if i < HEAP_FIRST {
            self.first.get(i)
        } else {
            let at = i - HEAP_FIRST;
            self.rest.get(at >> HEAP_CHUNK_BITS)?.get(at & (HEAP_CHUNK - 1))
        }
    }

    fn iter(&self) -> impl Iterator<Item = &T> {
        self.first.iter().chain(self.rest.iter().flatten())
    }

    fn into_iter_all(self) -> impl Iterator<Item = T> {
        self.first.into_iter().chain(self.rest.into_iter().flatten())
    }
}

impl<T> std::ops::Index<usize> for Heap<T> {
    type Output = T;
    #[inline]
    fn index(&self, i: usize) -> &T {
        if i < HEAP_FIRST {
            &self.first[i]
        } else {
            let at = i - HEAP_FIRST;
            &self.rest[at >> HEAP_CHUNK_BITS][at & (HEAP_CHUNK - 1)]
        }
    }
}

impl<T> std::ops::IndexMut<usize> for Heap<T> {
    #[inline]
    fn index_mut(&mut self, i: usize) -> &mut T {
        if i < HEAP_FIRST {
            &mut self.first[i]
        } else {
            let at = i - HEAP_FIRST;
            &mut self.rest[at >> HEAP_CHUNK_BITS][at & (HEAP_CHUNK - 1)]
        }
    }
}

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
    /// The substitution this environment denotes, once computed
    /// ([`Machine::env_substitution`]): a [`SubstId`], or [`NO_SUBST`].  Kept
    /// in the cell rather than in a parallel vector, which was a third
    /// heap growing (and being copied on growth) beside the thunks and the
    /// cells.
    subst: u32,
    /// [`Machine::forces`] when `subst` was written.
    subst_at: u32,
    /// How many cells of this chain, below this one, are the cells right
    /// below it in the heap: cell `e - k`'s tail is `e - k - 1` for every
    /// `k < run`.  `Done` builds its environment so (`finish_done`), and
    /// [`Machine::env_nth`] then indexes instead of walking.  A collection
    /// keeps it: a live cell's tail is live, and survivors keep their order.
    run: u32,
}

/// [`EnvNode::subst`] not computed.  Not a substitution any arena hands out:
/// the scratch index space ends well below it.
const NO_SUBST: u32 = u32::MAX;

impl EnvNode {
    fn subst(&self) -> Option<SubstId> {
        (self.subst != NO_SUBST).then_some(SubstId(self.subst))
    }
}

/// `Thunk (Closure s)` in the design's sketch.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ThunkState {
    Unevaled,
    /// Being forced.  Meeting one is a reduction loop, and that
    /// must be an error rather than a hang.
    BlackHole,
    Whnf(Val),
}

/// A weak head normal form.
///
/// `Fast.hs:498`'s `Closure (Value b) t env spine`: in values mode
/// ([`Machine::values`]) a constructor, a stuck definition, a neutral
/// variable and a function are [`Val::Node`]s, closures whose arguments are
/// the machine's own thunks, decoded to a term only where something reads
/// one.  Everything else, and everything in terms mode, is a decoded
/// [`Val::Term`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Val {
    Term(TermId),
    Node(ValId),
}

/// A handle into [`Machine::vals`]; see [`ti`] for the base.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
struct ValId(u32);

/// The head of a [`ValNode`]: `Fast.hs`'s closure term with its spine
/// moved to the closure's spine (`Con c ci []`, `Def f []`, `Var x []`), or
/// a function (`Lam`, or the lambda chain of a partial application,
/// `CompiledClause/Match.hs:87`) under the node's environment.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum VHead {
    Con(ConHeadId, crate::syntax_internal::ConInfo),
    Def(QNameId),
    /// A variable of the ambient context (already de Bruijn-adjusted).
    Var(u32),
    Lam(TermId),
}

/// A value's spine: inline up to three eliminations (most values are small).
type VSpine = SmallVec<[SElim; 3]>;

/// A value closure.  Immutable once built; only the states of the thunks
/// in `spine` and `env` change, which is the point: a value taken apart
/// hands back those thunks, forced or not.
struct ValNode {
    head: VHead,
    /// `Lam` only; [`NIL_ENV`] otherwise.
    env: EnvId,
    spine: VSpine,
    /// `IsValue`'s `Value Blocked_` (`Fast.hs:510`): what forcing a forced
    /// thunk reports, without evaluating anything.
    why: NotBlocked,
    blocker: Blocker,
    /// The internal decode ([`Machine::quote`]), memoised.  The boundary
    /// decode does not read it (see [`Machine::decode_val`]).
    memo: Option<TermId>,
    /// [`Machine::forces`] when `memo` was written.
    memo_at: u32,
}

/// A placeholder for [`ThunkSlot::term`] of a thunk whose value is a node:
/// a persistent handle, never read (the state is tested first) and never
/// traced by the collector.
fn placeholder_term() -> TermId {
    TermId::from_raw(1)
}

/// A job of the iterative decoder ([`Machine::decode`]).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum DJob {
    Thunk(ThunkId),
    Env(EnvId),
    Val(ValId),
}

/// What a [`DJob`] decodes to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum DOut {
    Term(TermId),
    Subst(SubstId),
}

#[derive(Clone, Copy)]
struct ThunkSlot {
    term: TermId,
    env: EnvId,
    state: ThunkState,
    /// The closure with its environment substituted in but *not* reduced.
    /// Computed at most once — this is the sharing trap 3 is about.
    quoted: Option<TermId>,
    /// [`Machine::forces`] when `quoted` was written.
    quoted_at: u32,
}

/// One spine entry, carrying the `MaybeReduced` tag.
///
/// > This is not an optimisation, it is *required for correctness*: when
/// > matching gets stuck, the `NoReduction` result must carry the
/// > already-reduced arguments back out, or the caller re-reduces them and the
/// > blocker is wrong.
#[derive(Clone, Copy)]
struct Slot {
    elim: SElim,
    /// `NotReduced` is [`Red::NONE`], `Reduced b` names `b`; see [`Red`].
    reduced: Red,
}

/// A slot's `MaybeReduced` tag, as a handle: [`Red::NONE`] is `NotReduced`,
/// [`Red::PLAIN`] is `Reduced (NotBlocked ReallyNotBlocked ())`, and any
/// other value is `Reduced b` for the `b` it names in [`Machine::reds`].
///
/// A [`Blocked`] is 24 bytes and holds an `Arc`, so an inline tag made a
/// slot 40 bytes, a [`Spine`] 248 and every [`Focus`] and [`Frame`] over
/// 250: each machine step moved that much, and every slot copy (a splice, a
/// catch-all snapshot) bumped and dropped reference counts.  The handle makes
/// a slot 20 bytes and `Copy`.  The table is append-only within a run and
/// compacted by the collector ([`gc`]), which rewrites every handle as it
/// rewrites thunk ids.  Pure representation: [`Machine::red`] gives back the
/// tag the slot used to hold.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Red(u32);

impl Red {
    const NONE: Red = Red(0);
    const PLAIN: Red = Red(1);

    #[inline]
    fn is_none(self) -> bool {
        self == Red::NONE
    }

    #[inline]
    fn is_some(self) -> bool {
        self != Red::NONE
    }

    /// The index in [`Machine::reds`] of a handle that names an entry.
    #[inline]
    fn index(self) -> Option<usize> {
        (self.0 >= 2).then(|| (self.0 - 2) as usize)
    }

    #[inline]
    fn of_index(i: usize) -> Red {
        Red(u32::try_from(i + 2).expect("reduction slot-tag table overflow"))
    }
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

/// An owned spine, first elimination first: what the cold paths (the
/// primitives, `reduceIApply`'s scan, metas, rewriting) hold.  The hot paths
/// keep their spine on [`Machine::args`] instead; see there.
type Spine = SmallVec<[Slot; 6]>;

/// An owned copy of a spine *in stack order* ([`Machine::args`]): the first
/// elimination last.  What a match saves for backtracking and for `patch`;
/// restored by copying it back onto the stack as it is.  A newtype so that
/// it cannot be mistaken for a [`Spine`], whose order is the other way.
#[derive(Clone, Default)]
struct RevSpine(SmallVec<[Slot; 6]>);

/// A step in a case tree: enough to re-find a node from the root.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PathStep {
    Con(u32),
    Eta,
    Lit(u32),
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
    spine: RevSpine,
}

#[derive(Clone)]
struct MatchState {
    f: QNameId,
    root: Rc<CompiledClauses>,
    path: Path,
    /// The match's spine is `Machine::args[base..]`, the top of the
    /// argument stack (first elimination on top): `match'`'s `es`, which
    /// upstream threads through the recursion and `Fast.hs` keeps in the
    /// `CaseK` frame.  A match is the focus, or suspended in the topmost
    /// [`Frame::CaseArg`] while its scrutinee is forced above it, so its
    /// spine is always the stack's top segment.
    base: u32,
    /// The spine as it was when matching began.  A stuck match returns `f`
    /// applied to *this*, not to the current spine: upstream's `patch`
    /// (`Match.hs`) puts every split argument back in its original shape.
    /// `spine` has had constructor arguments spliced in and matched literals
    /// and projections removed, so a term rebuilt from it forgets which
    /// constructor was matched -- `g true n` and `g false n` both became
    /// `g n`, and `g true n ≡ g false n` was accepted by `refl`.  The thunks
    /// are shared, so what was forced along the way is still reduced here.
    ///
    /// `None` while the spine still has its original shape: only the
    /// eliminations of `orig` are read (a stuck match rebuilds `f` from
    /// them), and those change only by a split, which saves the original
    /// first ([`Machine::save_orig`]).  The `MaybeReduced` tags a forced
    /// argument writes into the spine are not read from here.  Read it
    /// through [`Machine::match_orig`].
    orig: Option<RevSpine>,
    catchalls: Vec<CatchAll>,
    why: NotBlocked,
    blocker: Blocker,
    /// `envSimplification` (`CompiledClause/Match.hs:65`): has this match
    /// split on a constructor, literal, projection or `DefP` head yet?
    /// Upstream sets it with `performedSimplification`, a `localTC` around
    /// the rest of `match'`, so it is never reset, not even on backtracking
    /// to a catch-all; neither is this.  Only [`simplify`]'s top gate reads
    /// it; batch reduction writes it and ignores it.
    simpl: bool,
}

enum Frame {
    /// Apply a spine to whatever value comes back: `Fast.hs`'s spine kept
    /// under the evaluation of the head, here `Machine::args[start..end]`,
    /// left where it was.  The head's evaluation runs above `end` and, when
    /// its value comes back, has consumed everything it pushed: the stack is
    /// at `end` again (checked; see [`Machine::args`]).
    Apply { start: u32, end: u32 },
    /// `UpdateThunk ps`: write the value into these thunks.  Batched.
    UpdateThunk(SmallVec<[ThunkId; 4]>),
    /// Matching suspended because it needed spine slot `idx` in whnf.
    CaseArg(CaseArgFrame),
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
    /// `FromTerm Integer` for an argument of a [`crate::primitive::scalar`]
    /// row (`primIntToFloat`, `primRatioToFloat`, `primFloatEncode`),
    /// suspended while the `u` of `pos u` / `negsuc u` is reduced.
    IntArg(Box<IntArgFrame>),
    /// `reduceIApply'` (`Reduce.hs:567`), suspended while the interval
    /// argument `r` of the `idx`th `IApply` is reduced: `r <- reduceB' r`.  A
    /// frame and not a nested `whnf` for the reason `PrimArg` is one — `r` is
    /// an interval expression of user-chosen depth.
    IApplyArg(Box<IApplyArgFrame>),
    /// `fmap (<* r)`: the head under an `IApply` whose interval argument did
    /// not reduce to an endpoint is reduced as usual, and `r`'s blocker is
    /// joined onto whatever comes back.  Only pushed when that blocker is not
    /// `alwaysUnblock`.
    AddBlocker(Blocker),
}

/// The head whose spine `reduceIApply'` is scanning, and what to do with it
/// once no `IApply` fires.  `slowReduceTerm` (`Reduce.hs:623`) calls
/// `reduceIApply` for exactly these four heads.
#[derive(Clone, Copy)]
enum IApplyHead {
    /// A variable free in the ambient context (already de Bruijn-adjusted).
    Var(u32),
    Def(QNameId),
    Con(ConHeadId, crate::syntax_internal::ConInfo),
    Meta(agda_syntax::common::MetaId),
}

/// State of one `reduceIApply'` scan; see [`Frame::IApplyArg`].
struct IApplyArgFrame {
    head: IApplyHead,
    spine: Spine,
    idx: usize,
    thunk: ThunkId,
    /// The join of the blockers of the `IApply` arguments already passed.
    blocker: Blocker,
}

/// State of one scalar row's `FromTerm Integer` decode; see [`Frame::IntArg`].
struct IntArgFrame {
    p: agda_syntax::builtin::PrimitiveId,
    f: QNameId,
    arity: u32,
    spine: Spine,
    /// The spine slot being decoded.
    idx: usize,
    /// The `pos`/`negsuc` node, to rebuild around the reduced `u`.
    con: crate::syntax_internal::ConHeadId,
    con_info: crate::syntax_internal::ConInfo,
    arg_info: ArgInfoId,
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


/// One [`Machine::unfold_memo`] entry: the unfolding decision, and the
/// primitive behind the name.
#[derive(Clone)]
struct UnfoldMemo {
    #[allow(clippy::type_complexity)]
    decision: Option<(bool, bool, Option<CCId>, bool, Option<Rc<CompiledClauses>>)>,
    prim: Option<agda_syntax::builtin::PrimitiveId>,
    /// [`def_type_is_prop`], once final ([`def_type_is_prop_final`]).
    prop: Option<bool>,
    /// The case tree a match of the name runs: its compiled clauses, or a
    /// copy's one-leaf tree ([`copy_clause_tree`]).
    root: Option<Rc<CompiledClauses>>,
}

struct CaseArgFrame {
    st: Box<MatchState>,
    idx: usize,
    thunk: ThunkId,
    /// The top of the match's spine on [`Machine::args`] when it suspended;
    /// the stack is there again when the scrutinee's value comes back.
    end: u32,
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
    /// `term` under `env`, applied to the spine `Machine::args[base..]`
    /// (the top of the argument stack; see [`Machine::args`]).
    Eval {
        term: TermId,
        env: EnvId,
        base: u32,
    },
    Value {
        val: Val,
        why: NotBlocked,
        blocker: Blocker,
    },
    Match(Box<MatchState>),
}

struct Machine {
    ctrl: Vec<Frame>,
    /// The argument stack: every spine the machine is working on, the
    /// focus's on top, each in *stack order* (its first elimination on top,
    /// so slot `i` of the top spine is `args[len - 1 - i]`).
    ///
    /// `Fast.hs`'s spines are Haskell lists held by the focus and by the
    /// `Apply`/`CaseK` control frames, and the operations on them are
    /// prepending (a head's own eliminations, `clApply`'s node spine),
    /// dropping a prefix (beta, `Done`) and splicing near the front (`CaseK`).
    /// In stack order those are pushes, pops and a short shift at the top,
    /// so a spine is never copied from one step to the next: the focus, a
    /// match and an `Apply` frame name theirs by its base.  The discipline
    /// is the control stack's: a frame's spine lies below everything the
    /// evaluation above it pushes, and that evaluation has consumed all of
    /// it when its value comes back.  The frames that hold a spine record
    /// its top (`end`) and check it, and a run that ends with anything left
    /// on the stack refuses: an imbalance is a refusal, never a wrong spine.
    args: Vec<Slot>,
    /// Boxes of finished matches, reused by [`Machine::new_match`].
    match_pool: Vec<Box<MatchState>>,
    thunks: Heap<ThunkSlot>,
    envs: Heap<EnvNode>,
    steps: u64,
    /// A step cap: `u64::MAX` (none, see [`SHARE_REFERENCE_STEP_LIMIT`])
    /// except on the share-check reference run.
    step_limit: u64,
    /// The live-heap guard; see [`LiveHeapGuard`].
    mem: LiveHeapGuard,
    /// Set only by [`try_reduce_non_recursive_clause`] and by [`simplify`]'s
    /// `unfoldDefinitionStep`: the outermost unfolding stops at its `Done`
    /// leaf (for `simplify`, also at its primitive's `redReturn`) instead of
    /// evaluating the result.
    top: Option<TopGate>,
    /// `redReturnNoSimpl` (`Primitive/Cubical.hs:411`): the primitive that
    /// just fired reports `NoSimplification`.  Written only on `primComp`'s
    /// non-`i1` arm; read only by [`simplify`]'s top gate.
    prim_no_simpl: bool,
    /// The [`ThunkId`] of `thunks[0]`, and the [`EnvId`] of `envs[0]`.  Zero
    /// until the first collection ([`gc`]); a collection moves the survivors
    /// to fresh ids above every id handed out so far, so a stale id falls
    /// below the base and its use panics rather than naming another thunk.
    thunk_base: u32,
    env_base: EnvId,
    /// Collect when the live heap passes this many bytes; see [`gc`].
    gc_next: u64,
    /// A collection was refused (see [`gc`]); do not try again in this run.
    gc_off: bool,
    /// `RAGDA_REDUCE_GC_STRESS=n`: collect every `n` steps (`0`: never
    /// force).  For proving the collector result-neutral, not for use.
    gc_stress: u64,
    /// The value heap, and the [`ValId`] of `vals[0]` (as `thunk_base`).
    vals: Heap<ValNode>,
    val_base: u32,
    /// The decoder met a cycle (impossible by construction); the run refuses.
    decode_failed: bool,
    /// Thunk updates so far: the stamp of every decode memo; see
    /// [`Machine::decode`].
    forces: u32,
    /// The decoder's job stack, kept between decodes.
    dstack: Vec<(DJob, bool)>,
    /// The `Reduced b` tags the slots name; see [`Red`].
    reds: Vec<Blocked<()>>,
    /// What [`Machine::unfold_def_go`] reads off each definition it meets,
    /// per name, for this run (upstream's `fastReduce` memoises its
    /// `compactDef` lookups the same way, `Reduce/Fast.hs` `memoQName`).  The
    /// signature and the environment do not change while one machine runs.
    unfold_memo: rustc_hash::FxHashMap<QNameId, UnfoldMemo>,
    /// Collections move nothing below this mark: the machine's own, raised
    /// only where long-lived state cannot be promoted.  See [`gc`],
    /// "Long-lived state".
    gc_floor: Option<crate::syntax_internal::ScratchMark>,
    /// [`crate::monad::state::TCState::long_lived_stamp`] at the last look.
    gc_stamp: [u64; 9],
    /// Where long-lived state stood when the run started, for
    /// [`crate::monad::state::TCState::promote_since_for_gc`].
    gc_origin: Option<crate::monad::state::ReclaimMark>,
    /// Long-lived state changed since the last promotion: it may hold
    /// scratch of this run, which a collection must promote first.
    gc_dirty: bool,
}

/// `thunks[_]`'s index for a thunk id.  `wrapping_sub` so that a stale id
/// below the base becomes an index far beyond the vector's length, and the
/// bounds check panics on it.
#[inline]
fn ti(base: u32, p: ThunkId) -> usize {
    p.0.wrapping_sub(base) as usize
}

/// `envs[_]`'s index for an environment id; see [`ti`].
#[inline]
fn ei(base: EnvId, e: EnvId) -> usize {
    e.wrapping_sub(base) as usize
}

/// One step of `unfoldDefinitionStep`, on the machine, with its result left
/// unevaluated: the outermost unfolding is gated.
struct TopGate {
    f: QNameId,
    mode: TopMode,
    /// `YesReduction _ v`: the body, substituted and applied to the rest.
    reduct: Option<TermId>,
    /// `YesReduction simpl _`'s `simpl`; read only for [`TopMode::Simplify`].
    simpl: bool,
}

/// Who gated the outermost unfolding.
enum TopMode {
    /// The `appDefE_` call of `tryReduceNonRecursiveClause`
    /// (`Termination/TermCheck.hs:1132-1135`), as state of the outermost
    /// match.
    Termination {
        /// `defTerminationUnconfirmed def` (`TypeChecking/Monad/Base.hs:3874`).
        unconfirmed: bool,
        /// `clauseRecursive` of `f`'s clauses, by clause number.
        recursive: Box<[crate::syntax_internal::ClauseRecursive]>,
    },
    /// `unfoldDefinition' keepGoing` from `instance Simplify Term`
    /// (`Reduce.hs:1172-1174`), whose `keepGoing simp v = return (simp,
    /// notBlocked v)` stops after exactly one step.  See [`simplify`].
    Simplify,
}

/// No bound on a single reduction's *work*.  `agda` has none: `Fast.hs`'s
/// `reduceTm` runs until it reaches a value, and a reduction that does not
/// terminate there does not terminate here either.  There used to be two
/// work caps, a 20M-step budget and a 1 GiB total-allocation budget, and
/// both refused (exit 86) reductions `agda` finishes: TypeTopology's
/// `Games.alpha-beta`, grammars' `Automaton.Demo`, cubical's
/// `Experiments.Combinatorics` (user decision 2026-11-26).  What stays is the
/// crash guard on the *live* heap ([`crate::mem_guard`]): a reduction that
/// would exhaust memory is refused rather than OOM-killed.
/// A constant-space loop runs until the harness's timeout, as in `agda`.
///
/// The one remaining step cap is [`Machine::step_limit`], `u64::MAX` except
/// in tests, which set this to show that a capped run terminates with an
/// error.  (It was the cap of `RAGDA_REDUCE_SHARE_CHECK`'s reference run,
/// deleted with the term-valued machine.)
#[cfg(test)]
pub(crate) const SHARE_REFERENCE_STEP_LIMIT: u64 = 20_000_000;

/// The live heap of one `whnf`, which [`crate::mem_guard`] now bounds.
///
/// A step budget once bounded the machine's *time*, and for a long time that
/// was taken to bound its memory as well.  It did not.  The thunk and environment
/// heaps below, and the scratch term tier the machine allocates into, all grow
/// monotonically within a single `run` and are reclaimed only when it ends, at
/// a measured ~85 bytes per step.  A twenty-million-step budget is therefore a
/// *1.7 GiB* memory budget, and that is not a hypothetical:
/// `test/Succeed/Issue4122.agda` is sixteen lines and peaked at **1690 MiB**
/// against `agda`'s 113 MiB, `Succeed/Issue3050.agda` at 656 MiB against 113
/// MiB, and those two were the largest peaks in the whole `Succeed` corpus —
/// the next file down was 300 MiB and the median was 12.5 MiB.
///
/// "Bound the peak, not just the total" and "fail gracefully rather than
/// being OOM-killed" both ask for the budget to be on
/// the resource that actually runs out, so here it is, in bytes.
///
/// # Choosing the number (history)
///
/// 256 MiB, which is roughly 15x the most any case in either corpus was
/// measured to need.  The measurement: with the step budget temporarily cut 100x
/// to 200_000 — which caps machine allocation at about 17 MB — a full
/// `sweep-corpora.sh` produced **byte-identical** `.tsv` files for both the
/// 1849 `Fail` and the 1994 `Succeed` cases, and `score.sh` was unchanged at
/// 657/4375.  Nothing in 4375 test cases needs even 17 MB in one `whnf`.
///
/// # Since the collector
///
/// The bytes charged are now the *live* ones: the machine's heaps after the
/// last collection plus the scratch held since the machine's mark, holes
/// excluded ([`gc`]).  A constant-space loop therefore no longer reaches the
/// budget however long it runs (`Succeed/Issue2159` scaled to a million steps
/// used to refuse here); what still does is a reduction whose *live* data
/// passed 256 MiB, or one that cannot be collected (see [`gc`]).
///
/// # Since 2026-11-26: the process's own limit
///
/// The fixed 256 MiB refused grammars' `Stress.Pipeline`, whose reduction
/// holds more than that live where agda peaks at 7.0 GB.  The live heap is
/// now judged against the process's memory limit ([`crate::mem_guard`]):
/// refused when twice it (the peak before the next collection), on top of
/// what the process held when the machine started, would pass the limit
/// less its margin; with no limit there is no guard, as in `agda`.
type LiveHeapGuard = crate::mem_guard::Guard;

/// How often the heap budget is checked, as a power-of-two step mask.
///
/// Between two collections the quantity bounded only grows, so sampling can
/// only overshoot, and only by one interval's worth of allocation — about
/// 350 kB at the measured rate, against a 256 MiB budget.  Checking every step
/// would put an arena call in the machine's innermost loop for nothing.  The
/// same check is where a collection is decided.
const HEAP_CHECK_MASK: u64 = 0xFFF;

/// The allocations of finished machines, for the next one to start with.
///
/// Most `whnf`s are a handful of steps, and a fresh machine paid for its
/// heaps' growth (four, eight, sixteen entries, each a reallocation) and its
/// tables every time.  A finished machine's buffers are emptied and kept
/// here instead, a few per thread, and only while they are small, so that
/// one large reduction does not stay resident.  Pure representation: a
/// machine built from them is empty, and [`Heap::capacity`], which every
/// budget reads, starts from zero as for a fresh `Vec`.
struct MachinePool {
    thunks: Vec<ThunkSlot>,
    envs: Vec<EnvNode>,
    vals: Vec<ValNode>,
    apply_slots: Vec<Slot>,
    dstack: Vec<(DJob, bool)>,
    unfold_memo: rustc_hash::FxHashMap<QNameId, UnfoldMemo>,
}

/// How many [`MachinePool`]s a thread keeps (nested reductions each take one).
const MACHINE_POOL_DEPTH: usize = 4;
/// How many finished match boxes a machine keeps ([`Machine::recycle_match`]).
const MATCH_POOL_DEPTH: usize = 16;
/// The largest heap segment, in entries, a [`MachinePool`] keeps.
const MACHINE_POOL_MAX: usize = 1 << 12;

thread_local! {
    static MACHINE_POOL: std::cell::RefCell<Vec<MachinePool>> = const { std::cell::RefCell::new(Vec::new()) };
}

impl Drop for Machine {
    fn drop(&mut self) {
        let small = self.thunks.first.capacity() <= MACHINE_POOL_MAX
            && self.envs.first.capacity() <= MACHINE_POOL_MAX
            && self.vals.first.capacity() <= MACHINE_POOL_MAX
            && self.args.capacity() <= MACHINE_POOL_MAX
            && self.dstack.capacity() <= MACHINE_POOL_MAX
            && self.unfold_memo.capacity() <= MACHINE_POOL_MAX;
        if !small {
            return;
        }
        let mut memo = std::mem::take(&mut self.unfold_memo);
        memo.clear();
        let mut apply_slots = std::mem::take(&mut self.args);
        apply_slots.clear();
        let mut dstack = std::mem::take(&mut self.dstack);
        dstack.clear();
        let p = MachinePool {
            thunks: self.thunks.take_buffer(),
            envs: self.envs.take_buffer(),
            vals: self.vals.take_buffer(),
            apply_slots,
            dstack,
            unfold_memo: memo,
        };
        let _ = MACHINE_POOL.try_with(|pool| {
            if let Ok(mut pool) = pool.try_borrow_mut() {
                if pool.len() < MACHINE_POOL_DEPTH {
                    pool.push(p);
                }
            }
        });
    }
}

impl Machine {
    fn new() -> Machine {
        let pooled = MACHINE_POOL
            .try_with(|pool| pool.try_borrow_mut().ok().and_then(|mut p| p.pop()))
            .ok()
            .flatten();
        let mut m = Machine::new_empty();
        if let Some(p) = pooled {
            m.thunks = Heap::from_buffer(p.thunks);
            m.envs = Heap::from_buffer(p.envs);
            m.vals = Heap::from_buffer(p.vals);
            m.args = p.apply_slots;
            m.dstack = p.dstack;
            m.unfold_memo = p.unfold_memo;
        }
        m
    }

    fn new_empty() -> Machine {
        Machine {
            ctrl: Vec::new(),
            args: Vec::new(),
            match_pool: Vec::new(),
            thunks: Heap::new(),
            envs: Heap::new(),
            steps: 0,
            step_limit: u64::MAX,
            mem: LiveHeapGuard::new(),
            top: None,
            prim_no_simpl: false,
            thunk_base: 0,
            env_base: 0,
            gc_next: gc::GC_MIN_BYTES,
            gc_off: false,
            gc_stress: gc::stress(),
            gc_floor: None,
            gc_stamp: [0; 9],
            gc_origin: None,
            gc_dirty: false,
            vals: Heap::new(),
            val_base: 0,
            decode_failed: false,
            forces: 0,
            dstack: Vec::new(),
            reds: Vec::new(),
            unfold_memo: Default::default(),
        }
    }

    /// The tag a slot holds ([`Red`]).
    #[inline]
    fn red(&self, r: Red) -> Option<Blocked<()>> {
        match r.index() {
            None if r.is_none() => None,
            None => Some(Blocked::not_blocked(())),
            Some(i) => Some(self.reds[i].clone()),
        }
    }

    /// A handle for the tag `Reduced b`.
    #[inline]
    fn mk_red(&mut self, b: Blocked<()>) -> Red {
        if let Blocked::NotBlocked(NotBlocked::ReallyNotBlocked, ()) = b {
            return Red::PLAIN;
        }
        self.reds.push(b);
        Red::of_index(self.reds.len() - 1)
    }

    /// The machine's own heaps, in bytes.  The other half of the budget in
    /// [`LiveHeapGuard`]; the scratch term tier is the rest.
    ///
    /// `capacity`, not `len`: these are the bytes actually held from the
    /// allocator, and a `Vec` that doubled is holding them whether or not it
    /// has filled them.
    fn heap_bytes(&self) -> u64 {
        use std::mem::size_of;
        (self.ctrl.capacity() * size_of::<Frame>()
            + self.thunks.capacity() * size_of::<ThunkSlot>()
            + self.envs.capacity() * size_of::<EnvNode>()
            + self.vals.capacity() * size_of::<ValNode>()
            + self.reds.capacity() * size_of::<Blocked<()>>()) as u64
    }

    /* -- the thunk heap ----------------------------------------------- */

    #[inline]
    fn new_thunk(&mut self, term: TermId, env: EnvId) -> ThunkId {
        self.thunks.push(ThunkSlot {
            term,
            env,
            state: ThunkState::Unevaled,
            // With no environment there is nothing to substitute, so the
            // decoded form is the term itself.
            quoted: if env == NIL_ENV { Some(term) } else { None },
            quoted_at: 0,
        });
        ThunkId(self.thunk_base + (self.thunks.len() - 1) as u32)
    }

    fn value_thunk(&mut self, term: TermId) -> ThunkId {
        let p = self.new_thunk(term, NIL_ENV);
        self.set_whnf(p, Val::Term(term));
        p
    }

    /// A thunk that is already the value `v`.
    fn val_thunk(&mut self, v: Val) -> ThunkId {
        let p = self.new_thunk(placeholder_term(), NIL_ENV);
        self.set_whnf(p, v);
        p
    }

    /* -- the value heap ----------------------------------------------- */

    fn new_val(
        &mut self,
        head: VHead,
        env: EnvId,
        spine: VSpine,
        why: NotBlocked,
        blocker: Blocker,
    ) -> Val {
        self.vals.push(ValNode { head, env, spine, why, blocker, memo: None, memo_at: 0 });
        Val::Node(ValId(self.val_base + (self.vals.len() - 1) as u32))
    }

    #[inline]
    fn node(&self, n: ValId) -> &ValNode {
        &self.vals[n.0.wrapping_sub(self.val_base) as usize]
    }

    #[inline]
    fn node_mut(&mut self, n: ValId) -> &mut ValNode {
        &mut self.vals[n.0.wrapping_sub(self.val_base) as usize]
    }

    /// A value focus with the value's own blocking: a node's stored one
    /// (`Fast.hs`: a value closure is not evaluated again).
    #[inline]
    fn val_focus(&self, v: Val) -> Focus {
        match v {
            Val::Term(_) => Focus::Value {
                val: v,
                why: NotBlocked::ReallyNotBlocked,
                blocker: Blocker::always(),
            },
            Val::Node(n) => {
                let nd = self.node(n);
                Focus::Value { val: v, why: nd.why, blocker: nd.blocker.clone() }
            }
        }
    }

    /// The eliminations of a spine, for a node.
    fn spine_elims(spine: &Spine) -> VSpine {
        spine.iter().map(|s| s.elim).collect()
    }

    /// The eliminations of a spine in stack order, first first.
    fn rev_elims(slots: &[Slot]) -> VSpine {
        slots.iter().rev().map(|s| s.elim).collect()
    }

    /* -- the argument stack ([`Machine::args`]) -------------------------- */

    /// The stack's height, as a spine base.
    #[inline]
    fn top(&self) -> u32 {
        self.args.len() as u32
    }

    /// How many slots the top spine, based at `base`, has.
    #[inline]
    fn sp_len(&self, base: u32) -> usize {
        self.args.len() - base as usize
    }

    /// The stack index of slot `i` of the top spine.
    #[inline]
    fn sp_ix(&self, i: usize) -> usize {
        self.args.len() - 1 - i
    }

    /// Slot `i` of the top spine.
    #[inline]
    fn sp(&self, i: usize) -> Slot {
        self.args[self.args.len() - 1 - i]
    }

    /// Push `spine` (first elimination first) as a new top spine; its base.
    #[inline]
    fn push_spine(&mut self, spine: &[Slot]) -> u32 {
        let base = self.top();
        self.args.extend(spine.iter().rev().copied());
        base
    }

    /// Take the top spine, based at `base`, off the stack as an owned
    /// [`Spine`], for the cold paths that hold one.
    fn take_spine(&mut self, base: u32) -> Spine {
        let s: Spine = self.args[base as usize..].iter().rev().copied().collect();
        self.args.truncate(base as usize);
        s
    }

    /// The top spine's eliminations as a node's spine, and the spine popped.
    #[inline]
    fn pop_elims(&mut self, base: u32) -> VSpine {
        let es = Self::rev_elims(&self.args[base as usize..]);
        self.args.truncate(base as usize);
        es
    }

    /// The top spine quoted, and popped.
    fn pop_quoted(&mut self, terms: &mut Terms, base: u32) -> SmallVec<[Elim; 6]> {
        let sp = self.take_spine(base);
        self.quote_spine(terms, &sp)
    }

    /// `v` applied to the top spine, based at `base`.  A `Term` value is
    /// evaluated as the term it is (terms mode's behaviour).  A node is
    /// `clApply` (`Fast.hs`): with more eliminations a value is a closure
    /// again, its head re-entered with the node's own spine in front, the
    /// same thunks.  In front is on top: the node's spine is pushed.
    fn apply_val(&mut self, tc: &mut Tc<'_>, v: Val, base: u32) -> TCM<Focus> {
        let n = match v {
            Val::Term(t) => return Ok(Focus::Eval { term: t, env: NIL_ENV, base }),
            Val::Node(n) => n,
        };
        if self.sp_len(base) == 0 {
            return Ok(self.val_focus(v));
        }
        let nd = &self.vals[n.0.wrapping_sub(self.val_base) as usize];
        let (head, env) = (nd.head, nd.env);
        self.args.extend(nd.spine.iter().rev().map(|&elim| Slot { elim, reduced: Red::NONE }));
        match head {
            VHead::Lam(t) => Ok(Focus::Eval { term: t, env, base }),
            VHead::Con(c, ci) => {
                self.reduce_iapply_fast(tc, IApplyHead::Con(c, ci), base, 0)
            }
            VHead::Def(f) => self.reduce_iapply_fast(tc, IApplyHead::Def(f), base, 0),
            VHead::Var(i) => self.reduce_iapply_fast(tc, IApplyHead::Var(i), base, 0),
        }
    }

    /// Update a thunk with its value: `storePointer` (`Fast.hs:603`), which
    /// *overwrites* the closure.  The value here is a term with no
    /// environment, so the closure's term and environment are dropped:
    /// otherwise every forced thunk keeps the environment it was built in,
    /// and through it every older thunk, alive for the reduction collector.
    /// Nothing reads `term`/`env` of a thunk in `Whnf` ([`Machine::force`]
    /// and [`Machine::quote`] test the state first).
    fn set_whnf(&mut self, p: ThunkId, v: Val) {
        // Every decode made before this one may now be stale.
        self.forces = self.forces.wrapping_add(1);
        self.thunks[ti(self.thunk_base, p)] = match v {
            Val::Term(t) => ThunkSlot {
                term: t,
                env: NIL_ENV,
                state: ThunkState::Whnf(v),
                quoted: Some(t),
                quoted_at: 0,
            },
            // The decode is the node's (`ValNode::memo`).
            Val::Node(_) => ThunkSlot {
                term: placeholder_term(),
                env: NIL_ENV,
                state: ThunkState::Whnf(v),
                quoted: None,
                quoted_at: 0,
            },
        };
    }

    /// The `UpdateThunk ps` frame met the value `val` with blocking
    /// `(why, blocker)`: write it into `ps`, and return what was written.
    ///
    /// A node records the blocking it was built with; one that came back
    /// with other blocking (an `<* r` joined on the way, `Frame::AddBlocker`)
    /// is stored as a copy carrying the blocking it returned with, which is
    /// what forcing the thunk again must report.
    fn update_thunks(
        &mut self,
        ps: SmallVec<[ThunkId; 4]>,
        val: Val,
        why: NotBlocked,
        blocker: &Blocker,
    ) -> Val {
        let stored = match val {
            Val::Node(n) if self.node(n).why != why || self.node(n).blocker != *blocker => {
                let nd = self.node(n);
                let (h, e, sp) = (nd.head, nd.env, nd.spine.clone());
                self.new_val(h, e, sp, why, blocker.clone())
            }
            v => v,
        };
        for p in ps {
            self.set_whnf(p, stored);
        }
        stored
    }

    #[inline]
    fn push_env(&mut self, head: ThunkId, tail: EnvId) -> EnvId {
        let id = self.env_base + self.envs.len() as EnvId;
        let (len, run) = if tail == NIL_ENV {
            (1, 0)
        } else {
            let t = &self.envs[ei(self.env_base, tail)];
            (t.len + 1, if tail.wrapping_add(1) == id { t.run + 1 } else { 0 })
        };
        self.envs.push(EnvNode { head, tail, len, subst: NO_SUBST, subst_at: 0, run });
        id
    }

    #[inline]
    fn env_len(&self, e: EnvId) -> u32 {
        if e == NIL_ENV {
            0
        } else {
            self.envs[ei(self.env_base, e)].len
        }
    }

    /// The `i`-th binding, counting from the innermost.
    #[inline]
    fn env_nth(&self, mut e: EnvId, mut i: u32) -> Option<ThunkId> {
        loop {
            if e == NIL_ENV {
                return None;
            }
            let at = ei(self.env_base, e);
            let node = &self.envs[at];
            if i <= node.run {
                // The `i`th cell down the chain is the `i`th below in the
                // heap ([`EnvNode::run`]).
                return Some(self.envs[at - i as usize].head);
            }
            // Past the run: from the tail of its lowest cell.
            i -= node.run + 1;
            e = self.envs[at - node.run as usize].tail;
        }
    }

    /* -- quoting: closure -> TermId ----------------------------------- */

    /// The substitution an environment denotes: `parallelS [q0, .., q(n-1)]`.
    ///
    /// Memoised per environment (an internal decode, [`Machine::decode`]).
    /// Recomputing it is what makes a naive closure machine quadratic.
    fn env_substitution(&mut self, terms: &mut Terms, e: EnvId) -> SubstId {
        if e == NIL_ENV {
            return id_s();
        }
        match self.decode(terms, DJob::Env(e), false) {
            DOut::Subst(s) => s,
            DOut::Term(_) => unreachable!("an environment decodes to a substitution"),
        }
    }

    /// Decode a thunk to a term without reducing it.
    ///
    /// A thunk that has already been forced decodes to its whnf — a more
    /// reduced but equal term, which is exactly the sharing the thunk heap
    /// exists for.
    fn quote(&mut self, terms: &mut Terms, p: ThunkId) -> TermId {
        match self.thunks[ti(self.thunk_base, p)].state {
            ThunkState::Whnf(Val::Term(v)) => {
                self.thunks[ti(self.thunk_base, p)].quoted = Some(v);
                return v;
            }
            ThunkState::Whnf(Val::Node(n)) => return self.quote_val(terms, Val::Node(n)),
            _ => {}
        }
        if let Some(q) = self.thunks[ti(self.thunk_base, p)].quoted {
            return q;
        }
        // Lazy: `Fast.hs`'s environment is a
        // thunk; quoting it is a pending substitution, forced where read.
        self.decode_term(terms, DJob::Thunk(p), false)
    }

    fn quote_elims(&mut self, terms: &mut Terms, es: &[SElim]) -> SmallVec<[Elim; 6]> {
        let mut out = SmallVec::with_capacity(es.len());
        for &e in es {
            let q = self.quote_slot(terms, &Slot { elim: e, reduced: Red::NONE });
            out.push(q);
        }
        out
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

    /* -- decoding ------------------------------------------------------ */

    /// The internal decode of a value (memoised in the node).
    fn quote_val(&mut self, terms: &mut Terms, v: Val) -> TermId {
        match v {
            Val::Term(t) => t,
            Val::Node(n) => match self.node(n).memo {
                Some(m) => m,
                None => self.decode_term(terms, DJob::Val(n), false),
            },
        }
    }

    /// The **boundary** decode of a value: `decodeClosure` (`Fast.hs:816`)
    /// at the end of the run, so every pointer is read in its final state.
    /// A memo is read only if no thunk was forced since it was written
    /// ([`Machine::forces`]); anything older may predate a force.
    fn decode_val(&mut self, terms: &mut Terms, v: Val) -> TermId {
        match v {
            Val::Term(t) => t,
            // The head is forced (a function value decodes to a pending
            // substitution), as a whnf's head always was.
            Val::Node(n) => {
                let t = self.decode_term(terms, DJob::Val(n), true);
                terms.force(t)
            }
        }
    }

    fn decode_term(&mut self, terms: &mut Terms, j: DJob, fresh: bool) -> TermId {
        match self.decode(terms, j, fresh) {
            DOut::Term(t) => t,
            DOut::Subst(_) => unreachable!("a thunk or a value decodes to a term"),
        }
    }

    /// The decoder: thunks, environments and value nodes to terms and
    /// substitutions, on an explicit stack (a value's depth is user-sized:
    /// a `suc` chain of a hundred thousand nodes).  Every result is
    /// memoised in the heaps with the force count it was made at.  An
    /// internal decode (`fresh` false) reads any memo: one that predates a
    /// force is an equal, less reduced term.  The boundary decode (`fresh`)
    /// reads only memos made since the last force, which are exactly what a
    /// decode now would build.
    fn decode(&mut self, terms: &mut Terms, root: DJob, fresh: bool) -> DOut {
        if let Some(o) = self.d_get(root, fresh) {
            return o;
        }
        // The common case first, allocating nothing: every dependency is
        // already decoded (or needs no decoding).
        let mut deps: SmallVec<[DJob; 8]> = SmallVec::new();
        self.d_deps(root, &mut deps);
        if deps.iter().all(|d| self.d_get(*d, fresh).is_some()) {
            let out = self.d_build(terms, root, fresh);
            self.d_put(root, out);
            return out;
        }
        // A job is expanded at most once per decode unless the heap has a
        // cycle, which it cannot (a thunk's value never holds the thunk):
        // past this many expansions the decode is abandoned and the run
        // refuses (`decode_failed`) rather than loop.
        let mut budget: u64 =
            4 * (self.thunks.len() + self.envs.len() + self.vals.len()) as u64 + 64;
        let mut stack = std::mem::take(&mut self.dstack);
        stack.clear();
        stack.push((root, false));
        while let Some((j, expanded)) = stack.pop() {
            if self.d_get(j, fresh).is_some() {
                continue;
            }
            if !expanded {
                deps.clear();
                self.d_deps(j, &mut deps);
                let before = stack.len();
                for d in deps.iter().copied() {
                    if self.d_get(d, fresh).is_none() {
                        stack.push((d, false));
                    }
                }
                if stack.len() != before {
                    stack.insert(before, (j, true));
                    if budget == 0 {
                        self.decode_failed = true;
                        break;
                    }
                    budget -= 1;
                    continue;
                }
            }
            let out = self.d_build(terms, j, fresh);
            self.d_put(j, out);
        }
        stack.clear();
        self.dstack = stack;
        match self.d_get(root, fresh) {
            Some(o) => o,
            None => {
                self.decode_failed = true;
                self.d_build(terms, root, fresh)
            }
        }
    }

    fn d_get(&self, j: DJob, fresh: bool) -> Option<DOut> {
        let ok = |at: u32| !fresh || at == self.forces;
        match j {
            DJob::Thunk(p) => {
                let s = &self.thunks[ti(self.thunk_base, p)];
                match s.state {
                    ThunkState::Whnf(Val::Term(t)) => Some(DOut::Term(t)),
                    ThunkState::Whnf(Val::Node(n)) => self.d_get(DJob::Val(n), fresh),
                    _ if s.env == NIL_ENV => Some(DOut::Term(s.term)),
                    _ => s.quoted.filter(|_| ok(s.quoted_at)).map(DOut::Term),
                }
            }
            DJob::Env(e) => {
                if e == NIL_ENV {
                    return Some(DOut::Subst(id_s()));
                }
                let n = &self.envs[ei(self.env_base, e)];
                n.subst().filter(|_| ok(n.subst_at)).map(DOut::Subst)
            }
            DJob::Val(n) => {
                let nd = self.node(n);
                nd.memo.filter(|_| ok(nd.memo_at)).map(DOut::Term)
            }
        }
    }

    fn d_put(&mut self, j: DJob, o: DOut) {
        let at = self.forces;
        match (j, o) {
            (DJob::Thunk(p), DOut::Term(t)) => {
                let s = &mut self.thunks[ti(self.thunk_base, p)];
                // A forced thunk's decode is its node's (or its term).
                if !matches!(s.state, ThunkState::Whnf(_)) {
                    s.quoted = Some(t);
                    s.quoted_at = at;
                }
            }
            (DJob::Env(e), DOut::Subst(s)) => {
                let n = &mut self.envs[ei(self.env_base, e)];
                n.subst = s.0;
                n.subst_at = at;
            }
            (DJob::Val(n), DOut::Term(t)) => {
                let nd = self.node_mut(n);
                nd.memo = Some(t);
                nd.memo_at = at;
            }
            _ => unreachable!("decoder output of the wrong kind"),
        }
    }

    fn d_deps(&self, j: DJob, out: &mut SmallVec<[DJob; 8]>) {
        match j {
            DJob::Thunk(p) => {
                let s = &self.thunks[ti(self.thunk_base, p)];
                match s.state {
                    ThunkState::Whnf(Val::Term(_)) => {}
                    ThunkState::Whnf(Val::Node(n)) => out.push(DJob::Val(n)),
                    _ => {
                        if s.env != NIL_ENV {
                            out.push(DJob::Env(s.env));
                        }
                    }
                }
            }
            DJob::Env(mut e) => {
                while e != NIL_ENV {
                    let node = self.envs[ei(self.env_base, e)];
                    out.push(DJob::Thunk(node.head));
                    e = node.tail;
                }
            }
            DJob::Val(n) => {
                let nd = self.node(n);
                for el in nd.spine.iter() {
                    match *el {
                        SElim::Apply(_, p) => out.push(DJob::Thunk(p)),
                        SElim::Proj(..) => {}
                        SElim::IApply(x, y, r) => {
                            out.push(DJob::Thunk(x));
                            out.push(DJob::Thunk(y));
                            out.push(DJob::Thunk(r));
                        }
                    }
                }
                if nd.env != NIL_ENV {
                    out.push(DJob::Env(nd.env));
                }
            }
        }
    }

    /// One decoder step, its dependencies done (a missing one is a cycle,
    /// already reported through `decode_failed`).
    fn d_build(&mut self, terms: &mut Terms, j: DJob, fresh: bool) -> DOut {
        let term_of = |this: &Self, d: DJob| -> TermId {
            match this.d_get(d, fresh) {
                Some(DOut::Term(t)) => t,
                _ => placeholder_term(),
            }
        };
        let subst_of = |this: &Self, e: EnvId| -> SubstId {
            match this.d_get(DJob::Env(e), fresh) {
                Some(DOut::Subst(s)) => s,
                _ => id_s(),
            }
        };
        match j {
            DJob::Thunk(p) => {
                let s = self.thunks[ti(self.thunk_base, p)];
                match s.state {
                    ThunkState::Whnf(Val::Term(t)) => DOut::Term(t),
                    ThunkState::Whnf(Val::Node(n)) => DOut::Term(term_of(self, DJob::Val(n))),
                    _ => {
                        if s.env == NIL_ENV {
                            return DOut::Term(s.term);
                        }
                        let rho = subst_of(self, s.env);
                        let _site = crate::syntax_internal::subst_stats::site(
                            crate::syntax_internal::subst_stats::Site::MachineQuote,
                        );
                        DOut::Term(crate::substitute::defer(terms, rho, s.term))
                    }
                }
            }
            DJob::Env(e) => {
                let mut us: SmallVec<[TermId; 8]> = SmallVec::new();
                let mut cur = e;
                while cur != NIL_ENV {
                    let node = self.envs[ei(self.env_base, cur)];
                    us.push(term_of(self, DJob::Thunk(node.head)));
                    cur = node.tail;
                }
                let s = parallel_s(terms, &us);
                debug_assert!(s.0 != NO_SUBST);
                DOut::Subst(s)
            }
            DJob::Val(n) => {
                let (head, env) = (self.node(n).head, self.node(n).env);
                let mut es: SmallVec<[Elim; 6]> = SmallVec::new();
                for el in self.node(n).spine.iter() {
                    es.push(match *el {
                        SElim::Apply(i, p) => Elim::Apply(i, term_of(self, DJob::Thunk(p))),
                        SElim::Proj(o, f) => Elim::Proj(o, f),
                        SElim::IApply(x, y, r) => Elim::IApply(
                            term_of(self, DJob::Thunk(x)),
                            term_of(self, DJob::Thunk(y)),
                            term_of(self, DJob::Thunk(r)),
                        ),
                    });
                }
                DOut::Term(match head {
                    VHead::Con(c, ci) => terms.con(Tier::Scratch, c, ci, &es),
                    VHead::Def(f) => terms.def(Tier::Scratch, f, &es),
                    VHead::Var(i) => terms.var(Tier::Scratch, i, &es),
                    VHead::Lam(t) => {
                        debug_assert!(es.is_empty(), "a function value has no spine");
                        if env == NIL_ENV {
                            t
                        } else {
                            let rho = subst_of(self, env);
                            crate::substitute::defer(terms, rho, t)
                        }
                    }
                })
            }
        }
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
                reduced: Red::NONE,
            });
        }
        out
    }

    /* -- the loop ------------------------------------------------------ */

    fn run(&mut self, tc: &mut Tc<'_>, t: TermId) -> TCM<Blocked<TermId>> {
        let focus = Focus::Eval { term: t, env: NIL_ENV, base: self.top() };
        self.run_focus(tc, focus)
    }

    fn run_focus(&mut self, tc: &mut Tc<'_>, mut focus: Focus) -> TCM<Blocked<TermId>> {
        // Where this machine's share of the scratch tier starts.  See
        // [`LiveHeapGuard`].
        let scratch_start = tc.st.terms.scratch_mark();
        self.gc_floor = Some(scratch_start);
        self.gc_stamp = tc.st.long_lived_stamp();
        self.gc_origin = Some(tc.st.reclaim_watermark());
        self.gc_dirty = false;
        loop {
            self.steps += 1;
            if self.steps > self.step_limit {
                return Err(TCErr::OutOfMemory(Box::new(BudgetErrorData {
                    what: "reduction steps (share-check reference run)",
                    budget: self.step_limit,
                    call: tc.env.call.clone(),
                })));
            }
            let stress = self.gc_stress != 0 && self.steps % self.gc_stress == 0;
            if self.steps & HEAP_CHECK_MASK == 0 || stress {
                // Long-lived state picked up new entries since the last look:
                // they may hold anything allocated so far.  A collection
                // promotes them first (below).
                let stamp = tc.st.long_lived_stamp();
                if stamp != self.gc_stamp {
                    self.gc_stamp = stamp;
                    self.gc_dirty = true;
                }
                // Live bytes: what a collection freed is no longer charged.
                let mut bytes =
                    self.heap_bytes() + tc.st.terms.scratch_live_bytes_since(scratch_start);
                // The budget is on what is live *after* a collection, judged
                // at the regular check points only (so that
                // `RAGDA_REDUCE_GC_STRESS` moves a refusal at most to another
                // collection of the same live heap).  It used to be judged
                // before collecting as well, which charged one interval's
                // garbage as live: `Cubical.Experiments.Combinatorics`
                // allocates 180 MB in 4096 steps of which 16 MB survive, and
                // was refused at a live heap of 16 MB.  Forcing a collection
                // at every check point over the budget instead thrashed: a
                // live heap of 230 MB was copied every 4096 steps (grammars'
                // `Stress.Pipeline`).  So collections keep their own schedule
                // (`gc_next`, twice the last live heap), and the peak between
                // two is bounded by twice the budget plus an interval.  A run
                // that cannot be collected (`gc_off`) is judged on what it
                // holds, which is then all live.
                let regular = self.steps & HEAP_CHECK_MASK == 0;
                let mut collected = false;
                if (bytes > self.gc_next || stress) && !self.gc_off {
                    // A safe point: between two steps, every handle the
                    // machine holds is reachable from `focus`, `ctrl`,
                    // `top` and the heaps.
                    if self.gc_dirty {
                        // What long-lived state acquired during this run is
                        // promoted, as at a reclamation point
                        // (`TCState::truncate_query_scratch` does the same
                        // before it truncates): after that it names no
                        // scratch of this run, and the whole run is
                        // collectable.  Where a promotion cannot run, the
                        // old rule applies: nothing up to here is ever moved.
                        match self.gc_origin {
                            Some(origin) if tc.st.terms.gc_idle() => {
                                tc.st.promote_since_for_gc(&origin);
                                self.gc_stamp = tc.st.long_lived_stamp();
                            }
                            _ => self.gc_floor = Some(tc.st.terms.scratch_mark()),
                        }
                        self.gc_dirty = false;
                    }
                    match self.collect(tc, &mut focus) {
                        Ok(()) => {
                            bytes = self.heap_bytes()
                                + tc.st.terms.scratch_live_bytes_since(scratch_start);
                            self.gc_next = gc::GC_MIN_BYTES.max(bytes.saturating_mul(2));
                            collected = true;
                        }
                        Err(why) => {
                            gc::log_refusal(self.steps, why);
                            self.gc_off = true;
                        }
                    }
                }
                // See [`LiveHeapGuard`]: after a collection the peak before
                // the next one is twice the live heap; uncollectable, it is
                // what is held.
                if regular && (collected || self.gc_off) {
                    let peak = if self.gc_off { bytes } else { bytes.saturating_mul(2) };
                    let over = if collected { self.mem.exceeded_now(bytes, peak) } else { self.mem.exceeded(bytes, peak) };
                    if over {
                        return Err(TCErr::OutOfMemory(Box::new(BudgetErrorData {
                            what: "reduction heap bytes (the process's memory limit)",
                            budget: crate::mem_guard::threshold().unwrap_or(0),
                            call: tc.env.call.clone(),
                        })));
                    }
                }
            }
            // "No unbounded recursion on
            // user-controlled depth" is why the control stack is a heap
            // `Vec` and not the Rust stack -- and, being one, it needs no
            // frame-count limit of its own.  It used to be capped at
            // `TCState::depth_limit` (4096), a number budgeted against the
            // *Rust* stack, and that refused `sum (suc n) acc = sum n (acc +
            // suc n)` at n = 100000, which `agda` accepts: forcing the lazy
            // accumulator nests one `PrimArg` frame per `+`.  The stack's
            // bytes are charged to [`LiveHeapGuard`] (`heap_bytes` counts
            // `ctrl`'s capacity), so a runaway still refuses, on memory,
            // never by overflowing anything.
            focus = match focus {
                Focus::Eval { term, env, base } => self.step_eval(tc, term, env, base)?,
                Focus::Match(m) => self.step_match(tc, m)?,
                Focus::Value { mut val, why, blocker } => {
                // A run of `UpdateThunk` frames is one step: each is the
                // `Some(Frame::UpdateThunk(..))` arm below, which hands the
                // same blocking on to the next frame.
                while let Some(Frame::UpdateThunk(_)) = self.ctrl.last() {
                    let Some(Frame::UpdateThunk(ps)) = self.ctrl.pop() else {
                        unreachable!("the top frame was just seen");
                    };
                    val = self.update_thunks(ps, val, why, &blocker);
                }
                match self.ctrl.pop() {
                    None => {
                        crate::stats::bump(crate::stats::Counter::MachineRuns);
                        crate::stats::add(crate::stats::Counter::MachineSteps, self.steps);
                        if self.steps > 1_000_000 && gc::log_enabled() {
                            eprintln!("[reduce-gc] run done: {} steps", self.steps);
                        }
                        // Every spine was consumed ([`Machine::args`]).
                        if !self.args.is_empty() {
                            return Err(TCErr::NotImplemented(
                                "the reduction machine's argument stack is unbalanced",
                            ));
                        }
                        // The machine's boundary: the one decode that reads
                        // every pointer in its final state.
                        let term = self.decode_val(&mut tc.st.terms, val);
                        if self.decode_failed {
                            return Err(TCErr::NotImplemented(
                                "a cycle in the reduction machine's value heap",
                            ));
                        }
                        return Ok(if blocker.is_always() {
                            Blocked::NotBlocked(why, term)
                        } else {
                            Blocked::Blocked(blocker, term)
                        })
                    }
                    Some(Frame::UpdateThunk(ps)) => {
                        let stored = self.update_thunks(ps, val, why, &blocker);
                        Focus::Value { val: stored, why, blocker }
                    }
                    Some(Frame::Apply { start, end }) => {
                        if self.top() != end {
                            return Err(TCErr::NotImplemented(
                                "the reduction machine's argument stack is unbalanced",
                            ));
                        }
                        if start == end {
                            Focus::Value { val, why, blocker }
                        } else {
                            self.apply_val(tc, val, start)?
                        }
                    }
                    Some(Frame::CaseArg(fr)) => {
                        let CaseArgFrame {
                            st,
                            idx,
                            thunk,
                            end,
                        } = fr;
                        if self.top() != end {
                            return Err(TCErr::NotImplemented(
                                "the reduction machine's argument stack is unbalanced",
                            ));
                        }
                        self.set_whnf(thunk, val);
                        let at = self.sp_ix(idx);
                        self.args[at].reduced = self.mk_red(if blocker.is_always() {
                            Blocked::NotBlocked(why, ())
                        } else {
                            Blocked::Blocked(blocker, ())
                        });
                        // The match resumes in this step, as the next one
                        // would resume it.
                        self.step_match(tc, st)?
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
                        self.set_whnf(thunk, val);
                        spine[idx].reduced = self.mk_red(if blocker.is_always() {
                            Blocked::NotBlocked(why, ())
                        } else {
                            Blocked::Blocked(blocker, ())
                        });
                        self.step_prim(tc, p, f, arity, spine)?
                    }
                    Some(Frame::ListWalk(fr)) => {
                        let term = self.quote_val(&mut tc.st.terms, val);
                        self.list_walk_resume(tc, *fr, term, why, blocker)?
                    }
                    Some(Frame::SucInc(k, c, ci)) => {
                        self.suc_inc_resume(tc, k, c, ci, val, why, blocker)?
                    }
                    Some(Frame::IntSub(fr)) => {
                        let term = self.quote_val(&mut tc.st.terms, val);
                        self.int_sub_resume(tc, *fr, term, why, blocker)?
                    }
                    Some(Frame::IApplyArg(fr)) => {
                        let IApplyArgFrame {
                            head,
                            mut spine,
                            idx,
                            thunk,
                            blocker: acc,
                        } = *fr;
                        self.set_whnf(thunk, val);
                        spine[idx].reduced = self.mk_red(if blocker.is_always() {
                            Blocked::NotBlocked(why, ())
                        } else {
                            Blocked::Blocked(blocker, ())
                        });
                        self.reduce_iapply(tc, head, spine, idx, acc)?
                    }
                    Some(Frame::AddBlocker(b)) => {
                        // `Blocked`'s `<*`: blocked if either side is, on both.
                        let blocker = if blocker.is_always() { b } else { blocker.both(b) };
                        Focus::Value { val, why, blocker }
                    }
                    Some(Frame::IntArg(fr)) => {
                        let term = self.quote_val(&mut tc.st.terms, val);
                        self.int_arg_resume(tc, *fr, term, why, blocker)?
                    }
                }
                }
            };
            if self.decode_failed {
                return Err(TCErr::NotImplemented(
                    "a cycle in the reduction machine's value heap",
                ));
            }
        }
    }

    fn value(&self, term: TermId) -> Focus {
        Focus::Value {
            val: Val::Term(term),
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
        base: u32,
    ) -> TCM<Focus> {
        if self.args.len() < base as usize {
            return Err(TCErr::NotImplemented(
                "the reduction machine's argument stack is unbalanced",
            ));
        }
        match tc.st.terms.view(term) {
            /* ---- a variable: the environment, or the ambient context ---- */
            Term::Var(i, es) => {
                self.spine_of(tc, es, env, base);
                let n = self.env_len(env);
                if i < n {
                    let p = self.env_nth(env, i).expect("i < env_len");
                    self.force(p, base)
                } else {
                    // `Var x es -> reduceIApply done es` (`Reduce.hs:640`).
                    self.reduce_iapply_fast(tc, IApplyHead::Var(i - n), base, 0)
                }
            }

            /* ---- beta ---- */
            Term::Lam(_, b) => {
                if self.sp_len(base) != 0 {
                    // A chain of lambdas applied to as many arguments is
                    // one step: each iteration is this arm for the body,
                    // whose spine is the rest.  Each argument is popped off
                    // the top of the stack as it is bound.
                    let mut body = b;
                    let mut env = env;
                    loop {
                        let Some(p) = self.sp(0).elim.applied() else {
                            // `applyE`'s impossible case: a real
                            // error, never a panic.
                            return Err(TCErr::NotImplemented("projection applied to a lambda"));
                        };
                        self.args.pop();
                        // `NoAbs` means the body does not mention the
                        // binder, so the argument is dropped — which is the
                        // whole reason the flag is worth a bit.
                        env = match body.kind {
                            AbsKind::NoAbs => env,
                            AbsKind::Abs => self.push_env(p, env),
                        };
                        if self.sp_len(base) == 0 {
                            break;
                        }
                        match tc.st.terms.view(body.body) {
                            Term::Lam(_, b2) => body = b2,
                            _ => break,
                        }
                    }
                    Ok(Focus::Eval { term: body.body, env, base })
                } else {
                    // `Fast.hs`'s `Lam` arm: the closure is the value.
                    let v = self.new_val(
                        VHead::Lam(term),
                        env,
                        VSpine::new(),
                        NotBlocked::ReallyNotBlocked,
                        Blocker::always(),
                    );
                    Ok(self.val_focus(v))
                }
            }

            /* ---- iota: a projection applied to a record value ---- */
            Term::Con(c, ci, es) => {
                self.spine_of(tc, es, env, base);
                // `Con c ci es -> flip reduceIApply es $ …` (`Reduce.hs:629`):
                // a path constructor at an endpoint is its boundary.
                self.reduce_iapply_fast(tc, IApplyHead::Con(c, ci), base, 0)
            }

            /* ---- delta ---- */
            Term::Def(f, es) => {
                self.spine_of(tc, es, env, base);
                // `Def f es -> flip reduceIApply es $ unfoldDefinitionE …`
                // (`Reduce.hs:624`): the endpoint rule is tried *before*
                // unfolding.
                self.reduce_iapply_fast(tc, IApplyHead::Def(f), base, 0)
            }

            /* ---- metavariables: the only source of `Blocked` ---- */
            Term::MetaV(m, es) => {
                let own = es.len as usize;
                self.spine_of(tc, es, env, base);
                let all = self.take_spine(base);
                self.meta_head(tc, m, all, own)
            }

            /* ---- inert heads ---- */
            Term::Lit(_) | Term::Pi(..) | Term::Sort(_) | Term::Level(_) | Term::DontCare(_) => {
                if self.sp_len(base) != 0 {
                    return Err(TCErr::NotImplemented(
                        "eliminating a literal, sort, level, function type or DontCare",
                    ));
                }
                // A closed term (a literal, say) is its own substitution
                // instance: skip building the environment's substitution.
                if env == NIL_ENV || tc.st.terms.loose(term) == 0 {
                    return Ok(self.value(term));
                }
                let rho = self.env_substitution(&mut tc.st.terms, env);
                let v = apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, term);
                Ok(self.value(v))
            }
            Term::Dummy(k, es) => {
                self.spine_of(tc, es, env, base);
                let es = self.pop_quoted(&mut tc.st.terms, base);
                let v = match k {
                    DummyKind::DummyNamed(s) => tc.st.terms.dummy(Tier::Scratch, s, &es),
                    DummyKind::DummyBrave(u) => tc.st.terms.dummy_brave(Tier::Scratch, u, &es),
                };
                Ok(self.value(v))
            }
        }
    }

    /// `reduceIApply' red d es` (`Reduce.hs:567`):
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
    /// Scans `spine` from `from`; `acc` is the join of the blockers of the
    /// interval arguments already passed (the `<* r`s).  When nothing fires,
    /// `d` is the head's own reduction: [`Self::con_head`],
    /// [`Self::unfold_def`], [`Self::meta_head`], or the neutral variable.
    ///
    /// # This was missing, and every path endpoint was stuck
    ///
    /// The module header said `reduceIApply` was "carried, decoded and used as
    /// applications".  Nothing fired the endpoint rule, so `p i0` for a
    /// variable `p : x ≡ y` was neutral and never `x`.  That is a pure
    /// over-rejection (a stuck term is equal to less), which is why it hid.
    fn reduce_iapply(
        &mut self,
        tc: &mut Tc<'_>,
        head: IApplyHead,
        spine: Spine,
        from: usize,
        mut acc: Blocker,
    ) -> TCM<Focus> {
        use crate::conversion::cubical::IntervalView as IV;
        let mut idx = from;
        while idx < spine.len() {
            if let SElim::IApply(x, y, r) = spine[idx].elim {
                let Some(rb) = self.red(spine[idx].reduced) else {
                    self.ctrl.push(Frame::IApplyArg(Box::new(IApplyArgFrame {
                        head,
                        spine,
                        idx,
                        thunk: r,
                        blocker: acc,
                    })));
                    return self.force(r, self.top());
                };
                let rv = self.quote(&mut tc.st.terms, r);
                let end = match crate::conversion::cubical::interval_view(tc, rv) {
                    IV::IZero => Some(x),
                    IV::IOne => Some(y),
                    _ => None,
                };
                if let Some(end) = end {
                    // `red (applyE x es)`: the endpoint, applied to the
                    // eliminations *after* this one.  The `<* r`s of the
                    // `IApply`s already passed are dropped, as upstream's
                    // recursion drops them: `red` is not under the `fmap`.
                    let rest: Spine = SmallVec::from_slice(&spine[idx + 1..]);
                    return self.force_owned(end, &rest);
                }
                if let Blocked::Blocked(b, ()) = rb {
                    acc = if acc.is_always() { b } else { acc.both(b) };
                }
            }
            idx += 1;
        }
        // `reduceIApply' _ d [] = d`, under the accumulated `<* r`s.
        if !acc.is_always() {
            self.ctrl.push(Frame::AddBlocker(acc));
        }
        let base = self.push_spine(&spine);
        self.iapply_done(tc, head, base)
    }

    /// [`Machine::reduce_iapply`] of the top spine without an `IApply` from
    /// `from` on, and with nothing accumulated: the head's own reduction at
    /// once.  The common case, kept small enough to inline into its callers.
    #[inline]
    fn reduce_iapply_fast(
        &mut self,
        tc: &mut Tc<'_>,
        head: IApplyHead,
        base: u32,
        from: usize,
    ) -> TCM<Focus> {
        // Slots `from..` of the top spine are `args[base..len - from]`.
        let hi = self.args.len().saturating_sub(from).max(base as usize);
        let any = self.args[base as usize..hi].iter().any(|s| matches!(s.elim, SElim::IApply(..)));
        if any {
            let spine = self.take_spine(base);
            return self.reduce_iapply(tc, head, spine, from, Blocker::always());
        }
        self.iapply_done(tc, head, base)
    }

    /// `reduceIApply' _ d [] = d`: the head's own reduction, of the top
    /// spine based at `base`.
    fn iapply_done(&mut self, tc: &mut Tc<'_>, head: IApplyHead, base: u32) -> TCM<Focus> {
        match head {
            // As for a constructor (`con_head`): no arguments, no node.
            IApplyHead::Var(i) if self.sp_len(base) == 0 => {
                let v = tc.st.terms.var(Tier::Scratch, i, &[]);
                Ok(self.value(v))
            }
            IApplyHead::Var(i) => {
                let es = self.pop_elims(base);
                let v = self.new_val(
                    VHead::Var(i),
                    NIL_ENV,
                    es,
                    NotBlocked::ReallyNotBlocked,
                    Blocker::always(),
                );
                Ok(self.val_focus(v))
            }
            IApplyHead::Def(f) => self.unfold_def(tc, f, base),
            IApplyHead::Con(c, ci) => self.con_head(tc, c, ci, base),
            IApplyHead::Meta(m) => {
                let spine = self.take_spine(base);
                self.meta_value(tc, m, spine)
            }
        }
    }

    /// A `MetaV` head.  `all` is the meta's own eliminations (the first
    /// `own` slots) followed by the ones the machine is applying it to.
    ///
    /// An instantiated meta is `Fast.hs:1093-1096`: the instantiation's
    /// telescope consumes the leading eliminations (`buildEnv (instTel i)`)
    /// and the rest stay on the spine, so the instantiation's own head sees
    /// them as *applied to it* (and `reduceIApply` may fire on them, below).
    ///
    /// An open meta is `blocked x v`, with the endpoint rule tried only on
    /// the eliminations applied to it from outside, never on its own:
    ///
    /// * `maybeFastReduceTerm` (`Reduce.hs:593-597`), the entry of every
    ///   `reduceB'`, returns `blocked x v` for an open `MetaV x es` without
    ///   looking at `es`;
    /// * inside the abstract machine, `MetaV m es -> evalIApplyAM spine ctrl
    ///   $ …` (`Fast.hs:1091`) scans the machine's `spine`, which never
    ///   includes `es` ("avoiding shifting spines for open metas").
    ///
    /// (`Reduce.hs:623`'s `MetaV x es -> reduceIApply … es` is reached only
    /// after `instantiate'` of an instantiated meta: the case above.)
    ///
    /// # Why it matters
    ///
    /// `_p i0` with `_p : a ≡ b` open, reduced eagerly to the endpoint `a`
    /// recorded in its `IApply`, commits to `a` before `_p` is solved.  That
    /// endpoint is the one of the type the application was elaborated at, and
    /// nothing re-checks it against the solution, so the two can disagree:
    /// `Cubical.Foundations.Equiv.Properties.isPropIsHAEquiv` passes
    /// `flipSquareEquiv {a₀₀ = f x}` where the path really starts at
    /// `f (g (f x))`.  Upstream leaves `_a₀₋ i0` blocked, solves
    /// `_a₀₋ := λ i → f (η x i)`, and the application then β-reduces to
    /// `f (g (f x))`; reducing it to `f x` first was a wrong `UnequalTerms`.
    fn meta_head(
        &mut self,
        tc: &mut Tc<'_>,
        m: agda_syntax::common::MetaId,
        mut all: Spine,
        own: usize,
    ) -> TCM<Focus> {
        if let MetaInstantiation::InstV(id) = tc.st.meta(m).instantiation.clone() {
            let (tel_len, body) = {
                let i = tc.st.instantiation(id);
                (i.tel.len(), i.body.get())
            };
            let split = all.len().min(tel_len);
            let rest: Spine = all.drain(split..).collect();
            // `buildEnv (instTel i)` (`Fast.hs:1093-1096`): the body is
            // evaluated under an environment of the argument thunks, so
            // the arguments are shared, not decoded and rebuilt.  Only for
            // a fully applied meta whose body mentions nothing outside its
            // telescope (the environment and `expand_instantiation`'s
            // `wkS` disagree on any other variable).
            let loose = tc.st.terms.loose(body);
            if split == tel_len
                && loose != crate::syntax_internal::arena::LOOSE_UNKNOWN
                && loose as usize <= tel_len
                && all.iter().all(|s| matches!(s.elim, SElim::Apply(..)))
            {
                let mut env = NIL_ENV;
                for s in all.iter() {
                    if let SElim::Apply(_, p) = s.elim {
                        env = self.push_env(p, env);
                    }
                }
                return Ok(self.eval(body, env, rest));
            }
            let es = self.quote_spine(&mut tc.st.terms, &all);
            let v = expand_instantiation(tc, id, &es)?;
            return Ok(self.eval(v, NIL_ENV, rest));
        }
        let from = own.min(all.len());
        let base = self.push_spine(&all);
        self.reduce_iapply_fast(tc, IApplyHead::Meta(m), base, from)
    }

    /// The open-meta value, once `reduceIApply` has had its turn.
    fn meta_value(
        &mut self,
        tc: &mut Tc<'_>,
        m: agda_syntax::common::MetaId,
        all: Spine,
    ) -> TCM<Focus> {
        let es = self.quote_spine(&mut tc.st.terms, &all);
        let v = tc.st.terms.meta_v(Tier::Scratch, m, &es);
        Ok(Focus::Value {
            val: Val::Term(v),
            why: NotBlocked::ReallyNotBlocked,
            blocker: Blocker::UnblockOnMeta(m),
        })
    }

    /// The `Con` head once `reduceIApply` has had its turn, applied to the
    /// top spine based at `base`.
    fn con_head(
        &mut self,
        tc: &mut Tc<'_>,
        c: ConHeadId,
        ci: crate::syntax_internal::ConInfo,
        base: u32,
    ) -> TCM<Focus> {
        if let Some(f) = self.project(tc, c, base)? {
            return Ok(f);
        }
        if self.args[base as usize..].iter().any(|s| matches!(s.elim, SElim::Proj(..))) {
            // A `Con` node's spine holds only applications, so this
            // term cannot even be built.  Upstream's `applyE` reaches
            // `__IMPOSSIBLE__` here; we report, never
            // panic.
            return Err(TCErr::NotImplemented(
                "a projection that is not a field of the constructor it eliminates",
            ));
        }
        // `unfoldDefinitionStep`'s `Constructor` arm (`Reduce.hs:748`): a
        // constructor with rewrite rules is rewritten, `rewrite (NotBlocked
        // ReallyNotBlocked ()) hd rewr es`.
        let cname = tc.st.terms.con_head(c).name;
        if tc.st.has_rewrite_rules() && !tc.st.rewrite_rules(cname).is_empty() && con_may_rewrite(tc, cname) {
            let all = self.take_spine(base);
            let es = self.quote_spine(&mut tc.st.terms, &all);
            match crate::rewriting::rewrite_con(tc, c, &es)? {
                crate::rewriting::Rewrote::Yes(w) => {
                    return Ok(self.eval(w, NIL_ENV, SmallVec::new()));
                }
                crate::rewriting::Rewrote::No { blocker, underapplied } => {
                    let blocked = !blocker.is_always();
                    if blocked || underapplied {
                        // `traverse reduceNat` of a `NoReduction` that
                        // carries a blocker or `Underapplied`.
                        let b = self.push_spine(&all);
                        if self.reduce_nat(tc, c, ci, b).is_some() {
                            return Err(TCErr::NotImplemented(
                                "a rewrite rule on a natural-number constructor that is \
                                 blocked or under-applied",
                            ));
                        }
                        self.args.truncate(b as usize);
                        let why = if underapplied && !blocked {
                            NotBlocked::Underapplied
                        } else {
                            NotBlocked::ReallyNotBlocked
                        };
                        let v = tc.st.terms.con(Tier::Scratch, c, ci, &es);
                        return Ok(Focus::Value { val: Val::Term(v), why, blocker });
                    }
                }
            }
            self.push_spine(&all);
        }
        // `traverse reduceNat v` (`Reduce.hs:630`).
        if let Some(f) = self.reduce_nat(tc, c, ci, base) {
            return f;
        }
        // A constructor value whose arguments are the thunks it was applied
        // to (`Fast.hs`'s `Con` arm).  With no arguments there is nothing to
        // share, and the term is the value (and smaller than a node).
        if self.sp_len(base) == 0 {
            let v = tc.st.terms.con(Tier::Scratch, c, ci, &[]);
            return Ok(self.value(v));
        }
        let es = self.pop_elims(base);
        let v = self.new_val(
            VHead::Con(c, ci),
            NIL_ENV,
            es,
            NotBlocked::ReallyNotBlocked,
            Blocker::always(),
        );
        Ok(self.val_focus(v))
    }

    /// Push a term's stored spine `es` (the handle its view gave), under
    /// `env`, in front of the top spine, i.e. on top of the stack.
    fn spine_of(&mut self, tc: &Tc<'_>, es: crate::syntax_internal::Elims, env: EnvId, base: u32) {
        if es.len == 0 {
            return;
        }
        // The handle names its own tier.
        let terms = &tc.st.terms;
        let tier = if es.start & crate::syntax_internal::SCRATCH_BIT != 0 {
            Tier::Scratch
        } else {
            Tier::Persistent
        };
        let es = terms.elims(tier, es);
        // Built first to last (so the thunks are made in that order), each
        // written to its place in stack order; under a non-empty environment
        // the thunks are `elimsToSpine`'s (`Fast.hs:830`), which do not keep
        // what they cannot use.
        let k = es.len();
        let top = self.args.len();
        self.args.resize(top + k, Slot { elim: SElim::Proj(ProjOrigin::ProjSystem, QNameId(0)), reduced: Red::NONE });
        for (j, e) in es.iter().enumerate() {
            let elim = if env == NIL_ENV {
                match *e {
                    Elim::Apply(i, u) => SElim::Apply(i, self.new_thunk(u, env)),
                    Elim::Proj(o, f) => SElim::Proj(o, f),
                    Elim::IApply(x, y, r) => {
                        let tx = self.new_thunk(x, env);
                        let ty = self.new_thunk(y, env);
                        let tr = self.new_thunk(r, env);
                        SElim::IApply(tx, ty, tr)
                    }
                }
            } else {
                match *e {
                    Elim::Apply(i, u) => SElim::Apply(i, self.closure_thunk(terms, u, env)),
                    Elim::Proj(o, f) => SElim::Proj(o, f),
                    Elim::IApply(x, y, r) => {
                        let tx = self.closure_thunk(terms, x, env);
                        let ty = self.closure_thunk(terms, y, env);
                        let tr = self.closure_thunk(terms, r, env);
                        SElim::IApply(tx, ty, tr)
                    }
                }
            };
            self.args[top + k - 1 - j] = Slot { elim, reduced: Red::NONE };
        }
        if crate::stats::on() {
            let n = self.sp_len(base);
            crate::stats::bump(crate::stats::Counter::SpineBuilt);
            if n > 4 {
                crate::stats::bump(crate::stats::Counter::SpineOver4);
            }
            if n > 6 {
                crate::stats::bump(crate::stats::Counter::SpineOver6);
            }
        }
    }

    /// A thunk for the closure `u` under `env`, as `elimsToSpine` builds it:
    ///
    /// * `trimEnvironment` (`Fast.hs:859`): a closed term gets the empty
    ///   environment.  Upstream reads closedness off the argument's
    ///   precomputed free variables; here it is the node's free-variable
    ///   bound, which is never too small.  A thunk that kept the
    ///   environment would keep every binding in it alive, and through
    ///   them every older environment: a tail-recursive loop such as
    ///   `foo (suc n) t = foo n A` (`Succeed/Issue2159`) then holds one
    ///   environment cell per step.
    /// * `createThunk` (`Fast.hs:613`): a naked bound variable reuses the
    ///   environment's own thunk, "to avoid creating long pointer chains".
    #[inline]
    fn closure_thunk(&mut self, terms: &Terms, u: TermId, env: EnvId) -> ThunkId {
        if terms.loose(u) == crate::syntax_internal::arena::LOOSE_CLOSED {
            return self.new_thunk(u, NIL_ENV);
        }
        // A naked variable, read off the node itself: a deferred node has
        // its own tag, so it is never taken for one.
        let n = terms.raw_node(u.raw());
        if n.tag == crate::syntax_internal::NodeTag::Var && n.len == 0 {
            if let Some(p) = self.env_nth(env, n.a) {
                return p;
            }
        }
        self.new_thunk(u, env)
    }

    /// `Con c vs `applyE` (Proj f : es)`: a record projection redex.
    ///
    /// The constructor's arguments are the record's fields, so the field name
    /// gives the position; the *last* `|fields|` applications are taken,
    /// because a `Con` spine may carry erased parameters in front.
    fn project(&mut self, tc: &mut Tc<'_>, c: ConHeadId, base: u32) -> TCM<Option<Focus>> {
        let n = self.sp_len(base);
        let Some(pos) = (0..n).find(|&i| matches!(self.sp(i).elim, SElim::Proj(..))) else {
            return Ok(None);
        };
        let SElim::Proj(_, field) = self.sp(pos).elim else {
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
        let fld_irr = agda_syntax::common::is_irrelevant(&tc.st.terms.con_head(c).fields[idx].info);
        let applies: SmallVec<[usize; 8]> =
            (0..pos).filter(|&i| self.sp(i).elim.applied().is_some()).collect();
        if applies.len() < nfields {
            return Ok(None);
        }
        let at = applies[applies.len() - nfields + idx];
        let at_elim = self.sp(at).elim;
        let p = at_elim.applied().expect("filtered to applications");
        // The rest, slots `pos + 1..`, is the bottom of the top spine: drop
        // the `pos + 1` slots above it.
        let keep = self.args.len() - (pos + 1);
        // `conApp`'s `project` (`Substitute.hs:159-164`, issue #2170):
        //
        // ```haskell
        // project fld a =
        //   let !v = relToDontCare fld (argToDontCare a) in coerce (applyE (coerce v :: t) es)
        // ```
        //
        // An irrelevant field (by the constructor's own `ArgInfo`, or by the
        // application's) projects to `DontCare v`, and `applyE (DontCare v)
        // es = DontCare (v `applyE` es)`; `whnf` stops at a `DontCare`
        // (`Reduce.hs:642`).  So the value is quoted, not forced: under
        // `--irrelevant-projections` `unsquash (squash true)` must not become
        // `true` (`Fail/Issue543`, a wrong accept without this).
        let arg_irr = match at_elim {
            SElim::Apply(ai, _) => agda_syntax::common::is_irrelevant(tc.st.terms.arg_info(ai)),
            _ => false,
        };
        self.args.truncate(keep);
        if fld_irr || arg_irr {
            let v = self.quote(&mut tc.st.terms, p);
            let es = self.pop_quoted(&mut tc.st.terms, base);
            let v = if es.is_empty() {
                v
            } else {
                apply_elims(&mut tc.st.terms, Tier::Scratch, v, &es)
            };
            // `dontCare` (`Substitute.hs`): no double wrapping.
            let v = match tc.st.terms.view(v) {
                Term::DontCare(_) => v,
                _ => tc.st.terms.dont_care(Tier::Scratch, v),
            };
            return Ok(Some(self.value(v)));
        }
        Ok(Some(self.force(p, base)?))
    }

    /// The focus `term` under `env` applied to the owned `spine`, pushed as
    /// the new top spine: the cold paths' way back onto the stack.
    #[inline]
    fn eval(&mut self, term: TermId, env: EnvId, spine: Spine) -> Focus {
        let base = self.push_spine(&spine);
        Focus::Eval { term, env, base }
    }

    /// Push [`Frame::Apply`] for the top spine, based at `base`, if it is
    /// not empty; it stays where it is.
    #[inline]
    fn push_apply(&mut self, base: u32) {
        let end = self.top();
        if end != base {
            self.ctrl.push(Frame::Apply { start: base, end });
        }
    }

    /// [`Machine::force`] applied to an owned spine.
    fn force_owned(&mut self, p: ThunkId, spine: &[Slot]) -> TCM<Focus> {
        let base = self.push_spine(spine);
        self.force(p, base)
    }

    /// Force a thunk, then apply the top spine, based at `base`, to the
    /// result.
    fn force(&mut self, p: ThunkId, base: u32) -> TCM<Focus> {
        match self.thunks[ti(self.thunk_base, p)].state {
            ThunkState::BlackHole => Err(TCErr::GenericException(
                "reduction loop: a thunk was forced while it was already being forced".into(),
            )),
            ThunkState::Whnf(Val::Term(v)) => Ok(Focus::Eval { term: v, env: NIL_ENV, base }),
            // A value is not evaluated again (`Fast.hs`); applied to more,
            // it is `clApply`d by the `Apply` frame ([`Machine::apply_val`]).
            ThunkState::Whnf(v @ Val::Node(_)) => {
                self.push_apply(base);
                Ok(self.val_focus(v))
            }
            ThunkState::Unevaled => {
                let slot = self.thunks[ti(self.thunk_base, p)];
                self.thunks[ti(self.thunk_base, p)].state = ThunkState::BlackHole;
                // Order matters: the value written back into the thunk must be
                // the thunk's *own* value, so the `Apply` frame goes on first
                // and the update pops before it.
                self.push_apply(base);
                match self.ctrl.last_mut() {
                    Some(Frame::UpdateThunk(ps)) if ps.len() < 4 => ps.push(p),
                    _ => self.ctrl.push(Frame::UpdateThunk(SmallVec::from_buf_and_len(
                        [p, p, p, p],
                        1,
                    ))),
                }
                Ok(Focus::Eval { term: slot.term, env: slot.env, base: self.top() })
            }
        }
    }

    /* -- delta and the case tree --------------------------------------- */

    /// [`def_type_is_prop`] through the run's memo; `memo` is
    /// [`UnfoldMemo::prop`] as read with the rest of the entry.
    fn def_is_prop(&mut self, tc: &mut Tc<'_>, f: QNameId, memo: Option<bool>) -> TCM<bool> {
        if let Some(b) = memo {
            return Ok(b);
        }
        let (b, fin) = def_type_is_prop_final(tc, f)?;
        if fin {
            if let Some(m) = self.unfold_memo.get_mut(&f) {
                m.prop = Some(b);
            }
        }
        Ok(b)
    }

    #[inline(always)]
    fn unfold_def(&mut self, tc: &mut Tc<'_>, f: QNameId, base: u32) -> TCM<Focus> {
        self.unfold_def_go(tc, f, base, true)
    }

    /// [`Machine::unfold_def`] of `f` applied to the top spine, based at
    /// `base`; `try_prim: false` skips the primitive's implementation and
    /// goes straight to the clauses, which is `reducePrimitive`'s
    /// `NoReduction` fallback (`Reduce.hs:787-793`).
    fn unfold_def_go(
        &mut self,
        tc: &mut Tc<'_>,
        f: QNameId,
        base: u32,
        try_prim: bool,
    ) -> TCM<Focus> {
        // One immutable borrow window: decide everything about the definition
        // before touching the arena again.
        // Read without cloning the entry: only the case tree is handed on.
        #[allow(clippy::type_complexity)]
        fn read(m: &UnfoldMemo) -> (Option<(bool, bool, bool)>, Option<agda_syntax::builtin::PrimitiveId>, Option<bool>, Option<Rc<CompiledClauses>>) {
            (m.decision.as_ref().map(|d| (d.0, d.1, d.3)), m.prim, m.prop, m.root.clone())
        }
        let (decision, prim, prop, root) = match self.unfold_memo.get(&f) {
            Some(m) => read(m),
            None => {
                let decision = unfold_decision(tc, f);
                let root = decision
                    .as_ref()
                    .and_then(|d| d.2.and_then(|cc| tc.st.cc_tree(cc)).or_else(|| d.4.clone()));
                let m = UnfoldMemo { decision, prim: self.primitive_of(tc, f), prop: None, root };
                let r = read(&m);
                self.unfold_memo.insert(f, m);
                r
            }
        };
        let Some((unfoldable, rewrite_hidden, no_clauses)) = decision else {
            let es = self.pop_elims(base);
            return self.stuck_def_plain_es(tc, f, es, NotBlocked::ReallyNotBlocked, Blocker::always());
        };
        if !unfoldable {
            if tc.env.flags.confluence_probe() && !tc.env.flags.term_site() {
                crate::confluence::note_declined(tc, f);
            }
            // [`may_rewrite_inaccessible`]: the hidden head's rewrite rules,
            // after `dontUnfold`'s `prp == Right True` (`Reduce.hs:741`).
            if rewrite_hidden
                && !tc.st.rewrite_rules(f).is_empty()
                && !def_type_is_prop(tc, f)?
            {
                let es = self.pop_elims(base);
                return self.stuck_def_es(tc, f, es, NotBlocked::ReallyNotBlocked, Blocker::always());
            }
            let es = self.pop_elims(base);
            return self.stuck_def_plain_es(tc, f, es, NotBlocked::ReallyNotBlocked, Blocker::always());
        }
        // `dontUnfold`'s `prp == Right True`.  Upstream threads `dontUnfold`
        // into `reducePrimitive` too, and skips it only for constructors
        // (which never reach `unfold_def`); a primitive's own implementation
        // is not gated there, so only non-primitives are tested here.
        if prim.is_none() && self.def_is_prop(tc, f, prop)? {
            let es = self.pop_elims(base);
            return self.stuck_def_es(tc, f, es, NotBlocked::ReallyNotBlocked, Blocker::always());
        }
        // `unfoldDefinitionStep`'s `Primitive{ primClauses = [] }` arm: a
        // primitive with no Agda-side clauses reduces through
        // `primFunImplementation`, not through a case tree.  This has to come
        // *before* the case tree, because `bindBuiltinNoDef` gives `Partial`
        // the compiled body `Done 0 [] (Def Partial [])` — a deliberate fixed
        // point that loops forever unless the primitive intercepts it.
        if let Some(p) = prim.filter(|_| try_prim) {
            let spine = self.take_spine(base);
            return self.enter_prim(tc, p, f, spine);
        }
        let Some(root) = root else {
            // `appDefE_`'s `Nothing` arm: a function with clauses and no case
            // tree yet -- the clauses of a definition still being checked
            // (`addClauses` after each, `Rules/Def.hs:292`) -- reduces by
            // matching them one at a time, with match priorities.  See
            // `patterns::r#match::app_def_clauses`.
            let clauses: Option<Box<[crate::syntax_internal::Clause]>> =
                tc.st.def_id(f).and_then(|d| tc.st.definition(d)).and_then(|def| {
                    match &def.the_def {
                        Defn::Function(fd) if !fd.clauses.is_empty() && fd.compiled.is_none() => {
                            Some(fd.clauses.clone())
                        }
                        _ => None,
                    }
                });
            if let Some(cls) = clauses {
                let spine = self.take_spine(base);
                let es = self.quote_spine(&mut tc.st.terms, &spine);
                return match crate::patterns::r#match::app_def_clauses(tc, f, &cls, &es)? {
                    crate::patterns::ClauseReduction::Reduced(w, simpl) => {
                        // `simplify`'s gate: `appDefE''`'s `YesReduction simpl`
                        // (`Reduce.hs:1050`), one step.
                        if matches!(self.top, Some(TopGate { mode: TopMode::Simplify, .. }))
                            && self.ctrl.is_empty()
                        {
                            if let Some(g) = self.top.as_mut() {
                                g.reduct = Some(w);
                                g.simpl = simpl == crate::patterns::Simplification::YesSimplification;
                            }
                            return Ok(self.value(w));
                        }
                        Ok(self.eval(w, NIL_ENV, SmallVec::new()))
                    }
                    crate::patterns::ClauseReduction::Stuck(why, blocker) => {
                        self.stuck_def(tc, f, &spine, why, blocker)
                    }
                };
            }
            // No case tree: an axiom, a data or record type, or a function
            // whose clauses have not been compiled.  `MissingClauses` is the
            // reason the lhs and coverage checkers read, so report it when the
            // function genuinely has none yet.
            let why = if no_clauses {
                NotBlocked::MissingClauses(f)
            } else {
                NotBlocked::ReallyNotBlocked
            };
            // `reduceNormalE`'s `([],[])` arm (`Reduce.hs:812`): a definition
            // with no clauses whose check was postponed (`defBlocked`, set by
            // `rules::def::check_fun_def`) is blocked on itself, so a
            // constraint about it waits for its clauses.
            if no_clauses
                && tc
                    .st
                    .def_id(f)
                    .and_then(|d| tc.st.definition(d))
                    .is_some_and(|d| d.blocked != Blocker::never())
            {
                let es = self.pop_elims(base);
                return self.stuck_def_es(tc, f, es, why, Blocker::UnblockOnDef(f));
            }
            let es = self.pop_elims(base);
            return self.stuck_def_es(tc, f, es, why, Blocker::always());
        };
        // The walk starts in this step, as the next one would start it.
        let m = self.new_match(f, root, base);
        self.step_match(tc, m)
    }

    /// A fresh match of `f`'s case tree `root` against the top spine, based
    /// at `base`, in a box from [`Machine::match_pool`] if there is one.
    fn new_match(&mut self, f: QNameId, root: Rc<CompiledClauses>, base: u32) -> Box<MatchState> {
        match self.match_pool.pop() {
            Some(mut m) => {
                let mut catchalls = std::mem::take(&mut m.catchalls);
                catchalls.clear();
                *m = MatchState {
                    f,
                    root,
                    path: SmallVec::new(),
                    orig: None,
                    base,
                    catchalls,
                    why: NotBlocked::ReallyNotBlocked,
                    blocker: Blocker::always(),
                    simpl: false,
                };
                m
            }
            None => Box::new(MatchState {
                f,
                root,
                path: SmallVec::new(),
                orig: None,
                base,
                catchalls: Vec::new(),
                why: NotBlocked::ReallyNotBlocked,
                blocker: Blocker::always(),
                simpl: false,
            }),
        }
    }

    /// A finished match's box, for [`Machine::new_match`] to reuse.  Its
    /// contents are dropped now (the case tree's `Rc`, the spines) except
    /// the catch-all stack's allocation.
    fn recycle_match(&mut self, mut m: Box<MatchState>) {
        if self.match_pool.len() < MATCH_POOL_DEPTH && m.catchalls.capacity() <= 64 {
            m.catchalls.clear();
            m.orig = None;
            m.path = SmallVec::new();
            self.match_pool.push(m);
        }
    }

    /// The eliminations of the spine `m` began with (`patch`; see
    /// [`MatchState::orig`]), first first.
    fn match_orig_elims(&self, m: &MatchState) -> VSpine {
        match &m.orig {
            Some(o) => Self::rev_elims(&o.0),
            None => Self::rev_elims(&self.args[m.base as usize..]),
        }
    }

    /// `m` is done with its spine: pop it.
    #[inline]
    fn drop_match_spine(&mut self, m: &MatchState) {
        self.args.truncate(m.base as usize);
    }

    /// Save `m`'s spine as its original before its first change of shape
    /// (see [`MatchState::orig`]).
    #[inline]
    fn save_orig(&mut self, m: &mut MatchState) {
        if m.orig.is_none() {
            m.orig = Some(RevSpine(SmallVec::from_slice(&self.args[m.base as usize..])));
        }
    }

    /// A stuck match: `f` applied to its original spine
    /// ([`Machine::stuck_def`]), its spine popped and its box recycled.
    fn stuck_match(
        &mut self,
        tc: &mut Tc<'_>,
        m: Box<MatchState>,
        why: NotBlocked,
        blocker: Blocker,
    ) -> TCM<Focus> {
        let es = self.match_orig_elims(&m);
        self.drop_match_spine(&m);
        let r = self.stuck_def_es(tc, m.f, es, why, blocker);
        self.recycle_match(m);
        r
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
        let p = PrimitiveId::by_id(agda_utils::resolve(pd.name))?;
        // With Agda-side clauses, only the natural-number `BuiltinPrim`s run
        // their implementation first, falling back to the clauses on
        // `NoReduction` (`reducePrimitive`, `Reduce.hs:779`; see
        // `Machine::step_prim_nat`).  Every other primitive with clauses --
        // `LEVELMAX`'s `_⊔_` is the one that matters (see
        // `must_refuse_rather_than_stick`) -- keeps reducing by its clauses
        // alone, as it did before any implementation existed here.
        if !pd.clauses.is_empty() && !crate::primitive::nat::is_row(p) {
            return None;
        }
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
        // `primEraseEquality`'s `1 + size eqTel` depends on `BUILTIN
        // EQUALITY`'s shape, so it is not in the static table.
        let arity = if p == agda_syntax::builtin::PrimitiveId::PrimEraseEquality {
            crate::primitive::erase::arity(tc)?
        } else {
            prim_arity(p)
        };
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
        self.force(thunk, self.top())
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
    ///
    /// Under [`simplify`]'s top gate, and only for the gated primitive itself
    /// (the one firing with an empty control stack), this is
    /// `reducePrimitive`'s `YesReduction simpl v -> yesReduction simpl $ v
    /// `applyE` es2` (`Reduce.hs:794`), and the machine stops there.
    fn prim_return(&mut self, tc: &mut Tc<'_>, v: TermId, arity: u32, spine: Spine) -> TCM<Focus> {
        let rest: Spine = SmallVec::from_slice(&spine[(arity as usize).min(spine.len())..]);
        if matches!(self.top, Some(TopGate { mode: TopMode::Simplify, .. })) && self.ctrl.is_empty() {
            let es = self.quote_spine(&mut tc.st.terms, &rest);
            let Some(w) = gated_apply(tc, v, &es) else {
                return Err(TCErr::NotImplemented(
                    "a primitive's result eliminated by what cannot eliminate it",
                ));
            };
            let simpl = !self.prim_no_simpl;
            if let Some(g) = self.top.as_mut() {
                g.reduct = Some(w);
                g.simpl = simpl;
            }
            return Ok(self.value(w));
        }
        Ok(self.eval(v, NIL_ENV, rest))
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
        match tc.st.terms.view(t) {
            Term::Lit(l) => Some(tc.st.terms.literal(l).into_owned()),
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
        let (why, blocker) = match &self.red(spine[idx].reduced) {
            Some(Blocked::Blocked(b, ())) => (NotBlocked::ReallyNotBlocked, b.clone()),
            Some(Blocked::NotBlocked(w, ())) => (*w, Blocker::always()),
            None => (NotBlocked::ReallyNotBlocked, Blocker::always()),
        };
        self.stuck_def(tc, f, spine, why, blocker)
    }

    /// `reducePrimitive`'s `NoReduction args1'` arm for a primitive without
    /// clauses (`Reduce.hs:787-791`): `blockAll $ map mredToBlocked es1' ++
    /// map notBlocked es2`.  `idxs` are the arguments the implementation
    /// returned as `reduced s`; every other argument is `notReduced`, i.e.
    /// `NotBlocked ReallyNotBlocked`, the unit of the combination.  The
    /// result is blocked on *all* the blockers of those arguments
    /// (`unblockOnBoth`), and not blocked only when none of them is.
    ///
    /// `Blocker::always()` instead reads `prim^unglue (_m Γ)` as neutral, and
    /// conversion then fails where upstream postpones on `_m`.
    fn prim_stuck_all(
        &mut self,
        tc: &mut Tc<'_>,
        f: QNameId,
        spine: &Spine,
        idxs: &[usize],
    ) -> TCM<Focus> {
        let mut acc: Blocked<()> = Blocked::not_blocked(());
        for &idx in idxs {
            if let Some(b) = &self.red(spine[idx].reduced) {
                acc = acc.combine(b.clone(), |(), ()| ());
            }
        }
        let (why, blocker) = match acc {
            Blocked::Blocked(b, ()) => (NotBlocked::ReallyNotBlocked, b),
            Blocked::NotBlocked(w, ()) => (w, Blocker::always()),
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
        base: u32,
    ) -> Option<TCM<Focus>> {
        let name = tc.st.terms.con_head(c).name;
        let (zero, suc) = Self::nat_con_names(tc);
        let n = self.sp_len(base);
        if Some(name) == zero && n == 0 {
            let id = tc.st.terms.intern_literal(Literal::LitNat(0u32.into()));
            let v = tc.st.terms.lit(Tier::Scratch, id);
            return Some(Ok(self.value(v)));
        }
        if Some(name) != suc || n != 1 {
            return None;
        }
        let SElim::Apply(info, thunk) = self.sp(0).elim else {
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
        // Rust stack -- still iterative, and bounded by the live-heap guard.
        self.ctrl.push(Frame::SucInc(1, c, ci));
        // The `suc` spine is consumed: the value is rebuilt by the frame.
        self.args.truncate(base as usize);
        Some(self.force(thunk, base))
    }

    /// The argument of `k` pending `suc`s came back: `inc`, `k` times.
    #[allow(clippy::too_many_arguments)]
    fn suc_inc_resume(
        &mut self,
        tc: &mut Tc<'_>,
        k: u64,
        c: crate::syntax_internal::ConHeadId,
        ci: crate::syntax_internal::ConInfo,
        val: Val,
        why: NotBlocked,
        blocker: Blocker,
    ) -> TCM<Focus> {
        if let Val::Term(term) = val {
            if let Term::Lit(l) = tc.st.terms.view(term) {
                if let Literal::LitNat(n) = tc.st.terms.literal(l).into_owned() {
                    let id = tc.st.terms.intern_literal(Literal::LitNat(n + k));
                    let v = tc.st.terms.lit(Tier::Scratch, id);
                    return Ok(self.value(v));
                }
            }
        }
        // `inc w = Con c ci [Apply (defaultArg w)]`, once per pending `suc`:
        // `NatSucK` (`Fast.hs:1153-1160`) builds it as a value closure over a
        // thunk that is already the value `w`.
        //
        // The result is **not blocked**, whatever blocked `w`.  Upstream's
        // `traverse reduceNat v` maps over the constructor's own `Blocked`,
        // which is `NotBlocked`, and `inc <$!> reduce' a` uses `reduce'`, not
        // `reduceB'`: the argument's blocking is dropped.  Passing `w`'s
        // blocker on made `suc (_m x)` look blocked on `_m`, so `compareAtom`
        // postponed `suc (_m x) = suc (suc x)` on `_m` instead of decomposing
        // it and solving `_m` (`Succeed/ProjectionLike1963`, `Issue408`).
        let _ = (why, blocker);
        let info = tc.st.terms.default_arg_info_id();
        let mut v = val;
        for _ in 0..k {
            let p = self.val_thunk(v);
            v = self.new_val(
                VHead::Con(c, ci),
                NIL_ENV,
                smallvec::smallvec![SElim::Apply(info, p)],
                NotBlocked::ReallyNotBlocked,
                Blocker::always(),
            );
        }
        Ok(self.val_focus(v))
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
            match tc.st.terms.view(t) {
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
        let Term::Con(ch, _, es) = tc.st.terms.view(cell) else {
            return self.stuck_def(tc, fr.f, &fr.spine, why, blocker);
        };
        let name = tc.st.terms.con_head(ch).name;
        let nil = Self::builtin_con_name(tc, BuiltinId::BuiltinNil);
        let cons = Self::builtin_con_name(tc, BuiltinId::BuiltinCons);
        if Some(name) == nil && es.is_empty() {
            // `YesReduction … []`, then `redReturn =<< fromC (T.pack xs)`.
            let s = std::mem::take(&mut fr.acc);
            let v = crate::primitive::scalar::encode(tc, crate::primitive::scalar::Out::Text(s))?;
            return self.prim_return(tc, v, fr.arity, fr.spine);
        }
        if Some(name) == cons {
            let spine: Vec<crate::syntax_internal::Elim> =
                tc.st.terms.elims(Tier::of(cell.raw()), es).to_vec();
            if let Some(args) = crate::conversion::all_apply_elims(&spine) {
                if let [(_, x), (_, xs)] = args[..] {
                    fr.pending_tail = Some(xs);
                    self.ctrl.push(Frame::ListWalk(Box::new(fr)));
                    return Ok(self.eval(x, NIL_ENV, Spine::new()));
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
        let Term::Con(ch, _, es) = tc.st.terms.view(v) else {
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
        Ok(self.eval(u, NIL_ENV, Spine::new()))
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
        let n = match tc.st.terms.view(term) {
            Term::Lit(l) => match &*tc.st.terms.literal(l) {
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
        self.prim_return(tc, v, fr.arity, fr.spine)
    }

    /// `Con c ci [Apply u]` with `c` the builtin `pos` (`false`) or `negsuc`
    /// (`true`): the pattern of `FromTerm Integer`.  `None` for anything else,
    /// including a spine that is not exactly one `Apply`.
    #[allow(clippy::type_complexity)]
    fn int_view(
        tc: &mut Tc<'_>,
        v: TermId,
    ) -> Option<(bool, crate::syntax_internal::ConHeadId, crate::syntax_internal::ConInfo, ArgInfoId, TermId)>
    {
        use agda_syntax::builtin::BuiltinId;
        let Term::Con(ch, ci, es) = tc.st.terms.view(v) else {
            return None;
        };
        let name = tc.st.terms.con_head(ch).name;
        let negative = if Some(name) == Self::builtin_con_name(tc, BuiltinId::BuiltinIntegerPos) {
            false
        } else if Some(name) == Self::builtin_con_name(tc, BuiltinId::BuiltinIntegerNegSuc) {
            true
        } else {
            return None;
        };
        let elims: Vec<crate::syntax_internal::Elim> =
            tc.st.terms.elims(Tier::of(v.raw()), es).to_vec();
        let [crate::syntax_internal::Elim::Apply(info, u)] = elims[..] else {
            return None;
        };
        Some((negative, ch, ci, info, u))
    }

    /// The `u` of a scalar row's `pos u` / `negsuc u` came back to a
    /// [`Frame::IntArg`].  A `LitNat` is `toNat`'s success: rebuild the
    /// constructor around it — upstream's `arg $ Con c ci [Apply u']` — store
    /// that as the slot's whnf, and re-enter the row, which now decodes the
    /// slot without suspending.  Anything else is `NoReduction`, blocked on
    /// whatever `u` was blocked on.
    fn int_arg_resume(
        &mut self,
        tc: &mut Tc<'_>,
        fr: IntArgFrame,
        term: TermId,
        why: NotBlocked,
        blocker: Blocker,
    ) -> TCM<Focus> {
        let IntArgFrame {
            p,
            f,
            arity,
            spine,
            idx,
            con,
            con_info,
            arg_info,
        } = fr;
        let is_nat = matches!(
            tc.st.terms.view(term),
            Term::Lit(l) if matches!(&*tc.st.terms.literal(l), Literal::LitNat(_))
        );
        if !is_nat {
            return self.stuck_def(tc, f, &spine, why, blocker);
        }
        let rebuilt = tc.st.terms.con(
            Tier::Scratch,
            con,
            con_info,
            &[crate::syntax_internal::Elim::Apply(arg_info, term)],
        );
        let Some(thunk) = spine[idx].elim.applied() else {
            return crate::monad::base::impossible();
        };
        self.set_whnf(thunk, Val::Term(rebuilt));
        self.step_prim(tc, p, f, arity, spine)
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
        let c = match tc.st.terms.view(term) {
            Term::Lit(l) => match &*tc.st.terms.literal(l) {
                Literal::LitChar(c) => char::from_u32(*c),
                _ => None,
            },
            _ => None,
        };
        // An element that does not decode is `redBind (toA x) (\x' -> pure $
        // notReduced $ arg $ Con c ci [ignoreReduced x', xs])`
        // (`Primitive.hs:403`): the list argument is `notReduced`, so
        // `reducePrimitive`'s `mredToBlocked` makes the whole application
        // *not blocked* -- the element's blocker is dropped.  Conversion then
        // compares `primStringFromList (_c ∷ cs)` with `primStringFromList
        // (' ' ∷ cs)` structurally and solves `_c := ' '`; carrying the
        // blocker postponed it for good (stdlib `Text.Pretty.Core`,
        // `String.length-replicate l`).  A cell that is not a constructor
        // keeps its blocker (`NoReduction (reduced b)`, `:411`).
        let Some(c) = c else {
            let _ = (why, blocker);
            return self.stuck_def(
                tc,
                fr.f,
                &fr.spine,
                NotBlocked::ReallyNotBlocked,
                Blocker::always(),
            );
        };
        fr.acc.push(c);
        self.ctrl.push(Frame::ListWalk(Box::new(fr)));
        Ok(self.eval(tail, NIL_ENV, Spine::new()))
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
        use crate::primitive::scalar::ArgKind;
        let kind = crate::primitive::scalar::arg_kind(p);
        let mut args: SmallVec<[Literal; 2]> = SmallVec::new();
        for idx in 0..arity as usize {
            if !self.prim_reduced(&spine, idx) {
                return self.prim_force(p, f, arity, spine, idx);
            }
            match kind {
                ArgKind::Lit => {
                    let Some(l) = self.prim_literal(tc, &spine, idx) else {
                        return self.prim_stuck_on(tc, f, &spine, idx);
                    };
                    args.push(l);
                }
                // `FromTerm Integer` (`Primitive.hs:307`):
                //
                // ```haskell
                // b <- reduceB' v
                // case unArg (ignoreBlocking b) of
                //   Con c ci [Apply u]
                //     | c == pos    -> redBind (toNat u) ... (\ n -> redReturn $ fromIntegral n)
                //     | c == negsuc -> redBind (toNat u) ... (\ n -> redReturn $ fromIntegral $ -n - 1)
                //   _ -> return $ NoReduction (reduced b)
                // ```
                //
                // `toNat u` reduces `u`; that is `Frame::IntArg`, which writes
                // the reduced `pos (lit n)` back into the slot's thunk and
                // re-enters here, so the second visit reads it off directly.
                ArgKind::Integer => {
                    let v = self.prim_arg(tc, &spine, idx);
                    let Some((negative, con, con_info, arg_info, u)) = Self::int_view(tc, v) else {
                        return self.prim_stuck_on(tc, f, &spine, idx);
                    };
                    let n = match tc.st.terms.view(u) {
                        Term::Lit(l) => match &*tc.st.terms.literal(l) {
                            Literal::LitNat(n) => Some(n.clone()),
                            _ => None,
                        },
                        _ => None,
                    };
                    match n {
                        Some(n) => {
                            args.push(Literal::LitNat(if negative { -n - 1u32 } else { n }))
                        }
                        None => {
                            self.ctrl.push(Frame::IntArg(Box::new(IntArgFrame {
                                p,
                                f,
                                arity,
                                spine,
                                idx,
                                con,
                                con_info,
                                arg_info,
                            })));
                            return Ok(self.eval(u, NIL_ENV, Spine::new()));
                        }
                    }
                }
            }
        }
        let out = if crate::primitive::reflection::is_row(p) {
            crate::primitive::reflection::apply(p, &args).map_err(TCErr::NotImplemented)?
        } else {
            crate::primitive::scalar::apply(p, &args)
        };
        match out {
            Some(out) => {
                let v = crate::primitive::scalar::encode(tc, out)?;
                self.prim_return(tc, v, arity, spine)
            }
            // `fromLiteral`'s `Nothing`: a literal of the wrong variant, which
            // a well-typed term cannot produce.  Stuck, not an error.
            None => self.prim_stuck_on(tc, f, &spine, 0),
        }
    }

    /// `reducePrimitive` (`Reduce.hs:779`) for the natural-number
    /// `BuiltinPrim`s ([`crate::primitive::nat`]).
    ///
    /// `mkPrimFunN`'s `redBind (toA v)` chain: reduce the arguments left to
    /// right, each through a [`Frame::PrimArg`], and read a `LitNat` off each
    /// (`FromTerm Nat` is `fromLiteral`).  The first that is not one is
    /// `NoReduction`, and then -- `primClauses` being non-empty -- the
    /// definition reduces by its clauses, with the arguments reduced so far
    /// left reduced in the spine (`reduceNormalE v0 f (es1' ++ ...)`).
    fn step_prim_nat(
        &mut self,
        tc: &mut Tc<'_>,
        p: agda_syntax::builtin::PrimitiveId,
        f: QNameId,
        arity: u32,
        spine: Spine,
    ) -> TCM<Focus> {
        let mut args: SmallVec<[BigInt; 4]> = SmallVec::new();
        for idx in 0..arity as usize {
            if !self.prim_reduced(&spine, idx) {
                return self.prim_force(p, f, arity, spine, idx);
            }
            match self.prim_literal(tc, &spine, idx) {
                Some(Literal::LitNat(n)) => args.push(n),
                _ => return self.prim_no_reduction(tc, f, spine, idx),
            }
        }
        match crate::primitive::nat::apply(p, &args) {
            Some(out) => {
                let v = crate::primitive::scalar::encode(tc, out)?;
                self.prim_return(tc, v, arity, spine)
            }
            None => crate::monad::base::impossible(),
        }
    }

    /// `reducePrimitive`'s `NoReduction args1'` arm: with clauses, reduce by
    /// them (`reduceNormalE`); without, stuck on the argument that refused.
    fn prim_no_reduction(
        &mut self,
        tc: &mut Tc<'_>,
        f: QNameId,
        spine: Spine,
        idx: usize,
    ) -> TCM<Focus> {
        let has_clauses = tc
            .st
            .def_id(f)
            .and_then(|d| tc.st.definition(d))
            .is_some_and(|def| matches!(&def.the_def, Defn::Primitive(pd) if !pd.clauses.is_empty()));
        if has_clauses {
            let base = self.push_spine(&spine);
            self.unfold_def_go(tc, f, base, false)
        } else {
            self.prim_stuck_on(tc, f, &spine, idx)
        }
    }

    /// `primFunImplementation`, for the primitives this port computes.
    ///
    /// Re-entrant: every `reduceB'` upstream does becomes a
    /// [`Frame::PrimArg`] and a return here with the slot's `reduced` flag
    /// set, so the function is a small state machine over "which arguments
    /// have I already forced".  That is what keeps the recursion off the Rust
    /// stack.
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
        if crate::primitive::scalar::is_scalar_row(p) || crate::primitive::reflection::is_row(p) {
            return self.step_prim_scalar(tc, p, f, arity, spine);
        }
        if crate::primitive::nat::is_row(p) {
            return self.step_prim_nat(tc, p, f, arity, spine);
        }
        // The `mkPrimInjective` rows (`Primitive.hs:474`):
        //
        //     reduce' eq >>= \case
        //       Con{} -> redReturn $ refl t
        //       _     -> return $ NoReduction $ map notReduced ts
        //
        // `t` is the first argument, unreduced; the equation is the last.
        if crate::primitive::injective::is_row(p) {
            let last = arity as usize - 1;
            if !self.prim_reduced(&spine, last) {
                return self.prim_force(p, f, arity, spine, last);
            }
            let blocker = match &self.red(spine[last].reduced) {
                Some(Blocked::NotBlocked(..)) => {
                    let e = self.prim_arg(tc, &spine, last);
                    if matches!(tc.st.terms.view(e), Term::Con(..)) {
                        let t = self.prim_arg_unreduced(tc, &spine, 0);
                        let r = crate::primitive::erase::refl_of(tc, t)?;
                        return self.prim_return(tc, r, arity, spine);
                    }
                    Blocker::always()
                }
                Some(Blocked::Blocked(b, ())) => b.clone(),
                None => Blocker::always(),
            };
            return self.stuck_def(tc, f, &spine, NotBlocked::ReallyNotBlocked, blocker);
        }

        match p {
            // `mkPrimFun1 T.pack` over `FromTerm [Char]`: reduce the list,
            // then walk it in `Frame::ListWalk`.
            P::PrimStringFromList => {
                if !self.prim_reduced(&spine, 0) {
                    return self.prim_force(p, f, arity, spine, 0);
                }
                let cell = self.prim_arg(tc, &spine, 0);
                let (why, blocker) = match &self.red(spine[0].reduced) {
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
                let (why, blocker) = match &self.red(spine[0].reduced) {
                    Some(Blocked::Blocked(b, ())) => (NotBlocked::ReallyNotBlocked, b.clone()),
                    Some(Blocked::NotBlocked(w, ())) => (*w, Blocker::always()),
                    None => (NotBlocked::ReallyNotBlocked, Blocker::always()),
                };
                self.int_decode(tc, f, arity, spine, v, why, blocker)
            }
            // `primRewriteNoMatch` (`Primitive.hs:689`): `redReturn x` when
            // `RewriteNoMatchReductions` is allowed, `NoReduction` (nothing
            // forced) otherwise.
            P::PrimRewriteNoMatch => {
                if tc
                    .env
                    .allowed_reductions
                    .contains(crate::monad::base::AllowedReductions::REWRITE_NO_MATCH)
                {
                    let x = self.prim_arg_unreduced(tc, &spine, 2);
                    self.prim_return(tc, x, arity, spine)
                } else {
                    self.stuck_def(tc, f, &spine, NotBlocked::ReallyNotBlocked, Blocker::always())
                }
            }
            // `primEraseEquality` (`Primitive.hs:570`):
            //
            //     let (u, v) = fromMaybe __IMPOSSIBLE__ $ last2 =<< initMaybe ts
            //     (u', v') <- normalise' (u, v)
            //     if u' == v' then redReturn $ refl u else
            //       return $ NoReduction $ map notReduced ts
            //
            // The proof argument (the last) is never looked at; see
            // `primitive::erase`'s header for why that is the sound reading.
            P::PrimEraseEquality => {
                let n = arity as usize;
                if n < 3 {
                    return crate::monad::base::impossible();
                }
                let u = self.prim_arg_unreduced(tc, &spine, n - 3);
                let v = self.prim_arg_unreduced(tc, &spine, n - 2);
                let u1 = crate::primitive::erase::nested_normalise(tc, u)?;
                let v1 = crate::primitive::erase::nested_normalise(tc, v)?;
                if crate::conversion::syn_eq::syntactic_equal(tc, u1, v1)? {
                    let r = crate::primitive::erase::refl_of(tc, u)?;
                    self.prim_return(tc, r, arity, spine)
                } else {
                    self.stuck_def(tc, f, &spine, NotBlocked::ReallyNotBlocked, Blocker::always())
                }
            }
            // `primPartial'` / `primPartialP'`: arity 0, `redReturn v` for a
            // fixed `v`.
            P::PrimPartial => {
                let v = crate::primitive::cubical::partial_value(tc)?;
                self.prim_return(tc, v, 0, spine)
            }
            P::PrimPartialP => {
                let v = crate::primitive::cubical::partial_p_value(tc)?;
                self.prim_return(tc, v, 0, spine)
            }
            // `primLockUniv'`: arity 0, `redReturn $ Sort LockUniv`
            // (`Primitive.hs:687`).
            P::PrimLockUniv => {
                let s = tc
                    .st
                    .terms
                    .nullary_sort(Tier::Scratch, crate::syntax_internal::NodeTag::LockUniv);
                let v = tc.st.terms.sort_term(Tier::Scratch, s);
                self.prim_return(tc, v, 0, spine)
            }

            // `primINeg'`: De Morgan.
            // `genPrimForce` (`Primitive.hs:614`): `[a, b, s, t, u, f]`,
            // `u <- reduceB' u`, and fire only when `u` is a non-neutral whnf
            // (see `primitive::force`).  `primForce` returns `f u` (the
            // reduced `u`, as `ignoreBlocking u`), `primForceLemma` `refl`.
            P::PrimForce | P::PrimForceLemma => {
                if !self.prim_reduced(&spine, 4) {
                    return self.prim_force(p, f, arity, spine, 4);
                }
                let (fires, blocker) = match &self.red(spine[4].reduced) {
                    Some(Blocked::Blocked(b, ())) => (false, b.clone()),
                    Some(Blocked::NotBlocked(..)) => {
                        let u = self.prim_arg(tc, &spine, 4);
                        let fires = match tc.st.terms.view(u) {
                            Term::Lit(..)
                            | Term::Con(..)
                            | Term::Lam(..)
                            | Term::Pi(..)
                            | Term::Sort(..)
                            | Term::Level(..)
                            | Term::DontCare(..) => true,
                            Term::Def(q, _) => matches!(
                                tc.st.def_id(q).and_then(|d| tc.st.definition(d)).map(|d| &d.the_def),
                                Some(Defn::Datatype(..) | Defn::Record(..))
                            ),
                            // `Var{} -> False`; `MetaV`/`Dummy` are
                            // `__IMPOSSIBLE__` upstream for a `NotBlocked`
                            // term: stuck is the safe reading.
                            _ => false,
                        };
                        (fires, Blocker::always())
                    }
                    None => (false, Blocker::always()),
                };
                if !fires {
                    return self.stuck_def(tc, f, &spine, NotBlocked::ReallyNotBlocked, blocker);
                }
                let r = if p == P::PrimForce {
                    let u = self.prim_arg(tc, &spine, 4);
                    let (info, _) = self.prim_arg_full(tc, &spine, 4);
                    let fun = self.prim_arg_unreduced(tc, &spine, 5);
                    crate::substitute::apply_elims(
                        &mut tc.st.terms,
                        Tier::Scratch,
                        fun,
                        &[Elim::Apply(info, u)],
                    )
                } else {
                    crate::primitive::force::refl(tc)?
                };
                self.prim_return(tc, r, arity, spine)
            }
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
                        // `OTerm t -> return $ NoReduction [reduced sx]`
                        // (`Primitive/Cubical/Base.hs:114`).
                        self.prim_stuck_all(tc, f, &spine, &[0])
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
                        self.prim_return(tc, t, arity, spine)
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
                    return self.prim_return(tc, t, arity, spine);
                }
                if is_unit(&ix) {
                    let y = self.prim_arg_unreduced(tc, &spine, 1);
                    return self.prim_return(tc, y, arity, spine);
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
                    return self.prim_return(tc, t, arity, spine);
                }
                if is_unit(&iy) {
                    return self.prim_return(tc, x, arity, spine);
                }
                // `NoReduction [reduced sx, reduced sy]`
                // (`Primitive/Cubical/Base.hs:142`).
                self.prim_stuck_all(tc, f, &spine, &[0, 1])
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
                        self.prim_return(tc, u, arity, spine)
                    }
                    IV::IZero => {
                        let v = self.prim_arg_unreduced(tc, &spine, 5);
                        self.prim_return(tc, v, arity, spine)
                    }
                    _ => {
                        if !self.prim_reduced(&spine, 2) {
                            return self.prim_force(p, f, arity, spine, 2);
                        }
                        let j = self.prim_arg(tc, &spine, 2);
                        match crate::conversion::cubical::interval_view(tc, j) {
                            IV::IOne => {
                                let v = self.prim_arg_unreduced(tc, &spine, 5);
                                self.prim_return(tc, v, arity, spine)
                            }
                            IV::IZero => {
                                let u = self.prim_arg_unreduced(tc, &spine, 4);
                                self.prim_return(tc, u, arity, spine)
                            }
                            // `NoReduction [notReduced l, reduced si, reduced
                            // sj, …]` (`Primitive/Cubical.hs:83`).
                            _ => self.prim_stuck_all(tc, f, &spine, &[1, 2]),
                        }
                    }
                }
            }

            // `primTransHComp` (`Primitive/Cubical.hs:414`).  The `IOne` case
            // is answered here; every other case dispatches on the head of
            // the family and is `crate::primitive::cubical::kan`, which also
            // says which of those cases refuse and why.
            //
            // ```haskell
            // (l,bA,phi,u,u0) <- case (cmd,ts) of
            //   (DoTransp, [l, bA, phi, u0])   -> (IsFam l, IsFam bA, phi, Nothing, u0)
            //   (DoHComp,  [l, bA, phi, u, u0]) -> (IsNot l, IsNot bA, phi, Just u, u0)
            // sphi <- reduceB' phi
            // case intervalView (ignoreBlocking sphi) of
            //   IOne -> redReturn =<< case cmd of
            //     -- "If we're composing, then we definitely had a partial
            //     -- element to extend.  But now it's just a total element, so
            //     -- we can just.. return it:"
            //     DoHComp  -> u <@> clP builtinIOne <..> clP builtinItIsOne
            //     -- "Otherwise we're in the constant part of the line to
            //     -- transport over, so we must return the argument unchanged."
            //     DoTransp -> pure $ unArg u0
            //   _ -> … sbA <- reduceB' bA … case famThing t of …
            // ```
            P::PrimTrans | P::PrimHComp => {
                // `phi` is argument 2 under both arities (`[l, bA, phi, u0]`
                // and `[l, bA, phi, u, u0]`).
                if !self.prim_reduced(&spine, 2) {
                    return self.prim_force(p, f, arity, spine, 2);
                }
                let phi = self.prim_arg(tc, &spine, 2);
                if matches!(crate::conversion::cubical::interval_view(tc, phi), IV::IOne) {
                    if p == P::PrimTrans {
                        let u0 = self.prim_arg_unreduced(tc, &spine, 3);
                        return self.prim_return(tc, u0, arity, spine);
                    }
                    let u = self.prim_arg_unreduced(tc, &spine, 3);
                    let v = apply_one_is_one(tc, u, true)?;
                    return self.prim_return(tc, v, arity, spine);
                }
                // Every other case dispatches on the family: `sbA <- reduceB'
                // bA`, then `crate::primitive::cubical::kan::trans_hcomp`.
                if !self.prim_reduced(&spine, 1) {
                    return self.prim_force(p, f, arity, spine, 1);
                }
                use crate::primitive::cubical::kan;
                let blk = |r: Option<Blocked<()>>| match &r {
                    Some(b) => b.clone(),
                    None => Blocked::not_blocked(()),
                };
                let ba = self.prim_arg(tc, &spine, 1);
                let l = self.prim_arg_unreduced(tc, &spine, 0);
                let (cmd, u, u0) = if p == P::PrimTrans {
                    (kan::Cmd::Transp, None, self.prim_arg_unreduced(tc, &spine, 3))
                } else {
                    (
                        kan::Cmd::HComp,
                        Some(self.prim_arg_unreduced(tc, &spine, 3)),
                        self.prim_arg_unreduced(tc, &spine, 4),
                    )
                };
                let args = kan::KanArgs {
                    cmd,
                    l,
                    ba,
                    ba_blk: blk(self.red(spine[1].reduced)),
                    phi,
                    phi_blk: blk(self.red(spine[2].reduced)),
                    u,
                    u0,
                    nelims: spine.len() - arity as usize,
                    next_proj: match spine.get(arity as usize).map(|s| s.elim) {
                        Some(SElim::Proj(_, q)) => Some(q),
                        _ => None,
                    },
                };
                match kan::trans_hcomp(tc, &args)? {
                    kan::KanOutcome::Yes(v) => self.prim_return(tc, v, arity, spine),
                    // The projection after the arguments is already applied.
                    kan::KanOutcome::YesProj(v) => self.prim_return(tc, v, arity + 1, spine),
                    kan::KanOutcome::No { blocked, overrides } => {
                        let mut spine = spine;
                        for (idx, t) in overrides {
                            let SElim::Apply(info, _) = spine[idx].elim else {
                                return crate::monad::base::impossible();
                            };
                            let th = self.value_thunk(t);
                            spine[idx].elim = SElim::Apply(info, th);
                        }
                        let (why, blocker) = match blocked {
                            Blocked::Blocked(b, ()) => (NotBlocked::ReallyNotBlocked, b),
                            Blocked::NotBlocked(w, ()) => (w, Blocker::always()),
                        };
                        self.stuck_def(tc, f, &spine, why, blocker)
                    }
                }
            }

            // ```haskell
            // case vphi of
            //   -- "Though we short-circuit evaluation for the rule
            //   --    comp A i1 (λ _ .1=1 → u) u ==> u
            //   --  rather than going through the motions of hcomp and transp."
            //   IOne -> redReturn (unArg u `apply` [argN io, argN one])
            //   _    -> redReturnNoSimpl =<< mkComp …
            // ```
            //
            // `mkComp` is `crate::primitive::cubical::kan::mk_comp`.
            //
            // Note `argN` and not `<..>`: upstream applies `primComp`'s system
            // to `itIsOne` **relevantly** here, where `primHComp`'s `IOne` case
            // uses `<..>`.  Transcribed as written, per site.
            P::PrimComp => {
                if !self.prim_reduced(&spine, 2) {
                    return self.prim_force(p, f, arity, spine, 2);
                }
                let phi = self.prim_arg(tc, &spine, 2);
                if !matches!(crate::conversion::cubical::interval_view(tc, phi), IV::IOne) {
                    // `redReturnNoSimpl =<< mkComp …`.  Upstream opens the
                    // *unreduced* `phi`; the machine has already written the
                    // whnf back into the slot, so the term built here holds
                    // the reduced one -- convertible, and only the shape of
                    // the `hcomp` it builds differs.
                    let l = self.prim_arg_unreduced(tc, &spine, 0);
                    let c = self.prim_arg_unreduced(tc, &spine, 1);
                    let u = self.prim_arg_unreduced(tc, &spine, 3);
                    let a0 = self.prim_arg_unreduced(tc, &spine, 4);
                    let v = crate::primitive::cubical::kan::prim_comp(tc, l, c, phi, u, a0)?;
                    // `redReturnNoSimpl`: only `simplify`'s gate reads this,
                    // and only for the outermost primitive (empty control
                    // stack), not a `primComp` met while forcing its
                    // arguments.
                    if self.ctrl.is_empty() {
                        self.prim_no_simpl = true;
                    }
                    return self.prim_return(tc, v, arity, spine);
                }
                let u = self.prim_arg_unreduced(tc, &spine, 3);
                let v = apply_one_is_one(tc, u, false)?;
                self.prim_return(tc, v, arity, spine)
            }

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
                    return self.prim_return(tc, v, arity, spine);
                }
                if !self.prim_reduced(&spine, 4) {
                    return self.prim_force(p, f, arity, spine, 4);
                }
                let x = self.prim_arg(tc, &spine, 4);
                let sub_in = crate::monad::builtin::get_builtin_name(
                    tc.st,
                    agda_syntax::builtin::BuiltinId::BuiltinSubIn,
                );
                if let Term::Def(q, _) = tc.st.terms.view(x) {
                    // `Def q [_,_,_, Apply t]`: exactly four eliminations, the
                    // last an `Apply`.  Upstream's pattern is positional, so a
                    // `subIn` that is not saturated does **not** match and the
                    // primitive stays stuck.
                    let es: Vec<Elim> = tc.st.terms.spine(x).to_vec();
                    if Some(q) == sub_in && es.len() == 4 {
                        if let Some(t) = es[3].is_apply() {
                            return self.prim_return(tc, t, arity, spine);
                        }
                    }
                }
                // `NoReduction $ map notReduced [a,bA] ++ [reduced sphi,
                // notReduced u, reduced sx]`, which `reducePrimitive` turns
                // into `blockAll (map mredToBlocked …)` (`Reduce.hs:791`):
                // the result is *blocked* on whatever `φ` and `x` are blocked
                // on (`unblockOnBoth`).  `primSubOut (_m …)` is stuck on the
                // meta, not neutral; reading it as neutral made conversion
                // fail where upstream postpones (1lab `1Lab.Univalence`
                // `unglue-is-equiv`: `outS (_x Γ) =?= unglue … (par 1=1 .fst)`).
                let mut blocker = Blocker::always();
                for idx in [2usize, 4] {
                    if let Some(Blocked::Blocked(b, ())) = &self.red(spine[idx].reduced) {
                        blocker =
                            if blocker.is_always() { b.clone() } else { blocker.both(b.clone()) };
                    }
                }
                self.stuck_def(tc, f, &spine, NotBlocked::ReallyNotBlocked, blocker)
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
                    return self.prim_return(tc, v, arity, spine);
                }
                // `[reduced sphi]` among `notReduced`s
                // (`Primitive/Cubical/Glue.hs:301`).
                self.prim_stuck_all(tc, f, &spine, &[3])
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
                    return self.prim_return(tc, v, arity, spine);
                }
                // `Primitive/Cubical/Glue.hs:329`.
                self.prim_stuck_all(tc, f, &spine, &[3])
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
            // Three of the four are here.  Cases 2 and 3 defer to
            // `doGlueKanOp`, which builds its answer out of `primHComp` and
            // `primTransp`; those compute only their `φ = i1` face in this
            // port, so the term `doGlueKanOp` returned would be stuck on the
            // face it was supposed to decide.  **Those two refuse.**
            //
            // Both refusals are unreachable today, and that is a derivation
            // rather than a hope: to *see* a `Def primTransp …` in `b`, the
            // machine must first reduce `b` to whnf, and `primTransp` at
            // `φ ≠ i1` raises `NotImplemented` from its own arm before it can
            // return a stuck `Def`.  They are written because they are the two
            // cases, and they go live the moment a Kan operation can go stuck.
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
                    return self.prim_return(tc, v, arity, spine);
                }
                if !self.prim_reduced(&spine, 6) {
                    return self.prim_force(p, f, arity, spine, 6);
                }
                let b = self.prim_arg(tc, &spine, 6);
                if let Term::Def(q, _) = tc.st.terms.view(b) {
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
                                return self.prim_return(tc, vs[7], arity, spine);
                            }
                        }
                    }
                    // Cases 2 and 3.  The guard is upstream's: a *saturated*
                    // `transp`/`hcomp`, and then its type family must reduce to
                    // a `Glue`.  Checking the family would mean reducing it,
                    // and reducing it is what this arm cannot finish, so the
                    // refusal is taken on the head alone — which over-refuses
                    // relative to upstream's `fallback` for a `transp` at a
                    // *non*-`Glue` family, and never under-refuses.
                    if (Some(q) == name(P::PrimTrans) && es.len() == 4)
                        || (Some(q) == name(P::PrimHComp) && es.len() == 5)
                    {
                        if let Some(v) = crate::primitive::cubical::kan_glue::unglue_kan(tc, false, b)? {
                            return self.prim_return(tc, v, arity, spine);
                        }
                    }
                }
                // `NoReduction $ map notReduced [la,lb,bA] ++ [reduced sphi] ++
                // map notReduced [bT,e] ++ [reduced sb]`
                // (`Primitive/Cubical/Glue.hs:410`): blocked on what `φ` and `b`
                // are blocked on.  (The `fallback sbA` of cases 2 and 3,
                // `Glue.hs:371`, also blocks on the inner family; `unglue_kan`
                // answering `None` does not say what that was blocked on, so
                // that case is less blocked than upstream: an over-reject.)
                self.prim_stuck_all(tc, f, &spine, &[3, 6])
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
                    return self.prim_return(tc, v, arity, spine);
                }
                // `Primitive/Cubical/HCompU.hs:228`.
                self.prim_stuck_all(tc, f, &spine, &[1])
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
            // Three of four, exactly as `prim^unglue`.
            //
            // Note what the `IOne` equation does **not** do: it builds a
            // `primTransp` term and returns it, it does not evaluate one.  No
            // face is decided here.  If that transport then needs a face this
            // port has not got, `primTransp`'s own arm refuses — which is where
            // the obligation belongs.
            //
            // Unreachable today for the same reason `Prim_glueU`'s arm above
            // is, and kept for the same reason.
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
                    return self.prim_return(tc, v, arity, spine);
                }
                if !self.prim_reduced(&spine, 4) {
                    return self.prim_force(p, f, arity, spine, 4);
                }
                let b = self.prim_arg(tc, &spine, 4);
                if let Term::Def(q, _) = tc.st.terms.view(b) {
                    let es: Vec<Elim> = tc.st.terms.spine(b).to_vec();
                    let name = |n| crate::monad::builtin::get_primitive_name(tc.st, n);
                    // `Just [_,_,_,_,_, a] <- allApplyElims es`; see the same
                    // case in `Prim_unglue` on why it is every elimination and
                    // not only the last.
                    if Some(q) == name(P::Prim_glueU) {
                        if let Some(vs) = all_apply_elims(&es) {
                            if vs.len() == 6 {
                                return self.prim_return(tc, vs[5], arity, spine);
                            }
                        }
                    }
                    if (Some(q) == name(P::PrimTrans) && es.len() == 4)
                        || (Some(q) == name(P::PrimHComp) && es.len() == 5)
                    {
                        if let Some(v) = crate::primitive::cubical::kan_glue::unglue_kan(tc, true, b)? {
                            return self.prim_return(tc, v, arity, spine);
                        }
                    }
                }
                // `Primitive/Cubical/HCompU.hs:301` (and `:275`, as for
                // `prim^unglue`).
                self.prim_stuck_all(tc, f, &spine, &[1, 4])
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
                let Term::Lam(_, body) = tc.st.terms.view(phi) else {
                    // `_ -> return (NoReduction [reduced sphi])`
                    // (`Primitive/Cubical.hs:793`).
                    return self.prim_stuck_all(tc, f, &spine, &[0]);
                };
                match body.kind {
                    // `NoAbs _ t -> redReturn t`: the family is constant, so
                    // `∀ i. φ` is `φ`.
                    AbsKind::NoAbs => self.prim_return(tc, body.body, arity, spine),
                    AbsKind::Abs => match face_forall(tc, body.body)? {
                        Some(v) => self.prim_return(tc, v, arity, spine),
                        // `Primitive/Cubical.hs:791`.
                        None => self.prim_stuck_all(tc, f, &spine, &[0]),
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

    /// A `Def` application that no clause reduces, given to `f`'s rewrite
    /// rules first: upstream's `rewrite` at every `NoReduction` of
    /// `reduceNormalE`/`appDefE'` (`Reduce.hs:812-1051`) and of a primitive
    /// with rules (`Reduce.hs:787`).  A definition that may not be unfolded
    /// at all goes to [`Machine::stuck_def_plain`] instead, as upstream's
    /// `noReduction` arms skip `rewrite`.  The outermost step of a
    /// termination-checker probe does not rewrite either:
    /// `tryReduceNonRecursiveClause` passes no rules to `appDefE_`
    /// (`TermCheck.hs:1134`).
    fn stuck_def_es(
        &mut self,
        tc: &mut Tc<'_>,
        f: QNameId,
        elims: VSpine,
        why: NotBlocked,
        blocker: Blocker,
    ) -> TCM<Focus> {
        let termination_top = matches!(
            self.top,
            Some(TopGate { mode: TopMode::Termination { .. }, .. })
        ) && self.ctrl.is_empty();
        if termination_top || tc.st.rewrite_rules(f).is_empty() {
            return self.stuck_def_plain_es(tc, f, elims, why, blocker);
        }
        let es = self.quote_elims(&mut tc.st.terms, &elims);
        match crate::rewriting::rewrite(tc, f, &es)? {
            crate::rewriting::Rewrote::Yes(w) => {
                // `YesReduction YesSimplification`.
                if matches!(self.top, Some(TopGate { mode: TopMode::Simplify, .. }))
                    && self.ctrl.is_empty()
                {
                    if let Some(g) = self.top.as_mut() {
                        g.reduct = Some(w);
                        g.simpl = true;
                    }
                    return Ok(self.value(w));
                }
                Ok(self.eval(w, NIL_ENV, SmallVec::new()))
            }
            crate::rewriting::Rewrote::No { blocker: b2, underapplied } => {
                // `block `mappend` Blocked m ()` and `… NotBlocked
                // Underapplied ()` (`Rewriting.hs:557-562`).
                let (why, blocker) = if !b2.is_always() {
                    let b = if blocker.is_always() { b2 } else { Blocker::any([blocker, b2]) };
                    (why, b)
                } else if underapplied && blocker.is_always() {
                    (why.join(NotBlocked::Underapplied), blocker)
                } else {
                    (why, blocker)
                };
                let v = self.new_val(VHead::Def(f), NIL_ENV, elims, why, blocker.clone());
                Ok(Focus::Value { val: v, why, blocker })
            }
        }
    }

    /// [`Machine::stuck_def_es`] of an owned spine.
    fn stuck_def(
        &mut self,
        tc: &mut Tc<'_>,
        f: QNameId,
        spine: &Spine,
        why: NotBlocked,
        blocker: Blocker,
    ) -> TCM<Focus> {
        self.stuck_def_es(tc, f, Self::spine_elims(spine), why, blocker)
    }

    /// [`Machine::stuck_def_es`] without rewriting.
    fn stuck_def_plain_es(
        &mut self,
        tc: &mut Tc<'_>,
        f: QNameId,
        elims: VSpine,
        why: NotBlocked,
        blocker: Blocker,
    ) -> TCM<Focus> {
        let _ = tc;
        // `Fast.hs`'s stuck match: a value closure `Def f []` over the
        // spine's own thunks.
        let v = self.new_val(VHead::Def(f), NIL_ENV, elims, why, blocker.clone());
        Ok(Focus::Value { val: v, why, blocker })
    }

    /// `match'`: the case-tree walk, as far as it goes without suspending.
    /// A walk that only descends (a split, a catch-all, a backtrack) is one
    /// machine step: each iteration is [`Machine::step_match_one`], whose
    /// `Focus::Match` the loop would hand straight back.  The walk is finite
    /// (every iteration descends or pops a catch-all), so no safe point is
    /// skipped for long.
    fn step_match(&mut self, tc: &mut Tc<'_>, mut m: Box<MatchState>) -> TCM<Focus> {
        loop {
            match self.step_match_one(tc, m)? {
                Focus::Match(next) => m = next,
                other => return Ok(other),
            }
        }
    }

    /// One node of the case-tree walk.
    fn step_match_one(&mut self, tc: &mut Tc<'_>, m: Box<MatchState>) -> TCM<Focus> {
        // Borrow the node through a second handle on the tree rather than
        // cloning it: `m` is moved below, and a clone of a `Case` node is a
        // deep copy of every branch under it, on every step of every match
        // (it was the hottest thing in `Succeed/Issue2159`).
        let root = Rc::clone(&m.root);
        let node = match resolve(&root, &m.path) {
            Some(n) => n,
            None => return self.backtrack(tc, m),
        };
        if let CompiledClauses::Done(d) = node {
            if tc.st.display.as_deref().is_some_and(|s| s.copattern_watch == Some(false)) {
                // See `DisplaySites::copattern_watch`.
                // Since `recordExpressionsToCopatterns` is ported
                // (`compiled_clause::record_expressions_to_copatterns`), a
                // leaf it would have translated survives only where this port
                // did not run it: `revisitRecordPatternTranslation`
                // (`Rules/Decl.hs:330`, a record whose eta was inferred after
                // the function was compiled) is not ported.  An `INLINE`
                // function is never translated, upstream either.
                let inline = tc
                    .st
                    .def_id(m.f)
                    .and_then(|i| tc.st.definition(i))
                    .is_some_and(|def| match &def.the_def {
                        Defn::Function(fd) => fd.flags.has(FunctionFlags::INLINE),
                        _ => false,
                    });
                let hit = !inline
                    && crate::compiled_clause::record_expression_fields(tc, d.body).is_some();
                // Projected right away, the copatterns would fire too
                // (`test/interaction/Issue2700`'s `_ .point`).
                let projected = d.bound_vars.len() < self.sp_len(m.base)
                    && matches!(self.sp(d.bound_vars.len()).elim, SElim::Proj(..));
                let alias = tc.st.display.as_deref().is_some_and(|s| s.aliases.contains(&m.f));
                if hit && !projected && !alias {
                    if let Some(s) = tc.st.display.as_deref_mut() {
                        s.copattern_watch = Some(true);
                    }
                }
            }
        }
        match node {
            CompiledClauses::Fail(_) => {
                let why = m.why.join(NotBlocked::AbsurdMatch);
                let blocker = m.blocker.clone();
                self.stuck_match(tc, m, why, blocker)
            }
            CompiledClauses::Done(d) if self.ctrl.is_empty() && self.top.is_some() => {
                self.finish_top_done(tc, &m, d)
            }
            CompiledClauses::Done(d) => {
                let r = self.finish_done(tc, &m, d);
                self.recycle_match(m);
                r
            }
            CompiledClauses::Case(arg, bs) => {
                let n = arg.thing as usize;
                if n >= self.sp_len(m.base) {
                    let why = m.why.join(NotBlocked::Underapplied);
                    let blocker = m.blocker.clone();
                    return self.stuck_match(tc, m, why, blocker);
                }
                // Splitting on an eta-record constructor does **not** reduce the
                // scrutinee (`CompiledClause/Match.hs:100-113`):
                //
                // ```haskell
                // Case (Arg _ n) Branches{etaBranch = Just (c, cc), catchallBranch = ca} ->
                //   case splitAt' n es of
                //     (es0, MaybeRed _ e@(Apply (Arg _ v0)) : es1) ->
                //         let projs = map'' (\(Arg ai f) -> MaybeRed NotReduced $ Apply $ Arg ai $
                //                             relToDontCare ai $ v0 `applyE` [Proj ProjSystem f]) fs
                // ```
                //
                // and `Reduce/Fast.hs:1367-1392` (`FEta`): "A record pattern
                // match.  This does not block evaluation (since that would
                // violate eta equality), so in this case we replace the
                // argument with its projections in the spine and keep
                // matching."  This arm used to force the argument first, like
                // any other split.  The value is the same but the *term* is
                // not: `h (x , y) = P y` at `h (mk b)` gave `P (f b)` (the
                // field of `mk b`'s weak head normal form) where upstream
                // gives `P (mk b .snd)`.  What the conversion checker meets
                // unreduced decides which pairs have equal heads, so under
                // `--lossy-unification` the forced form took first-order
                // shortcuts upstream never sees and solved metas agda leaves
                // open (`scripts/lossy-oracle.sh`'s `EtaLazy`, a wrong
                // accept; ccl's `Displayed.Presheaf.Representable`).
                let slot = self.sp(n);
                if let (Some(eta), SElim::Apply(_, thunk)) = (bs.eta_branch.as_ref(), slot.elim) {
                    if slot.reduced.is_none() && self.eta_scrutinee_ok(tc, thunk) {
                        let (c, arity) = (eta.0, eta.1.arity as usize);
                        let args = self.eta_expand_unreduced(tc, c, thunk);
                        let mut m = m;
                        self.push_catchall(&mut m, &bs);
                        self.splice(&mut m, n, &args, arity);
                        m.path.push(PathStep::Eta);
                        return Ok(Focus::Match(m));
                    }
                }
                match slot.elim {
                    SElim::Proj(_, p) => self.split_proj(tc, m, n, &bs, p),
                    SElim::Apply(_, thunk) | SElim::IApply(_, _, thunk) => {
                        if slot.reduced.is_none() {
                            // Already a value node: what suspending would
                            // do in two steps (`force` hands the node back
                            // with its own blocking, the `CaseArg` frame
                            // writes the same value into the thunk again and
                            // tags the slot), done here.
                            if let ThunkState::Whnf(Val::Node(nid)) =
                                self.thunks[ti(self.thunk_base, thunk)].state
                            {
                                let nd = self.node(nid);
                                let b = if nd.blocker.is_always() {
                                    Blocked::NotBlocked(nd.why, ())
                                } else {
                                    Blocked::Blocked(nd.blocker.clone(), ())
                                };
                                let at = self.sp_ix(n);
                                self.args[at].reduced = self.mk_red(b);
                                return self.split_value(tc, m, n, &bs, thunk);
                            }
                            // Suspend.  This is the frame that keeps
                            // `f (f (f ...))` off the Rust stack.  The
                            // match's spine stays on the stack, under the
                            // scrutinee's evaluation.
                            let end = self.top();
                            let fr = CaseArgFrame {
                                st: m,
                                idx: n,
                                thunk,
                                end,
                            };
                            self.ctrl.push(Frame::CaseArg(fr));
                            return self.force(thunk, end);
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
        mut m: Box<MatchState>,
        n: usize,
        bs: &Case<CompiledClauses>,
        p: QNameId,
    ) -> TCM<Focus> {
        // `unfoldCorecursionE (Proj o p) = notBlocked . Proj o <$>
        // getOriginalProjection p` (`Reduce.hs:681`, reached from
        // `CompiledClause/Match.hs:127`): the case tree is keyed by `projOrig`.
        let p = crate::monad::signature::get_original_projection(tc, p);
        // `NotBlocked _ (Proj _ p) -> performedSimplification $ …`
        // (`CompiledClause/Match.hs:194`), whether or not a branch matches.
        m.simpl = true;
        if let Ok(at) = bs.con_branches.binary_search_by_key(&p, |(k, _)| *k) {
            self.push_catchall(&mut m, bs);
            self.remove_slot(&mut m, n);
            m.path.push(PathStep::Con(at as u32));
            return Ok(Focus::Match(m));
        }
        self.take_catchall_or_backtrack(tc, m, bs)
    }

    /// Remove slot `n` of `m`'s spine, the original kept first.
    #[inline]
    fn remove_slot(&mut self, m: &mut MatchState, n: usize) {
        self.save_orig(m);
        let at = self.sp_ix(n);
        self.args.remove(at);
    }

    /// Is `v` an application of the generated `transpX-D` of the datatype
    /// whose constructors `bs` splits on?  See the call in
    /// [`Machine::split_value`].
    fn stuck_on_missing_transp_ix(
        &self,
        tc: &Tc<'_>,
        bs: &Case<CompiledClauses>,
        v: TermId,
    ) -> bool {
        let Term::Def(q, _) = tc.st.terms.term(v) else {
            return false;
        };
        let Some((c, _)) = bs.con_branches.first() else {
            return false;
        };
        let def_of = |n: QNameId| tc.st.def_id(n).and_then(|i| tc.st.definition(i));
        let Some(Defn::Constructor(cd)) = def_of(*c).map(|d| &d.the_def) else {
            return false;
        };
        matches!(
            def_of(cd.data_name).map(|d| &d.the_def),
            Some(Defn::Datatype(dt)) if dt.transp_ix == Some(q)
        )
    }

    fn split_value(
        &mut self,
        tc: &mut Tc<'_>,
        mut m: Box<MatchState>,
        n: usize,
        bs: &Case<CompiledClauses>,
        thunk: ThunkId,
    ) -> TCM<Focus> {
        let arg_blocked = self.red(self.sp(n).reduced);
        // A value node is taken apart without decoding: its arguments are
        // the thunks it was built from (`Fast.hs`'s `CaseK` on a `Con`
        // value), so what was forced in them stays forced.
        if let ThunkState::Whnf(Val::Node(nid)) = self.thunks[ti(self.thunk_base, thunk)].state {
            let head = self.node(nid).head;
            if let Some(eta) = bs.eta_branch.clone() {
                // `eta_expand`'s head test: a function is declined.
                if !matches!(head, VHead::Lam(_)) {
                    let args = self.eta_expand_unreduced(tc, eta.0, thunk);
                    self.push_catchall(&mut m, bs);
                    self.splice(&mut m, n, &args, eta.1.arity as usize);
                    m.path.push(PathStep::Eta);
                    return Ok(Focus::Match(m));
                }
            }
            match head {
                VHead::Con(c, _) => {
                    // As the `Term::Con` arm below.
                    m.simpl = true;
                    let cname = tc.st.terms.con_head(c).name;
                    if let Ok(at) = bs.con_branches.binary_search_by_key(&cname, |(k, _)| *k) {
                        let arity = bs.con_branches[at].1.arity as usize;
                        self.push_catchall(&mut m, bs);
                        self.splice_node(&mut m, n, nid, arity);
                        m.path.push(PathStep::Con(at as u32));
                        return Ok(Focus::Match(m));
                    }
                    return self.take_catchall_or_backtrack(tc, m, bs);
                }
                // As the `DefP` arm below.
                VHead::Def(q)
                    if !matches!(arg_blocked, Some(Blocked::Blocked(..)))
                        && bs.con_branches.binary_search_by_key(&q, |(k, _)| *k).is_ok()
                        && self.node(nid).spine.iter().all(|e| matches!(e, SElim::Apply(..))) =>
                {
                    let Ok(at) = bs.con_branches.binary_search_by_key(&q, |(k, _)| *k) else {
                        return crate::monad::base::impossible();
                    };
                    let arity = bs.con_branches[at].1.arity as usize;
                    if self.node(nid).spine.len() != arity {
                        return Err(TCErr::NotImplemented(
                            "a DefP branch whose definition is not applied to exactly its pattern arity",
                        ));
                    }
                    m.simpl = true;
                    self.push_catchall(&mut m, bs);
                    self.splice_node(&mut m, n, nid, arity);
                    m.path.push(PathStep::Con(at as u32));
                    return Ok(Focus::Match(m));
                }
                _ => {}
            }
        }
        let v = match self.thunks[ti(self.thunk_base, thunk)].state {
            ThunkState::Whnf(Val::Term(v)) => v,
            _ => self.quote(&mut tc.st.terms, thunk),
        };

        // An eta-record branch matches anything: expand and take it.  The
        // invariant recorded on `Case::eta_branch` is that it excludes
        // constructor and literal branches, so this test comes first.
        if let Some(eta) = bs.eta_branch.clone() {
            let (c, wa) = (eta.0, eta.1);
            if let Some(args) = self.eta_expand(tc, c, v) {
                self.push_catchall(&mut m, bs);
                self.splice(&mut m, n, &args, wa.arity as usize);
                m.path.push(PathStep::Eta);
                return Ok(Focus::Match(m));
            }
        }

        match tc.st.terms.view(v) {
            Term::Con(c, _, _) => {
                // `b | Just (Con c ci vs) <- isCon b -> performedSimplification
                // $ …` (`CompiledClause/Match.hs:190`): blocked or not, branch
                // or catch-all.
                m.simpl = true;
                let cname = tc.st.terms.con_head(c).name;
                if let Ok(at) = bs.con_branches.binary_search_by_key(&cname, |(k, _)| *k) {
                    let arity = bs.con_branches[at].1.arity as usize;
                    let stored: SmallVec<[Elim; 6]> = smallvec::SmallVec::from_slice(tc.st.terms.spine(v));
                    let args = self.slots_of(&stored, NIL_ENV);
                    self.push_catchall(&mut m, bs);
                    self.splice(&mut m, n, &args, arity);
                    m.path.push(PathStep::Con(at as u32));
                    return Ok(Focus::Match(m));
                }
                self.take_catchall_or_backtrack(tc, m, bs)
            }
            Term::Lit(l) => {
                // `NotBlocked _ (Apply (Arg info v@(Lit l))) ->
                // performedSimplification $ …` (`CompiledClause/Match.hs:179`).
                m.simpl = true;
                if let Ok(at) = bs.lit_branches.binary_search_by_key(&l, |(k, _)| *k) {
                    // `match' $ litFrame l $ cFrame $ catchallFrame stack`:
                    // the literal branch first, then the constructor form's
                    // branch, then the catch-all.  The constructor form used to
                    // be skipped once a literal branch existed, so when the
                    // literal branch failed deeper the catch-all won over an
                    // earlier `suc n` clause: `g 1 false = true; g (suc n) b =
                    // false; g n b = true` made `g 1 true` `true` (a wrong
                    // accept; agda says `false`).
                    self.push_catchall(&mut m, bs);
                    if let Some(alt) = self.nat_con_frame(tc, &m, n, bs, l)? {
                        m.catchalls.push(alt);
                    }
                    self.remove_slot(&mut m, n);
                    m.path.push(PathStep::Lit(at as u32));
                    return Ok(Focus::Match(m));
                }
                if self.split_nat_literal(tc, &mut m, n, bs, l)? {
                    return Ok(Focus::Match(m));
                }
                self.take_catchall_or_backtrack(tc, m, bs)
            }
            // `NotBlocked _ (Apply (Arg info v@(Def q vs))) | Just{} <- Map.lookup
            // q (conBranches bs) -> match' $ conFrame' q (Def q) vs $
            // catchallFrame stack` (`CompiledClause/Match.hs:186`): a
            // generated `DefP` clause (an `hcomp` at a HIT or an indexed
            // family) matches the definition applied, its arguments spliced in
            // as a constructor's are.
            Term::Def(q, _)
                if !matches!(arg_blocked, Some(Blocked::Blocked(..)))
                    && bs.con_branches.binary_search_by_key(&q, |(k, _)| *k).is_ok()
                    && tc
                        .st
                        .terms
                        .spine(v)
                        .iter()
                        .all(|e| matches!(e, Elim::Apply(..))) =>
            {
                let Ok(at) = bs.con_branches.binary_search_by_key(&q, |(k, _)| *k) else {
                    return crate::monad::base::impossible();
                };
                let arity = bs.con_branches[at].1.arity as usize;
                let stored: SmallVec<[Elim; 6]> = smallvec::SmallVec::from_slice(tc.st.terms.spine(v));
                if stored.len() != arity {
                    return Err(TCErr::NotImplemented(
                        "a DefP branch whose definition is not applied to exactly its pattern arity",
                    ));
                }
                let args = self.slots_of(&stored, NIL_ENV);
                // `… | Just{} <- Map.lookup q (conBranches bs) ->
                // performedSimplification $ …` (`CompiledClause/Match.hs:186`).
                m.simpl = true;
                self.push_catchall(&mut m, bs);
                self.splice(&mut m, n, &args, arity);
                m.path.push(PathStep::Con(at as u32));
                Ok(Focus::Match(m))
            }
            _ => {
                // Neutral or blocked.  `fallThrough` says a non-canonical
                // scrutinee may still take the catch-all.
                if bs.fall_through == Some(true) && bs.catchall_branch.is_some() {
                    return self.take_catchall_or_backtrack(tc, m, bs);
                }
                // Stuck on a `transpX-D` value of the datatype being split.
                // Upstream's coverage checker adds clauses for exactly these
                // (`createMissingIndexedClauses`, `Coverage/Cubical.hs:107`,
                // `:363`, `:632`, whenever the unifier built the index
                // equivalence); this port builds none (`coverage::split`'s
                // `compute_neighbourhoods`), so where upstream may reduce,
                // this is stuck.  It is not the neutral that `StuckOn` claims:
                // report the clause set as incomplete, `MissingClauses`,
                // which the occurs check's `anyRigid` and `isNeutral` read as
                // "not rigid" (`Occurs.hs` `rigidVarsNotContainedIn`), so no
                // argument upstream keeps is pruned on its strength.
                if !matches!(arg_blocked, Some(Blocked::Blocked(..)))
                    && self.stuck_on_missing_transp_ix(tc, bs, v)
                {
                    let why = m.why.join(NotBlocked::MissingClauses(m.f));
                    let blocker = m.blocker.clone();
                    return self.stuck_match(tc, m, why, blocker);
                }
                let slot = self.sp(n);
                let elim = self.quote_slot(&mut tc.st.terms, &slot);
                let (why, blocker) = match arg_blocked {
                    // A bare instantiated-`MetaV` head is the only thing
                    // that becomes `Blocked` from plain reduction.
                    Some(Blocked::Blocked(b, ())) => (m.why, m.blocker.clone().both(b)),
                    Some(Blocked::NotBlocked(w, ())) => {
                        (m.why.join(w).stuck_on(elim), m.blocker.clone())
                    }
                    None => (m.why.stuck_on(elim), m.blocker.clone()),
                };
                self.stuck_match(tc, m, why, blocker)
            }
        }
    }

    /// The literal/constructor duality for naturals.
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
    ) -> TCM<bool> {
        // As `nat_con_frame` followed by taking its state, but in place:
        // the catch-all snapshot is the spine before the split either way.
        let Some((at, pred)) = self.nat_con_split(tc, bs, l)? else {
            return Ok(false);
        };
        self.push_catchall(m, bs);
        match pred {
            None => {
                self.remove_slot(m, n);
            }
            Some(p) => {
                let info = tc.st.terms.default_arg_info_id();
                self.save_orig(m);
                let at = self.sp_ix(n);
                self.args[at] = Slot { elim: SElim::Apply(info, p), reduced: Red::PLAIN };
            }
        }
        m.path.push(PathStep::Con(at as u32));
        Ok(true)
    }

    /// The constructor branch a natural-number literal `l` takes
    /// (`constructorForm`), if the case has one: its index, and for `suc`
    /// the thunk of the predecessor literal (`None` for `zero`).
    fn nat_con_split(
        &mut self,
        tc: &mut Tc<'_>,
        bs: &Case<CompiledClauses>,
        l: crate::syntax_internal::LitId,
    ) -> TCM<Option<(usize, Option<ThunkId>)>> {
        let Some((zero, suc)) = tc.st.reduce_cache_mut().nat_constructors() else {
            return Ok(None);
        };
        // An immediate natural ([`Terms::intern_literal`]) without a
        // `BigInt`: its predecessor is the immediate one below it, which is
        // the id `intern_literal` gives `k - 1`.
        let imm = crate::syntax_internal::LIT_IMM_BIT;
        let small = (l.0 & imm != 0).then_some(l.0 & !imm);
        let big = match small {
            Some(_) => None,
            None => match tc.st.terms.literal(l).into_owned() {
                Literal::LitNat(k) => Some(k),
                _ => return Ok(None),
            },
        };
        let is_zero = match (&small, &big) {
            (Some(k), _) => *k == 0,
            (None, Some(k)) => *k == BigInt::from(0u32),
            (None, None) => return Ok(None),
        };
        let want = if is_zero { zero } else { suc };
        let Ok(at) = bs.con_branches.binary_search_by_key(&want, |(k, _)| *k) else {
            return Ok(None);
        };
        if is_zero {
            return Ok(Some((at, None)));
        }
        let lid = match (small, big) {
            (Some(k), _) => crate::syntax_internal::LitId(imm | (k - 1)),
            (None, Some(k)) => tc.st.terms.intern_literal(Literal::LitNat(k - BigInt::from(1u32))),
            (None, None) => return Ok(None),
        };
        let t = tc.st.terms.lit(Tier::Scratch, lid);
        Ok(Some((at, Some(self.value_thunk(t)))))
    }

    /// `cFrame` of the literal case (`CompiledClause/Match.hs:179-184`): the
    /// constructor form of a natural-number literal (`constructorForm`), as
    /// the match state its constructor branch would continue with, if the
    /// case has a branch for it.
    fn nat_con_frame(
        &mut self,
        tc: &mut Tc<'_>,
        m: &MatchState,
        n: usize,
        bs: &Case<CompiledClauses>,
        l: crate::syntax_internal::LitId,
    ) -> TCM<Option<CatchAll>> {
        let Some((at, pred)) = self.nat_con_split(tc, bs, l)? else {
            return Ok(None);
        };
        // Only the spine and the path of the state are read: copying the
        // whole state (its `orig` and every pending catch-all) would be waste.
        // The copy is in stack order: slot `n` is at `len - 1 - n`.
        let mut spine = RevSpine(SmallVec::from_slice(&self.args[m.base as usize..]));
        let at_n = spine.0.len() - 1 - n;
        match pred {
            None => {
                spine.0.remove(at_n);
            }
            Some(p) => {
                let info = tc.st.terms.default_arg_info_id();
                spine.0[at_n] = Slot { elim: SElim::Apply(info, p), reduced: Red::PLAIN };
            }
        }
        let mut path = m.path.clone();
        path.push(PathStep::Con(at as u32));
        Ok(Some(CatchAll { path, spine }))
    }

    /// Replace slot `n` of `m`'s spine by the last `arity` of `args` (first
    /// first), the original kept first.
    ///
    /// The case tree's arity is authoritative: a `Con` spine may carry erased
    /// data parameters in front of the constructor's own arguments.
    fn splice(&mut self, m: &mut MatchState, n: usize, args: &Spine, arity: usize) {
        self.save_orig(m);
        let start = args.len().saturating_sub(arity);
        let at = self.sp_ix(n);
        let k = args.len() - start;
        self.open_gap(at, k);
        for (j, s) in args[start..].iter().enumerate() {
            self.args[at + k - 1 - j] = *s;
        }
    }

    /// [`Machine::splice`] with the arguments of value node `nid`, as
    /// unreduced slots, without building them as a spine first.
    fn splice_node(&mut self, m: &mut MatchState, n: usize, nid: ValId, arity: usize) {
        self.save_orig(m);
        let at = self.sp_ix(n);
        let vi = nid.0.wrapping_sub(self.val_base) as usize;
        let len = self.vals[vi].spine.len();
        let start = len.saturating_sub(arity);
        let k = len - start;
        self.open_gap(at, k);
        let args = &self.vals[vi].spine;
        for (j, &elim) in args[start..].iter().enumerate() {
            self.args[at + k - 1 - j] = Slot { elim, reduced: Red::NONE };
        }
    }

    /// Make the one slot at stack index `at` a gap of `k` slots, `at..at +
    /// k`, the slots above it moved up (their contents unchanged); the gap's
    /// contents are for the caller to write.
    #[inline]
    fn open_gap(&mut self, at: usize, k: usize) {
        match k {
            0 => {
                self.args.remove(at);
            }
            1 => {}
            _ => {
                let old = self.args.len();
                self.args.resize(
                    old + k - 1,
                    Slot { elim: SElim::Proj(ProjOrigin::ProjSystem, QNameId(0)), reduced: Red::NONE },
                );
                self.args.copy_within(at + 1..old, at + k);
            }
        }
    }

    fn push_catchall(&mut self, m: &mut MatchState, bs: &Case<CompiledClauses>) {
        if bs.catchall_branch.is_some() {
            let mut path = m.path.clone();
            path.push(PathStep::Catchall);
            m.catchalls.push(CatchAll {
                path,
                spine: RevSpine(SmallVec::from_slice(&self.args[m.base as usize..])),
            });
        }
    }

    fn take_catchall_or_backtrack(
        &mut self,
        tc: &mut Tc<'_>,
        mut m: Box<MatchState>,
        bs: &Case<CompiledClauses>,
    ) -> TCM<Focus> {
        if bs.catchall_branch.is_some() {
            // Take this node's own catch-all.  Nothing is popped: the stack
            // holds the catch-alls of the nodes we descended *through*, which
            // are still live alternatives if this branch fails deeper.
            m.path.push(PathStep::Catchall);
            return Ok(Focus::Match(m));
        }
        self.backtrack(tc, m)
    }

    fn backtrack(&mut self, tc: &mut Tc<'_>, mut m: Box<MatchState>) -> TCM<Focus> {
        match m.catchalls.pop() {
            Some(CatchAll { path, spine }) => {
                m.path = path;
                // Back to the spine of the catch-all: a change of shape.
                self.save_orig(&mut m);
                self.args.truncate(m.base as usize);
                self.args.extend_from_slice(&spine.0);
                Ok(Focus::Match(m))
            }
            None => {
                let why = m.why.join(NotBlocked::MissingClauses(m.f));
                let blocker = m.blocker.clone();
                self.stuck_match(tc, m, why, blocker)
            }
        }
    }

    /// The outermost match of [`try_reduce_non_recursive_clause`] reached a
    /// leaf.  `CompiledClause/Match.hs:79-84`:
    ///
    /// ```haskell
    /// Done _no mr xs t
    ///   | couldBeRecursive mr
    ///   , defTerminationUnconfirmed def
    ///   , UnconfirmedReductions `SmallSet.notMember` allowedReductions -> no …
    /// ```
    ///
    /// `UnconfirmedReductions` is never allowed here (the caller deleted it),
    /// so the guard is the first two conjuncts.  `mr` is read off the clause
    /// the leaf came from, by number: this port's recursion check rewrites
    /// `funClauses` but not the leaves (upstream's `markRecursive` does both,
    /// `Termination/RecCheck.hs:113-117`).  A number with no clause behind it
    /// reads as `MaybeRecursive`, which refuses the reduction.
    ///
    /// On success the body is **not** evaluated: `appDefE_` returns
    /// `YesReduction _ v` with `v` the substituted body applied to the rest of
    /// the spine, and the termination checker extracts calls from that.
    fn finish_top_done(
        &mut self,
        tc: &mut Tc<'_>,
        m: &MatchState,
        d: &CCDone<TermId>,
    ) -> TCM<Focus> {
        let (allowed, simplify) = match &self.top {
            Some(TopGate {
                f,
                mode: TopMode::Termination { unconfirmed, recursive },
                ..
            }) if *f == m.f => {
                let mr = recursive
                    .get(d.clause_number as usize)
                    .copied()
                    .unwrap_or(crate::syntax_internal::ClauseRecursive::MaybeRecursive);
                (!(mr.could_be_recursive() && *unconfirmed), false)
            }
            // `simplify`'s gate: `unfold_def` has already made
            // `unfoldDefinitionStep`'s permission test (`may_unfold`), which
            // refuses an unconfirmed function outright, as `whnf` does.
            Some(TopGate {
                f,
                mode: TopMode::Simplify,
                ..
            }) if *f == m.f => (true, true),
            // Not the gated function: impossible, since only the outermost
            // match runs with an empty control stack.  Refuse.
            _ => (false, false),
        };
        // What a refusal below goes stuck on; `finish_done` pops the spine.
        let orig = self.match_orig_elims(m);
        if !allowed {
            let why = m.why.join(NotBlocked::ReallyNotBlocked);
            let blocker = m.blocker.clone();
            self.drop_match_spine(m);
            return self.stuck_def_es(tc, m.f, orig, why, blocker);
        }
        if simplify {
            // `yes t = flip YesReduction t <$!> viewTC eSimplification`
            // (`CompiledClause/Match.hs:65`).
            if let Some(g) = self.top.as_mut() {
                g.simpl = m.simpl;
            }
            // `| m < n -> yes $ applySubst (toSubst es) $ foldr lam t (drop m
            // xs)` (`CompiledClause/Match.hs:87`): a partially applied
            // function is a lambda.  `finish_done` now does the same; this
            // branch is kept so that `simplify` records its reduct.
            if self.sp_len(m.base) < d.bound_vars.len() && !is_data_or_record(tc, m.f) {
                return self.finish_top_done_lambda(tc, m, d);
            }
        }
        match self.finish_done(tc, m, d)? {
            // `finish_done` may hand back the body under an environment of
            // the matched thunks (lazy mode, `Fast.hs`'s `Done`).  The gate
            // must still record the reduct: quote the body under that
            // environment.  Matching only `env == NIL_ENV` here silently
            // dropped the reduct, so `try_reduce_non_recursive_clause`
            // returned `None` and termination kept calls `agda` reduces away
            // (Succeed/Issue906EtAl, TerminationNonExactClause: 0 -> 42).
            Focus::Eval { term, env, base } => {
                let term = if env == NIL_ENV {
                    term
                } else {
                    let rho = self.env_substitution(&mut tc.st.terms, env);
                    crate::substitute::defer(&mut tc.st.terms, rho, term)
                };
                let es = self.pop_quoted(&mut tc.st.terms, base);
                let Some(v) = gated_apply(tc, term, &es) else {
                    let why = m.why.join(NotBlocked::ReallyNotBlocked);
                    let blocker = m.blocker.clone();
                    return self.stuck_def_es(tc, m.f, orig, why, blocker);
                };
                if let Some(g) = self.top.as_mut() {
                    g.reduct = Some(v);
                }
                Ok(self.value(v))
            }
            other => Ok(other),
        }
    }

    /// `simplify`'s top gate at a `Done xs t` with fewer than `|xs|`
    /// eliminations left (`CompiledClause/Match.hs:87`):
    ///
    /// ```haskell
    /// | m < n -> yes $ applySubst (toSubst es) $ foldr lam t (drop m xs)
    ///   where toSubst = parallelS . reverse . map (unArg . fromMaybe __IMPOSSIBLE__ . isApplyElim . ignoreReduced)
    ///         lam x t = Lam (argInfo x) (Abs (unArg x) t)
    /// ```
    fn finish_top_done_lambda(
        &mut self,
        tc: &mut Tc<'_>,
        m: &MatchState,
        d: &CCDone<TermId>,
    ) -> TCM<Focus> {
        let v = self.done_lambda(tc, m, d)?;
        self.drop_match_spine(m);
        if let Some(g) = self.top.as_mut() {
            g.reduct = Some(v);
        }
        Ok(self.value(v))
    }

    /// `applySubst (toSubst es) $ foldr lam t (drop m xs)`
    /// (`CompiledClause/Match.hs:87`), for `m = |es| < n = |xs|`.
    fn done_lambda(
        &mut self,
        tc: &mut Tc<'_>,
        m: &MatchState,
        d: &CCDone<TermId>,
    ) -> TCM<TermId> {
        let len = self.sp_len(m.base);
        let mut us: SmallVec<[TermId; 8]> = SmallVec::with_capacity(len);
        // Last first: stack order, from the base up.
        for k in m.base as usize..self.args.len() {
            let Some(p) = self.args[k].elim.applied() else {
                return Err(TCErr::NotImplemented(
                    "a projection where a pattern variable was expected",
                ));
            };
            let u = self.quote(&mut tc.st.terms, p);
            us.push(u);
        }
        let mut t = d.body;
        for x in d.bound_vars[len..].iter().rev() {
            let info = tc.st.terms.intern_arg_info(x.info.clone());
            t = tc.st.terms.lam(
                Tier::Scratch,
                info,
                Abs {
                    kind: AbsKind::Abs,
                    name: *x.un_arg(),
                    body: t,
                },
            );
        }
        let rho = parallel_s(&mut tc.st.terms, &us);
        let v = apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, t);
        Ok(v)
    }

    /// `Done xs t`: substitute the matched arguments into the body.
    fn finish_done(&mut self, tc: &mut Tc<'_>, m: &MatchState, d: &CCDone<TermId>) -> TCM<Focus> {
        let n = d.bound_vars.len();
        // `-- if the function was partially applied, return a lambda`
        // `| m < n -> yes $ applySubst (toSubst es) $ foldr lam t (drop m xs)`
        // (`CompiledClause/Match.hs:86-87`).  This used to go stuck
        // (`Underapplied`), which left e.g. the cubical library's
        // `refl {x = x} _ = x` unapplied as `refl {A} {x}` where `agda` has
        // `λ _ → x`; `Cubical.Data.Nat.Properties`' `minSuc` then failed
        // `[UnequalTerms]` (its `with` abstracts the normalised goal).
        //
        // Except for a data or record type *copy*: upstream has no compiled
        // clauses for one (`copyDef` sets only `dataClause`/`recClause`), so
        // it reduces through `appDefE''` (`Reduce.hs:1024`), where an
        // underapplied clause is skipped (`if length es < npats then goCls
        // cls es`) and the last clause gone is `MissingClauses f`.  This
        // port's one-leaf tree for it ([`copy_clause_tree`]) must not turn
        // that into a lambda: `checkParameters`' `reduce (Def dc [])` of a
        // copied record name would stop being a `Def`
        // (`AccInstanceProjectionCopattern`, fail-reason-oracle).
        let len = self.sp_len(m.base);
        if len < n {
            if is_data_or_record(tc, m.f) {
                let why = m.why.join(NotBlocked::MissingClauses(m.f));
                let blocker = m.blocker.clone();
                let es = self.match_orig_elims(m);
                self.drop_match_spine(m);
                return self.stuck_def_es(tc, m.f, es, why, blocker);
            }
            {
                // The partial application as a function value: the lambda
                // chain over the clause body, under the matched thunks.
                let mut env = NIL_ENV;
                for i in 0..len {
                    let Some(p) = self.sp(i).elim.applied() else {
                        return Err(TCErr::NotImplemented(
                            "a projection where a pattern variable was expected",
                        ));
                    };
                    env = self.push_env(p, env);
                }
                self.drop_match_spine(m);
                let mut t = d.body;
                for x in d.bound_vars[len..].iter().rev() {
                    let info = tc.st.terms.intern_arg_info(x.info.clone());
                    t = tc.st.terms.lam(
                        Tier::Scratch,
                        info,
                        Abs { kind: AbsKind::Abs, name: *x.un_arg(), body: t },
                    );
                }
                let v = self.new_val(
                    VHead::Lam(t),
                    env,
                    VSpine::new(),
                    NotBlocked::ReallyNotBlocked,
                    Blocker::always(),
                );
                return Ok(self.val_focus(v));
            }
        }
        // Lazy mode: evaluate the body in an environment of the matched
        // thunks, `Fast.hs`'s `Done` case, instead of substituting into it.
        // The first argument is pushed
        // first, so the *last* is innermost: de Bruijn 0, as in
        // `parallelS (reverse (take n args))`.  `finish_top_done` quotes the
        // body under this environment when it records a reduct.
        {
            let mut env = NIL_ENV;
            for i in 0..n {
                let Some(p) = self.sp(i).elim.applied() else {
                    return Err(TCErr::NotImplemented(
                        "a projection where a pattern variable was expected",
                    ));
                };
                // `push_env`, with the length known: the `i`th cell on
                // the empty environment, right above the `i - 1`th.
                self.envs.push(EnvNode {
                    head: p,
                    tail: env,
                    len: i as u32 + 1,
                    subst: NO_SUBST,
                    subst_at: 0,
                    run: i as u32,
                });
                env = self.env_base + (self.envs.len() - 1) as EnvId;
            }
            // The rest of the spine is what is left under the `n` bound.
            let keep = self.args.len() - n;
            self.args.truncate(keep);
            return Ok(Focus::Eval { term: d.body, env, base: m.base });
        }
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
    /// `relToDontCare ai` is not applied: this machine follows
    /// `Reduce/Fast.hs`, whose `FEta` (`Fast.hs:1387-1389`) builds bare
    /// `x .f` closures.  An irrelevant field's projection is wrapped in
    /// `DontCare` when it contracts, in [`Machine::project`].
    /// Can the unevaluated closure `p` be eliminated by a projection?
    ///
    /// The same head test as [`Machine::eta_expand`]'s, made without forcing
    /// (and without quoting) the closure: a variable bound in the closure's
    /// environment is followed to its own closure.  `false` sends the caller
    /// back to the forcing path, which declines the eta branch on such a head.
    fn eta_scrutinee_ok(&mut self, tc: &mut Tc<'_>, mut p: ThunkId) -> bool {
        loop {
            let slot = self.thunks[ti(self.thunk_base, p)];
            let (t, env) = match slot.state {
                ThunkState::Whnf(Val::Term(v)) => (v, NIL_ENV),
                ThunkState::Whnf(Val::Node(n)) => {
                    return !matches!(self.node(n).head, VHead::Lam(_));
                }
                _ => (slot.term, slot.env),
            };
            match tc.st.terms.view(t) {
                Term::Var(i, es) => {
                    // An applied variable is whatever its value returns; a
                    // free one is neutral.
                    if es.len() != 0 || i >= self.env_len(env) {
                        return true;
                    }
                    match self.env_nth(env, i) {
                        Some(q) => p = q,
                        None => return true,
                    }
                }
                Term::Def(..) | Term::Con(..) | Term::MetaV(..) | Term::Dummy(..) => return true,
                _ => return false,
            }
        }
    }

    /// The eta expansion of an **unevaluated** argument: one closure per
    /// field, `x .f` under the environment `x := p` (`Reduce/Fast.hs:1387-1389`):
    ///
    /// ```haskell
    /// let projClosure (Arg ai f) =
    ///        Closure Unevaled (Var 0 []) (extendEnv e emptyEnv) [SProj ProjSystem f]
    /// ```
    ///
    /// The fields share `p`, so forcing one field evaluates the argument once
    /// for all of them, and a field that is only quoted reads back as the
    /// argument's own term under the projection.  `relToDontCare` is not
    /// applied; see [`Machine::eta_expand`].
    fn eta_expand_unreduced(&mut self, tc: &mut Tc<'_>, c: ConHeadId, p: ThunkId) -> Spine {
        let fields = tc.st.terms.con_field_infos(c);
        let env = self.push_env(p, NIL_ENV);
        let mut out: Spine = SmallVec::with_capacity(fields.len());
        for (info, q) in fields {
            let proj = tc.st.terms.var(
                Tier::Scratch,
                0,
                &[Elim::Proj(ProjOrigin::ProjSystem, q)],
            );
            let fp = self.new_thunk(proj, env);
            out.push(Slot {
                elim: SElim::Apply(info, fp),
                reduced: Red::NONE,
            });
        }
        out
    }

    fn eta_expand(&mut self, tc: &mut Tc<'_>, c: ConHeadId, v: TermId) -> Option<Spine> {
        // `apply_elims` panics on a head that can carry no spine and on a
        // `Lam` eliminated by a projection.  All of those are ill-typed at a
        // record type, and we report rather than panic; here
        // "report" is declining the branch, which leaves the case tree stuck
        // exactly as it was before the branch existed.  `DontCare` is declined
        // too because `apply_elims` recurses through it into a head this test
        // has not seen.
        match tc.st.terms.view(v) {
            Term::Var(..) | Term::Def(..) | Term::Con(..) | Term::MetaV(..) | Term::Dummy(..) => {}
            _ => return None,
        }
        let fields = tc.st.terms.con_field_infos(c);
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
                reduced: Red::NONE,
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
/// `v `applyE` es` for a gated unfolding's result, or `None` where `applyE`
/// would be `__IMPOSSIBLE__` (an ill-typed elimination): [`apply_elims`]
/// panics on those, so the caller declines instead.
fn gated_apply(tc: &mut Tc<'_>, v: TermId, es: &[Elim]) -> Option<TermId> {
    let bad = !es.is_empty()
        && match tc.st.terms.view(v) {
            Term::Lit(_) | Term::Pi(..) | Term::Sort(_) | Term::Level(_) => true,
            Term::Lam(..) => es.iter().any(|e| e.is_apply().is_none()),
            _ => false,
        };
    if bad {
        return None;
    }
    Some(apply_elims(&mut tc.st.terms, Tier::Scratch, v, es))
}

/// Is `f` a data or record type?  One reaching a `Done` is a copy
/// ([`copy_clause_tree`]), which upstream reduces through its uncompiled
/// clause (`appDefE''`), where an underapplied clause does not reduce.
fn is_data_or_record(tc: &Tc<'_>, f: QNameId) -> bool {
    tc.st
        .def_id(f)
        .and_then(|i| tc.st.definition(i))
        .is_some_and(|def| matches!(def.the_def, Defn::Datatype(_) | Defn::Record(_)))
}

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
    if crate::primitive::reflection::is_row(p) {
        return crate::primitive::reflection::arity(p);
    }
    if crate::primitive::injective::is_row(p) {
        return crate::primitive::injective::ARITY;
    }
    if crate::primitive::nat::is_row(p) {
        return crate::primitive::nat::arity(p);
    }
    match p {
        P::PrimPartial | P::PrimPartialP | P::PrimLockUniv => 0,
        P::PrimINeg => 1,
        P::PrimForce | P::PrimForceLemma => 6,
        P::PrimRewriteNoMatch => 3,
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
/// So the set is exactly the cubical operations whose *whole content* is that
/// they compute, and for which a stuck term is an approximation rather than a
/// neutral: the two Kan operations, `comp`, `Sub`'s eliminator, and the
/// `Glue` family.  Everything else falls through to the case tree it already
/// used, which is what it did before any of this landed.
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
        // and three are, with the two `doGlueKanOp`/`doHCompUKanOp` cases
        // refusing **from inside their own arm** — the same move the three Kan
        // operations made, and for the same reason.  `primFaceForall` is ported
        // whole.  What decides membership here is not "is it cubical" but "is a
        // stuck term an approximation of an answer this port owes": a `Glue`
        // type at `φ ≠ i1` is a type former with no face to land on, so going
        // stuck there is upstream's own behaviour.
        P::PrimTrans | P::PrimHComp | P::PrimComp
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
    let n = tc.st.terms.default_arg_info_id();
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
    let visible = tc.st.terms.default_arg_info_id();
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

    let visible = tc.st.terms.default_arg_info_id();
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
/// user-sized.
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
    let visible = tc.st.terms.default_arg_info_id();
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
        // Reached only from `prim^unglue`'s and `prim^unglueU`'s cases 2 and 3,
        // which are the two equations of each that defer to
        // `doGlueKanOp`/`doHCompUKanOp`.  Everything else about the two is
        // ported; the message says which equation is missing rather than
        // implying the whole primitive is.
        P::Prim_unglue => {
            "unglue of a transp or hcomp has to compute (TypeChecking/Primitive/Cubical/Glue.hs \
             doGlueKanOp, which is primHComp and primTransp and therefore no more available \
             than they are); this port has prim^unglue's other three equations and refuses \
             here rather than picking the wrong face"
        }
        P::Prim_unglueU => {
            "unglueU of a transp or hcomp has to compute \
             (TypeChecking/Primitive/Cubical/HCompU.hs doHCompUKanOp, which is primHComp and \
             primTransp and therefore no more available than they are); this port has \
             prim^unglueU's other three equations and refuses here rather than picking the \
             wrong face"
        }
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
/// would then be one Rust frame per `∧`.  Recursion on user-sized
/// data must be iterative, so this is a work list with an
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

/// What [`Machine::unfold_def_go`] decides from the definition of `f`:
/// `(unfoldable, rewrite_hidden, compiled, no_clauses, copy_tree)`, or
/// `None` for a name with no definition.
#[allow(clippy::type_complexity)]
fn unfold_decision(
    tc: &Tc<'_>,
    f: QNameId,
) -> Option<(bool, bool, Option<CCId>, bool, Option<Rc<CompiledClauses>>)> {
    let d = tc.st.def_id(f)?;
    tc.st.definition(d).map(|def| {
        let unfoldable = may_unfold(tc, f, def);
        (
            unfoldable,
            !unfoldable && may_rewrite_inaccessible(tc, f, def),
            def_compiled(def),
            matches!(&def.the_def, Defn::Function(fd) if fd.clauses.is_empty()),
            copy_clause_tree(def),
        )
    })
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
            PathStep::Con(i) => &bs.con_branches.get(i as usize)?.1.content,
            PathStep::Eta => &bs.eta_branch.as_ref()?.1.content,
            PathStep::Lit(i) => &bs.lit_branches.get(i as usize)?.1,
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
    // Only the telescope's length is needed unless the meta is
    // under-applied.  Cloning the whole telescope here (one `ArgInfo` per
    // entry, every expansion) was 2-3% of a cold cubical cone.
    let (tel_len, body) = {
        let i = tc.st.instantiation(id);
        (i.tel.len(), i.body.get())
    };
    expand_with(tc, tel_len, |tc, split| tc.st.instantiation(id).tel[split..].to_vec(), body, es)
}

type TelArg = agda_syntax::common::Arg<agda_utils::Symbol>;

/// [`expand_instantiation`] for a body under the telescope `tel` that is not
/// an `InstV`'s (a `BlockedConst`'s).
fn expand_body(tc: &mut Tc<'_>, tel: &[TelArg], body: TermId, es: &[Elim]) -> TCM<TermId> {
    expand_with(tc, tel.len(), |_, split| tel[split..].to_vec(), body, es)
}

fn expand_with(
    tc: &mut Tc<'_>,
    tel_len: usize,
    rest_of: impl FnOnce(&Tc<'_>, usize) -> Vec<TelArg>,
    body: TermId,
    es: &[Elim],
) -> TCM<TermId> {
    let split = es.len().min(tel_len);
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
    let rest: Vec<TelArg> = if split < tel_len { rest_of(tc, split) } else { Vec::new() };
    for entry in rest.iter().rev() {
        let info = tc.st.terms.intern_arg_info(entry.info.clone());
        let name = entry.thing;
        let kind = binder_kind(&mut tc.st.terms, lam_body);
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
    // `vs1 ++# wkS |vs1| idS`: `vs1[0]` ends up at index 0.  One run over the
    // weakening, not one cell per argument: a lookup then indexes the run
    // instead of walking `k` cells.
    let k = vs1.len() as u32;
    let mut rho = wk_s(&mut tc.st.terms, k, id_s());
    if k != 0 {
        let run = tc.st.terms.push_subst_run(&vs1);
        rho = tc.st.terms.push_subst(crate::syntax_internal::Subst::Cons { terms: run, tail: rho });
    }
    let inst = apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, lam_body);
    Ok(apply_elims(&mut tc.st.terms, Tier::Scratch, inst, es2))
}

#[cfg(test)]
mod tests;

mod simplify;

mod gc;
pub use simplify::{simplify, simplify_display};
// `unfoldDefinitionStep`, one step and unevaluated, for `Injectivity.hs`'s
// `reduceHead` (`crate::injectivity::reduce_head`).
pub(crate) use simplify::unfold_definition_step_simplify;

/// `allApplyElims`: the arguments, if **every** elimination is an `Apply`.
///
/// `Nothing` for a spine with a projection or an `IApply` anywhere in it.  The
/// distinction is load-bearing wherever a spine is read *positionally*, which
/// is how both `prim^unglue` cases recognise a `glue` underneath them: with a
/// projection in the spine, slot 7 is no longer the base.
///
/// Upstream's `IApply` is **not** an apply here, matching `allApplyElims`'s own
/// `Apply` pattern — `SElim::applied` is the other predicate (`isApplyElim`),
/// which does count it, and the two are genuinely different functions upstream.
fn all_apply_elims(es: &[Elim]) -> Option<Vec<TermId>> {
    let mut out = Vec::with_capacity(es.len());
    for e in es {
        match e {
            Elim::Apply(_, t) => out.push(*t),
            Elim::Proj(..) | Elim::IApply(..) => return None,
        }
    }
    Some(out)
}
