//! `Agda.TypeChecking.Generalize`: the type-checking half of `variable`
//! declarations.
//!
//! Upstream's module header is the specification and is worth reading in full
//! (`~/agda/src/full/Agda/TypeChecking/Generalize.hs`, lines 1–110).  The shape
//! of the algorithm, quoting it:
//!
//! * add a variable `genTel` of an *unknown* type to the context
//!   ([`with_gen_rec_var`]);
//! * create a metavariable for every generalisable `variable` the problem
//!   mentions, and for their dependencies ([`create_gen_values`]);
//! * run the type-checking action with those metas bound
//!   (`createMetasAndTypeCheck`, inlined into [`generalize_type_`]);
//! * sort the still-unsolved metas into a well-formed telescope
//!   ([`compute_generalization`]);
//! * make a *record type* whose fields are the generalised variables, solve
//!   `genTel`'s type to it, and solve each generalised meta with the
//!   corresponding projection;
//! * substitute a record value for `genTel` ([`unpack_sub`]) and abstract over
//!   the telescope.
//!
//! Upstream's rule, in bold, is **"at no point are we allowed to cheat"**: every
//! transformation between well-typed terms is done by a well-typed
//! substitution.  That is why the record detour exists at all, and it is why
//! this port reproduces it rather than replacing it with a syntactic
//! replacement of solved metas by de Bruijn variables — which would have to
//! guess a binding position, and a generalised variable bound at the wrong
//! telescope position is a *wrong accept*, not a bad error message.
//!
//! # What is ported and what refuses
//!
//! Ported: [`generalize_type`] and [`generalize_type_`], i.e. everything
//! `checkGeneralize` (a `variable` declaration), `isType_ (A.Generalized …)`
//! (a signature that mentions one) and `checkConstructorType`'s `A.Generalized`
//! arm (a data constructor whose type generalises) need.  `constraintMetas`
//! ([`constrained_metas`]) and `dependencySortMetas` ([`dependency_sort_metas`],
//! [`top_sort`]) come with them.
//!
//! Refused, with [`TCErr::NotImplemented`], each with a message naming the
//! upstream function:
//!
//! * **`generalizeTelescope`** — a generalisable variable in a *module*
//!   telescope or in a `data`/`record` signature's parameters.  That needs
//!   `updateContext` to re-enter a rewritten context and to carry `let`
//!   bindings (`#3470`) and anonymous modules (`#6916`) across, which this port
//!   has no primitive for.  `rules/decl.rs`'s `check_section` and `check_sig`
//!   keep their refusals; the scope checker correspondingly leaves
//!   `A.GeneralizeTelescope::vars` empty, so the situation reaches
//!   [`generalized_var`] instead and is refused there.
//! * **`pruneUnsolvedMetas`** (issue #3672) — reached exactly when some meta
//!   created while checking the problem is *not* generalised over: an open sort
//!   meta (issue #3301), or one a constraint has a claim on.  Upstream then
//!   rewrites those metas so that they respect the new dependency order.  This
//!   port refuses instead; see [`compute_generalization`].  Refusing is the
//!   safe direction — the alternative is a telescope whose entries are in an
//!   order the metas do not actually respect.
//! * **a `variable` inside a parameterised module** — `addConstant`'s `abstract
//!   tel` would have to go on, and `createGenValue`'s `instantiateDef` would
//!   have to come back off before `nGen` is counted.  `check_generalize`
//!   refuses *before* calling in here, because a refusal raised afterwards
//!   surfaces as whatever conversion error the record machinery hits first.
//! * **an instance-declared `variable`** — this port's `Definition` carries a
//!   `Modality`, not an `ArgInfo`, so the declared *hiding* does not survive
//!   the round trip `createGenValue` needs.  `NotHidden` and `Hidden` both map
//!   to `Hidden` under `hideExplicit` and so are safe; `Instance` is not.
//! * **a meta created in a shorter context than the current one** — upstream
//!   handles it with `mvPermutation`, which this port's metas do not carry in
//!   the general case.
//!
//! # What is missing rather than refused
//!
//! The warnings.  `CantGeneralizeOverSorts` (`#3301`) is an upstream *warning*
//! followed by pruning; here the situation is refused, so the warning is moot.
//! `EmptyGeneralize` and `HiddenGeneralize` are nicifier warnings this build
//! does not emit — a missing warning, not a missing rejection, and it is why
//! `~/agda/test/Succeed/Issue3108` still fails its `.warn` golden.

use agda_syntax::common::{self, ArgInfo, Hiding, Origin};
use agda_utils::Symbol;
use rustc_hash::{FxHashMap, FxHashSet};

use agda_syntax::common::{DataOrRecord, Induction, MetaId, PatternOrCopattern};

use crate::monad::base::{Judgement, MetaInstantiation, TCErr, Tc, TCM};
use crate::monad::context::{CheckpointId, Context, CxEntry};
use crate::monad::state::{
    ConstructorData, Defn, EtaEquality, FunctionData, FunctionFlags, IsAbstract, IsOpaque,
    MetaAux, Projection, RecordData,
};
use crate::syntax_internal::{
    Abs, ConHead, Dom, DomId, Elim, LevelId, PlusLevel, QNameId, Sort, SortId, Subst, SubstId,
    Tele, TeleEntry, Telescope, Term, TermId, Tier, Type,
};

/// `DoGeneralize`.
///
/// Upstream stores this as `Arg DoGeneralize` in `miGeneralizable`; here the
/// `ArgInfo` half lives in [`GenState::arg_infos`] and only the three-valued
/// flag is in the environment.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum DoGeneralize {
    /// Don't generalize.
    #[default]
    NoGeneralize,
    /// Generalize, but only if the meta is still unsolved (a meta created while
    /// checking the problem).
    YesGeneralizeMeta,
    /// Generalize and use the declared `ArgInfo` (a meta standing for a named
    /// `variable`).
    YesGeneralizeVar,
}

/// `GeneralizedValue`: what a `variable` name elaborates to inside a
/// generalisation bracket.
#[derive(Clone, Debug)]
pub struct GeneralizedValue {
    /// `genvalCheckpoint`.
    pub checkpoint: CheckpointId,
    /// `genvalTerm`.
    pub term: TermId,
    /// `genvalType`.
    pub ty: Type,
}

/// `eGeneralizedVars`.
pub type GeneralizedVars = FxHashMap<QNameId, GeneralizedValue>;

/// The internal names upstream mints for the telescope record
/// (`Monad/Base.hs` 7241-7249).  They start with a `.` so that they cannot
/// collide with anything the user can write, and `getGeneralizedFieldName`
/// strips the field prefix back off when `niceError` names a variable.
const GENERALIZE_RECORD_NAME: &str = ".GeneralizeTel";
const GENERALIZE_CONSTRUCTOR_NAME: &str = ".mkGeneralizeTel";
const GENERALIZED_FIELD_NAME: &str = ".generalizedField-";

/* -------------------------------------------------------------------------- */
/* instantiateFull                                                            */
/* -------------------------------------------------------------------------- */

/// `instantiateFull`: replace every *solved* metavariable by its solution,
/// everywhere, without unfolding any definition.
///
/// # Why this lives here
///
/// The port's [`crate::reduce::instantiate`] follows a meta link only at the
/// head, and `normalise` goes much too far (it unfolds `Def`s, which would
/// destroy the shape of the type a `postulate` is given).  `Generalize.hs`
/// needs the in-between: after the generalised metas have been solved with
/// projections out of the record variable, the checked type still *mentions*
/// them, and the type that goes into the signature must not — it has to be a
/// term over the generalised telescope alone.
///
/// The depth guard is [`Tc::trace_call`]'s: a term is a DAG, but its *depth* is
/// user-controlled, so the walk carries the same `call_depth` budget the rest
/// of the checker uses rather than trusting the stack.
pub fn instantiate_full(tc: &mut Tc<'_>, t: TermId) -> TCM<TermId> {
    inst_full_term(tc, t, 0)
}

/// [`instantiate_full`] on a [`Type`].
pub fn instantiate_full_ty(tc: &mut Tc<'_>, t: Type) -> TCM<Type> {
    Ok(Type {
        sort: inst_full_sort(tc, t.sort, 0)?,
        term: inst_full_term(tc, t.term, 0)?,
    })
}

/// [`instantiate_full`] on a [`Telescope`].
pub fn instantiate_full_tele(tc: &mut Tc<'_>, tel: &Telescope) -> TCM<Telescope> {
    let mut out = Tele::default();
    for e in &tel.entries {
        let d = inst_full_dom(tc, e.dom, 0)?;
        out.entries.push(TeleEntry { name: e.name, dom: d });
    }
    Ok(out)
}

/// The recursion budget.  Deep enough for any real type; shallow enough that a
/// pathological one is an error rather than a SIGSEGV.
const MAX_INST_DEPTH: u32 = 2000;

fn depth_check(tc: &Tc<'_>, d: u32) -> TCM<()> {
    if d < MAX_INST_DEPTH {
        return Ok(());
    }
    Err(TCErr::DepthExceeded(Box::new(
        crate::monad::base::DepthErrorData {
            what: "instantiateFull",
            limit: MAX_INST_DEPTH,
            call: tc.env.call.clone(),
        },
    )))
}

fn inst_full_term(tc: &mut Tc<'_>, t: TermId, d: u32) -> TCM<TermId> {
    depth_check(tc, d)?;
    // Follow the head meta link first, so that a solved meta is replaced by its
    // solution and *then* walked.
    let t = crate::reduce::instantiate(tc, t)?;
    let node = tc.st.terms.term(t);
    Ok(match node {
        Term::Lit(_) => t,
        Term::Var(i, _) => {
            let es = inst_full_spine(tc, t, d)?;
            tc.st.terms.var(Tier::Scratch, i, &es)
        }
        Term::Def(f, _) => {
            let es = inst_full_spine(tc, t, d)?;
            tc.st.terms.def(Tier::Scratch, f, &es)
        }
        Term::Con(c, ci, _) => {
            let es = inst_full_spine(tc, t, d)?;
            tc.st.terms.con(Tier::Scratch, c, ci, &es)
        }
        // An *unsolved* meta: `instantiate` left it alone, so only its spine is
        // walked.  Upstream does the same.
        Term::MetaV(m, _) => {
            let es = inst_full_spine(tc, t, d)?;
            tc.st.terms.meta_v(Tier::Scratch, m, &es)
        }
        Term::Lam(info, b) => {
            let body = inst_full_term(tc, b.body, d + 1)?;
            tc.st.terms.lam(Tier::Scratch, info, Abs { body, ..b })
        }
        Term::Pi(dom, cod) => {
            let dom = inst_full_dom(tc, dom, d + 1)?;
            let body = inst_full_ty(tc, cod.body, d + 1)?;
            tc.st.terms.pi(Tier::Scratch, dom, Abs { body, ..cod })
        }
        Term::Sort(s) => {
            let s = inst_full_sort(tc, s, d + 1)?;
            tc.st.terms.sort_term(Tier::Scratch, s)
        }
        Term::Level(l) => {
            let l = inst_full_level(tc, l, d + 1)?;
            tc.st.terms.level_term(Tier::Scratch, l)
        }
        Term::DontCare(u) => {
            let u = inst_full_term(tc, u, d + 1)?;
            tc.st.terms.dont_care(Tier::Scratch, u)
        }
        // A dummy carries no information the checker may read; leave it alone,
        // spine and all.
        Term::Dummy(..) => t,
    })
}

fn inst_full_ty(tc: &mut Tc<'_>, t: Type, d: u32) -> TCM<Type> {
    Ok(Type {
        sort: inst_full_sort(tc, t.sort, d)?,
        term: inst_full_term(tc, t.term, d)?,
    })
}

fn inst_full_spine(tc: &mut Tc<'_>, t: TermId, d: u32) -> TCM<Vec<Elim>> {
    let es: Vec<Elim> = tc.st.terms.spine(t).to_vec();
    let mut out = Vec::with_capacity(es.len());
    for e in es {
        out.push(match e {
            Elim::Apply(i, u) => Elim::Apply(i, inst_full_term(tc, u, d + 1)?),
            Elim::Proj(o, f) => Elim::Proj(o, f),
            Elim::IApply(x, y, r) => Elim::IApply(
                inst_full_term(tc, x, d + 1)?,
                inst_full_term(tc, y, d + 1)?,
                inst_full_term(tc, r, d + 1)?,
            ),
        });
    }
    Ok(out)
}

fn inst_full_dom(tc: &mut Tc<'_>, id: DomId, d: u32) -> TCM<DomId> {
    let dom = *tc.st.terms.dom(id);
    let value = inst_full_term(tc, dom.value, d + 1)?;
    let sort = match dom.sort {
        None => None,
        Some(s) => Some(inst_full_sort(tc, s, d + 1)?),
    };
    let tactic = match dom.tactic {
        None => None,
        Some(v) => Some(inst_full_term(tc, v, d + 1)?),
    };
    Ok(tc.st.terms.alloc_dom(
        Tier::Scratch,
        Dom {
            value,
            sort,
            tactic,
            ..dom
        },
    ))
}

fn inst_full_sort(tc: &mut Tc<'_>, s: SortId, d: u32) -> TCM<SortId> {
    depth_check(tc, d)?;
    let s = crate::reduce::instantiate_sort(tc, s)?;
    let node = tc.st.terms.sort(s);
    Ok(match node {
        Sort::Univ(u, l) => {
            let l = inst_full_level(tc, l, d + 1)?;
            tc.st.terms.univ_sort(Tier::Scratch, u, l)
        }
        // Everything else is either atomic or a shape this pass never has to
        // look inside: `instantiate_sort` has already followed a solved
        // `MetaS`, and an unsolved one stays.
        _ => s,
    })
}

fn inst_full_level(tc: &mut Tc<'_>, l: LevelId, d: u32) -> TCM<LevelId> {
    depth_check(tc, d)?;
    let lv = tc.st.terms.level(l);
    let summands: Vec<PlusLevel> = tc.st.terms.level_plus(l).to_vec();
    let mut out = Vec::with_capacity(summands.len());
    let mut changed = false;
    for p in &summands {
        let t = inst_full_term(tc, p.atom, d + 1)?;
        changed |= t != p.atom;
        out.push(PlusLevel { n: p.n, atom: t });
    }
    if !changed {
        return Ok(l);
    }
    Ok(tc.st.terms.max_level(Tier::Scratch, lv.constant, &out))
}

/* -------------------------------------------------------------------------- */
/* Meta bookkeeping                                                           */
/* -------------------------------------------------------------------------- */

/// The metas that occur in `ty` **after** following every solved meta.
///
/// This is upstream's `allMetas … <$> instantiateFull t` without building the
/// instantiated term: walking the solutions is the same traversal and it keeps
/// the dependency sort off the allocator.  Iterative, so a deeply chained
/// solution is a loop rather than a stack.
fn all_metas_deep_ty(tc: &mut Tc<'_>, ty: Type, out: &mut FxHashSet<MetaId>) {
    let mut v: Vec<MetaId> = Vec::new();
    crate::meta_vars::all_metas_in_ty(tc, ty, &mut v);
    all_metas_deep_from(tc, v, out);
}

/// [`all_metas_deep_ty`] on a term.
fn all_metas_deep(tc: &mut Tc<'_>, t: TermId, out: &mut FxHashSet<MetaId>) {
    let mut v: Vec<MetaId> = Vec::new();
    crate::meta_vars::all_metas_in(tc, t, &mut v);
    all_metas_deep_from(tc, v, out);
}

fn all_metas_deep_from(tc: &mut Tc<'_>, seed: Vec<MetaId>, out: &mut FxHashSet<MetaId>) {
    let mut work = seed;
    let mut seen: FxHashSet<MetaId> = FxHashSet::default();
    while let Some(m) = work.pop() {
        if !seen.insert(m) {
            continue;
        }
        match tc.st.meta(m).instantiation.clone() {
            MetaInstantiation::InstV(id) => {
                // Solved: the dependency is on whatever the *solution*
                // mentions, not on the meta itself.
                let body = tc.st.instantiation(id).body.get();
                let mut v2: Vec<MetaId> = Vec::new();
                crate::meta_vars::all_metas_in(tc, body, &mut v2);
                work.extend(v2);
            }
            _ => {
                out.insert(m);
            }
        }
    }
}

/// `constraintMetas`, unioned over `stAwakeConstraints ++ stSleepingConstraints`.
///
/// ```haskell
/// constraintMetas = \case
///   ValueCmp _ _ u v         -> gatherMetas (u, v)
///   ValueCmpOnFace _ p _ u v -> gatherMetas (p, u, v)
///   ElimCmp _ _ _ _ es es'   -> gatherMetas (es, es')
///   LevelCmp _ l l'          -> gatherMetas (Level l, Level l')
///   SortCmp _ s1 s2          -> gatherMetas (Sort s1, Sort s2)
///   UnquoteTactic t h g      -> gatherMetas (t, h, g)
///   UnBlock x                -> Set.insert x . Set.unions <$> (mapM listenerMetas =<< getMetaListeners x)
///   FindInstance _ x _       -> caseMaybeM (isInstantiatedMeta' x) (return $ Set.singleton x) $ return . allMetas Set.singleton
///   IsEmpty{} / CheckFunDef{} / CheckSizeLtSat{} / HasBiggerSort{} / HasPTSRule{}
///     / CheckDataSort{} / CheckMetaInst{} / ResolveInstanceHead{} / UsableAtModality{}
///                            -> mempty
///   CheckType t              -> gatherMetas t
///   …
/// ```
///
/// Two things this deliberately does **not** do, both quoted from upstream:
///
/// * "We don't use `allMetas` here since some constraints should not stop us
///   from generalizing.  For instance `CheckSizeLtSat` (see #3694)."
/// * "#5147: Don't count metas in the *type* of a constraint.  For instance the
///   constraint `u = v : t` should not stop us from generalizing metas in `t`,
///   since we could never solve those metas based on that constraint alone."
///
/// # Deviations
///
/// * **Meta listeners.**  `UnBlock x`'s listeners are, upstream, other
///   constraints; §3.3 of `docs/TYPECHECKER-DESIGN.md` folded the listener list
///   into the constraint wake-up index, so a listener *is* an ordinary
///   constraint here.  Since this function unions over **every** live
///   constraint anyway, those metas are already in the result and the recursion
///   upstream needs is not needed.
/// * `ElimCmp`'s `head` is included.  Upstream's `gatherMetas (es, es')` leaves
///   it out; including it can only make more metas look constrained, i.e. make
///   this port generalise *less*.
fn constrained_metas(tc: &mut Tc<'_>) -> TCM<FxHashSet<MetaId>> {
    let live: Vec<crate::monad::state::ConstraintId> = tc.st.live_constraints().collect();
    let mut out: FxHashSet<MetaId> = FxHashSet::default();
    for c in live {
        let k = tc.st.constraint(c).constraint.value.clone();
        constraint_metas(tc, &k, &mut out)?;
    }
    Ok(out)
}

fn constraint_metas(
    tc: &mut Tc<'_>,
    c: &crate::monad::state::Constraint,
    out: &mut FxHashSet<MetaId>,
) -> TCM<()> {
    use crate::monad::state::Constraint as C;
    match c {
        // The type is *not* gathered: issue #5147.
        C::ValueCmp { lhs, rhs, .. } | C::SortCmp { lhs, rhs, .. } | C::LevelCmp { lhs, rhs, .. } => {
            all_metas_deep(tc, lhs.get(), out);
            all_metas_deep(tc, rhs.get(), out);
        }
        C::ValueCmpOnFace { phi, lhs, rhs, .. } => {
            all_metas_deep(tc, phi.get(), out);
            all_metas_deep(tc, lhs.get(), out);
            all_metas_deep(tc, rhs.get(), out);
        }
        C::ElimCmp { head, es1, es2, .. } => {
            all_metas_deep(tc, head.get(), out);
            for e in es1.iter().chain(es2.iter()) {
                for t in elim_terms(*e) {
                    all_metas_deep(tc, t, out);
                }
            }
        }
        C::UnBlock(x) => {
            out.insert(*x);
        }
        // "#5093: We should not generalize over metas bound by instance
        // constraints.  We keep instance constraints even if the meta is
        // solved, to check that it could indeed be filled by instance search.
        // If it's solved, look in the solution."
        C::FindInstance { meta, .. } => match tc.st.meta(*meta).instantiation.clone() {
            MetaInstantiation::InstV(id) => {
                let body = tc.st.instantiation(id).body.get();
                all_metas_deep(tc, body, out);
            }
            _ => {
                out.insert(*meta);
            }
        },
        C::UnquoteTactic(t) => all_metas_deep(tc, t.get(), out),
        // `mempty` upstream, every one of them.
        C::IsEmpty(_)
        | C::CheckFunDef(_)
        | C::HasBiggerSort(_)
        | C::HasPTSRule(_)
        | C::CheckMetaInst(_) => {}
    }
    Ok(())
}

/// The terms an elimination carries.
fn elim_terms(e: Elim) -> Vec<TermId> {
    match e {
        Elim::Apply(_, t) => vec![t],
        Elim::Proj(..) => Vec::new(),
        Elim::IApply(x, y, r) => vec![x, y, r],
    }
}

/// `dependencySortMetas`, transcribed together with `Agda.Utils.Graph.TopSort`.
///
/// Upstream builds the edge set `(m, m')` for every `m'` occurring in the type
/// of `m` — so `m'` must come *before* `m` — takes the transitive closure, and
/// runs Eisenberg's stable insertion sort.  Stability is load-bearing: the
/// input order is ascending [`MetaId`], which is the order `create_gen_values`
/// created the named metas in, which is source order (issue #3354).  `None` is
/// a cycle, which upstream turns into `GeneralizeCyclicDependency`.
fn dependency_sort_metas(tc: &mut Tc<'_>, metas: &[MetaId]) -> TCM<Option<Vec<MetaId>>> {
    let set: FxHashSet<MetaId> = metas.iter().copied().collect();
    // `deps m` = the nodes that must come before `m`, i.e. the metas occurring
    // in `m`'s type.
    let mut deps: FxHashMap<MetaId, FxHashSet<MetaId>> = FxHashMap::default();
    for &m in metas {
        let mut ms: FxHashSet<MetaId> = FxHashSet::default();
        // "Sort metas don't have types, but we still want to sort them."
        if let Judgement::HasType { .. } = tc.st.meta(m).judgement {
            let ty = crate::meta_vars::meta_type(tc, m)?;
            all_metas_deep_ty(tc, ty, &mut ms);
        }
        // A self-edge would be an occurs-check violation, and upstream's
        // `insert` can never compare a node against itself, so dropping it here
        // changes nothing but makes the cycle test below mean what it says.
        ms.retain(|x| set.contains(x) && *x != m);
        deps.insert(m, ms);
    }
    // `Set.toList nodes`: **ascending `MetaId`**, not the order of the argument.
    // That is what makes the sort's stability reproduce source order, because
    // `create_gen_values` creates the named metas in range order.
    let mut nodes: Vec<MetaId> = metas.to_vec();
    nodes.sort_unstable();
    nodes.dedup();
    Ok(top_sort(&nodes, &mut deps))
}

/// `Agda.Utils.Graph.TopSort.topSort`, transcribed.
///
/// ```haskell
/// go acc [] = Just $ reverse $ map fst acc
/// go acc (n : ns) = (`go` ns) =<< insert n acc
///
/// insert a [] = Just [(a, deps a)]
/// insert a bs0@((b, before_b) : bs)
///   | before && after = Nothing
///   | before          = ((b, Map.union before_a before_b) :) <$> insert a bs
///   | otherwise       = Just $ (a, Map.union before_a before_b) : bs0
///   where before_a = deps a
///         before   = Map.member a before_b
///         after    = Map.member b before_a
/// ```
///
/// "Topological sort with smallest-numbered available vertex first … Note:
/// should be stable to preserve order of generalizable variables.  Algorithm
/// due to Richard Eisenberg, and works by walking over the list left-to-right
/// and moving each node the minimum distance left to guarantee topological
/// ordering."
///
/// `deps` is taken by `&mut` because the transitive closure is taken in place
/// first: upstream's `G.transitiveClosure` on the same graph, and **not**
/// optional — issue #4253 is exactly the case where the direct edges alone put
/// two independent-looking nodes in the wrong order.
///
/// `None` is a cycle, which `computeGeneralization` turns into
/// `GeneralizeCyclicDependency`.
fn top_sort(
    nodes: &[MetaId],
    deps: &mut FxHashMap<MetaId, FxHashSet<MetaId>>,
) -> Option<Vec<MetaId>> {
    transitive_closure(nodes, deps);
    // `acc` holds the sorted prefix in *reverse*, each entry paired with the
    // accumulated set of nodes that must precede it.
    let mut acc: Vec<(MetaId, FxHashSet<MetaId>)> = Vec::new();
    for &a in nodes {
        let before_a = deps.get(&a).cloned().unwrap_or_default();
        // Walk `acc` from its head — the *last* node in the sorted order so far
        // — moving `a` left past every `b` it must precede.
        let mut pos = None;
        for (i, (b, before_b)) in acc.iter().enumerate() {
            let before = before_b.contains(&a);
            let after = before_a.contains(b);
            if before && after {
                return None;
            }
            if !before {
                pos = Some(i);
                break;
            }
        }
        match pos {
            // `otherwise = (a, before_a ∪ before_b) : bs0`.
            Some(i) => {
                let mut s = before_a.clone();
                s.extend(acc[i].1.iter().copied());
                acc.insert(i, (a, s));
            }
            // `insert a [] = [(a, deps a)]`: walked off the end, so `a` goes
            // first in the final order.
            None => acc.push((a, before_a.clone())),
        }
        // `before = ((b, before_a ∪ before_b) :) <$> insert a bs`: every entry
        // that `a` was moved past accumulates `a`'s own predecessors.
        let stop = pos.unwrap_or(acc.len());
        for e in acc.iter_mut().take(stop) {
            e.1.extend(before_a.iter().copied());
        }
    }
    acc.reverse();
    Some(acc.into_iter().map(|(m, _)| m).collect())
}

/// `G.transitiveClosure`, in place.
///
/// The node count is the number of generalised variables in one signature —
/// single digits in practice, a couple of dozen at worst — so this is the
/// naive fixpoint rather than anything cleverer.  It is iterative: no recursion
/// on user-sized data.
fn transitive_closure(nodes: &[MetaId], deps: &mut FxHashMap<MetaId, FxHashSet<MetaId>>) {
    loop {
        let mut changed = false;
        for &m in nodes {
            let cur: Vec<MetaId> = match deps.get(&m) {
                Some(s) => s.iter().copied().collect(),
                None => continue,
            };
            let mut add: FxHashSet<MetaId> = FxHashSet::default();
            for x in cur {
                let Some(dx) = deps.get(&x) else { continue };
                for &y in dx {
                    if y != m && !deps[&m].contains(&y) {
                        add.insert(y);
                    }
                }
            }
            if !add.is_empty() {
                changed = true;
                deps.entry(m).or_default().extend(add);
            }
        }
        if !changed {
            return;
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Substitutions                                                              */
/* -------------------------------------------------------------------------- */

/// `unpackSub con infos i`.
///
/// ```haskell
/// recVal = Con con ConOSystem $ zipWith appl infos $
///            [var j | j <- [i - 1, i - 2..0]] ++ replicate (ar - i) __DUMMY_TERM__
/// recSub = recVal :# Wk i IdS
/// ```
///
/// i.e. `Γ Δᵢ ⊢ recSub i : Γ (r : R)`, packing the `i` field variables already
/// in scope into the record constructor and padding with dummies.  Upstream's
/// comment: "Important that you apply this to terms that only project the
/// defined fields from the record variable" — which is exactly the invariant
/// the dependency sort establishes.
fn unpack_sub(
    tc: &mut Tc<'_>,
    con: crate::syntax_internal::ConHeadId,
    infos: &[ArgInfo],
    i: u32,
) -> SubstId {
    let ar = infos.len() as u32;
    let dummy = sym("generalize");
    let mut args: Vec<Elim> = Vec::with_capacity(ar as usize);
    for (k, info) in infos.iter().enumerate() {
        let ii = tc.st.terms.intern_arg_info(info.clone());
        let v = if (k as u32) < i {
            tc.st.terms.var(Tier::Scratch, i - 1 - k as u32, &[])
        } else {
            tc.st.terms.dummy(Tier::Scratch, dummy, &[])
        };
        args.push(Elim::Apply(ii, v));
    }
    let rec_val = tc
        .st
        .terms
        .con(Tier::Scratch, con, crate::syntax_internal::ConInfo::ConOSystem, &args);
    let wk = crate::substitute::wk_s(&mut tc.st.terms, i, SubstId::ID);
    crate::substitute::cons_s(&mut tc.st.terms, rec_val, wk)
}

/// `buildGeneralizeTel`.
///
/// ```haskell
/// go i ((name, ty) : xs) = ExtendTel (dom ty') $ Abs (unArg name) $ go (i + 1) xs
///   where ty' = applySubst (recSub i) ty
/// ```
fn build_generalize_tel(
    tc: &mut Tc<'_>,
    con: crate::syntax_internal::ConHeadId,
    xs: &[(ArgInfo, Symbol, Type)],
) -> Telescope {
    let infos: Vec<ArgInfo> = xs.iter().map(|(i, _, _)| i.clone()).collect();
    let mut tel = Tele::default();
    for (i, (info, name, ty)) in xs.iter().enumerate() {
        let rho = unpack_sub(tc, con, &infos, i as u32);
        let ty2 = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, *ty);
        let d = crate::rules::term::mk_dom(tc, info, ty2);
        tel.entries.push(TeleEntry { name: *name, dom: d });
    }
    tel
}

/* -------------------------------------------------------------------------- */
/* Context manipulation                                                       */
/* -------------------------------------------------------------------------- */

/// `dropCxt err = updateContext (strengthenS err 1) (cxDrop 1)`: leave the
/// scope of the innermost variable.
///
/// Used to step back out of the `genTel` binder while the record type that will
/// *become* `genTel`'s type is created — that record lives in the surrounding
/// context, not under itself.
fn drop_cxt<R>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> R) -> R {
    let mut entries = tc.env.context.entries_inner_first();
    if entries.is_empty() {
        return k(tc);
    }
    entries.remove(0);
    let mut cx = Context::empty();
    for e in entries.iter().rev() {
        cx.push(*e);
    }
    let delta = crate::substitute::strengthen_s(&mut tc.st.terms, 1, SubstId::ID);
    let cp = tc.st.new_checkpoint(tc.env.current_checkpoint, delta);
    // The name stack goes with the context: `add_context_var` pushed an entry
    // for `genTel`, and leaving it on while the context no longer has the slot
    // is the off-by-one this module already paid for once (see
    // [`with_gen_rec_var`]).  Nothing under `drop_cxt` elaborates abstract
    // syntax today, so this is belt and braces rather than a fix.
    let vars = tc.env.vars.as_ref().and_then(|v| v.parent.clone());
    tc.scoped(
        |env| {
            env.context = cx;
            env.current_checkpoint = cp;
            env.vars = vars;
        },
        k,
    )
}

/// `getContextArgs`: the current context as the identity spine.
fn context_args(tc: &mut Tc<'_>) -> Vec<Elim> {
    let tel = tc.context_telescope();
    crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &tel)
}

/// `telToArgs`: the names and `ArgInfo`s of the current context, which is what
/// [`crate::meta_vars::assign_term`] wants for `instTel`.
fn context_inst_tel(tc: &mut Tc<'_>) -> Vec<common::Arg<Symbol>> {
    let tel = tc.context_telescope();
    tel.entries
        .iter()
        .map(|e| {
            let info = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
            common::Arg::new(info, e.name)
        })
        .collect()
}

/* -------------------------------------------------------------------------- */
/* Fresh names                                                                */
/* -------------------------------------------------------------------------- */

/// `qualify current <$> freshName_ s`: a fresh name in the module being
/// checked, spelled `s`.
pub(crate) fn fresh_qname(tc: &mut Tc<'_>, s: &str) -> QNameId {
    use agda_syntax::abstract_syntax::name::{Name, QName};
    let c = agda_syntax::concrete::name::simple_name(s);
    let proto = Name::make(
        agda_syntax::common::NameId::new(0, agda_syntax::top_level_module_name::ModuleNameHash::NONE),
        c,
        agda_syntax::position::Range::None,
        Default::default(),
        false,
    );
    let n = tc.st.fresh_name_like(&proto);
    let m = match tc.env.cold.current_module {
        Some(m) => tc.st.side.module(m).clone(),
        None => agda_syntax::abstract_syntax::name::ModuleName::from_list(Vec::new()),
    };
    tc.st.terms.intern_qname(QName::new(m, n))
}

/* -------------------------------------------------------------------------- */
/* createGenValues                                                            */
/* -------------------------------------------------------------------------- */

/// The mutable bookkeeping one `generalizeType'` call carries.
///
/// Upstream keeps `miGeneralizable`'s `ArgInfo` in the meta itself; this port's
/// `MetaInfo` records only the flag (see [`crate::monad::base::MetaInfo`]), and
/// the `ArgInfo` — which decides the *hiding* and *quantity* of the binder the
/// generalised variable gets — is recorded here.  Both writers
/// (`setMetaGeneralizableArgInfo` in `createGenValue` and in `newArgsMetaCtx''`)
/// run inside this call, and the only reader (`computeGeneralization`) does
/// too, so nothing has to survive it.
#[derive(Default)]
struct GenState {
    /// `setMetaGeneralizableArgInfo`.
    arg_infos: FxHashMap<MetaId, ArgInfo>,
    /// The metas `createGenValues` made, and which `variable` each stands for.
    name_map: FxHashMap<MetaId, QNameId>,
}

/// `hideExplicit = applyWhenIts visible hide`: "generalizable variables are
/// never explicit, so if they're given as explicit we default to hidden".
fn hide_explicit(info: &ArgInfo) -> ArgInfo {
    let mut i = info.clone();
    if i.hiding == Hiding::NotHidden {
        i.hiding = Hiding::Hidden;
    }
    i
}

/// `hideOrKeepInstance`: hide, unless it is already an instance argument.
fn hide_or_keep_instance(info: &ArgInfo) -> ArgInfo {
    let mut i = info.clone();
    if !matches!(i.hiding, Hiding::Instance(_)) {
        i.hiding = Hiding::Hidden;
    }
    i
}

/// `createGenValues`: a meta for every generalisable variable mentioned, in
/// **source order**.
///
/// ```haskell
/// forM (sortBy (compare `on` getRange) $ Set.toList s) \ x -> (x,) <$> createGenValue x
/// ```
///
/// The order matters: it is what makes the dependency sort's stability produce
/// the order the user wrote the `variable` block in (issue #3354).  The caller
/// hands the names already sorted by range.
fn create_gen_values(
    tc: &mut Tc<'_>,
    st: &mut GenState,
    names: &[QNameId],
) -> TCM<GeneralizedVars> {
    let mut out: GeneralizedVars = FxHashMap::default();
    // `locallyTC eGeneralizeMetas (const YesGeneralizeVar)`.
    let saved = tc.env.cold.generalize_metas;
    set_generalize_metas(tc, DoGeneralize::YesGeneralizeVar);
    let r = (|tc: &mut Tc<'_>| -> TCM<()> {
        for &x in names {
            let (m, v) = create_gen_value(tc, st, x)?;
            st.name_map.insert(m, x);
            out.insert(x, v);
        }
        Ok(())
    })(tc);
    set_generalize_metas(tc, saved);
    r?;
    Ok(out)
}

fn set_generalize_metas(tc: &mut Tc<'_>, g: DoGeneralize) {
    std::rc::Rc::make_mut(&mut tc.env.cold).generalize_metas = g;
}

/// `createGenValue`.
fn create_gen_value(
    tc: &mut Tc<'_>,
    st: &mut GenState,
    x: QNameId,
) -> TCM<(MetaId, GeneralizedValue)> {
    let cp = tc.env.current_checkpoint;
    let Some(def) = tc
        .st
        .def_id(x)
        .and_then(|d| tc.st.definition(d))
        .cloned()
    else {
        return crate::monad::base::impossible();
    };
    // ```haskell
    // nGen = case theDef def of
    //   GeneralizableVar NoGeneralizableArgs       -> 0
    //   GeneralizableVar (SomeGeneralizableArgs n) -> n
    //   _ -> __IMPOSSIBLE__
    // ```
    let n_gen = match &def.the_def {
        Defn::GeneralizableVar { n_gen } => *n_gen as usize,
        _ => return crate::monad::base::impossible(),
    };
    let ty = def.ty.get();
    let (tel, _) = crate::telescope::tele_view(&mut tc.st.terms, ty);
    if tel.entries.len() < n_gen {
        return crate::monad::base::impossible();
    }
    // `argTel = telFromList $ map hideExplicit $ take nGen $ telToList tel`.
    let mut arg_tel = Tele::default();
    for e in tel.entries.iter().take(n_gen) {
        let dom = *tc.st.terms.dom(e.dom);
        let info = hide_explicit(tc.st.terms.arg_info(dom.info));
        let ii = tc.st.terms.intern_arg_info(info);
        let d = tc.st.terms.alloc_dom(Tier::Scratch, Dom { info: ii, ..dom });
        arg_tel.entries.push(TeleEntry { name: e.name, dom: d });
    }

    // `args <- newTelMeta argTel` — one value meta per entry, each in the
    // context the previous ones have already been substituted into.
    let (args, arg_metas) = new_tel_meta(tc, st, &arg_tel)?;
    let Some(meta_ty) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, ty, &args)
    else {
        return Err(TCErr::NotImplemented(
            "a generalisable variable whose type is not a telescope (Generalize.hs piApplyM)",
        ));
    };

    let name = {
        let q = tc.st.terms.qname(x);
        sym(&q.name.concrete.to_raw_name())
    };
    let (m, term) = crate::meta_vars::new_value_meta(tc, meta_ty)?;
    tc.st.set_meta_aux(
        m,
        MetaAux {
            permutation: None,
            name_suggestion: Some(name),
        },
    );

    // "Freeze the meta to prevent named generalizable metas from being
    // instantiated, and set the quantity of the meta to the declared quantity
    // of the generalisable variable."
    tc.st.set_meta_modality(m, def.modality.clone());
    tc.st
        .set_frozen(m, crate::monad::base::Frozen::Frozen);

    // Name the argument metas `x.1`, `x.2`, … (or `x.<binder>`).
    for (i, (am, e)) in arg_metas.iter().zip(arg_tel.entries.iter()).enumerate() {
        let Some(am) = am else { continue };
        let suf = {
            let s = e.name.as_str();
            if s.is_empty() || s == "_" {
                format!("{}", i + 1)
            } else {
                s.to_string()
            }
        };
        tc.st.set_meta_aux(
            *am,
            MetaAux {
                permutation: None,
                name_suggestion: Some(sym(&format!("{}.{suf}", name.as_str()))),
            },
        );
    }

    // `setMetaGeneralizableArgInfo m $ hideExplicit (defArgInfo def)`.
    let mut info = common::default_arg_info();
    info.modality = def.modality.clone();
    st.arg_infos.insert(m, hide_explicit(&info));

    // ```haskell
    // case term of
    //   MetaV{} -> return ()
    //   _       -> typeError $ CannotGeneralizeEtaExpandable x metaType
    // ```
    //
    // # Deviation from the Haskell original
    //
    // Upstream's `newNamedValueMeta` goes through `newValueMetaCtx`, which
    // `etaExpandMetaSafe`s the fresh meta and then `instantiateFull`s the term,
    // so a meta at an eta-expandable record type comes back as a `Con`, not a
    // `MetaV`, and *that* is what this test detects.  This port's
    // [`crate::meta_vars::eta_expand_meta_records`] is a documented stub, so
    // the `MetaV` test alone can never fire — it was letting
    // `~/agda/test/Fail/CannotGeneralizeEtaExpandable` reach exit 0.  The type
    // is therefore tested directly: a record with eta is exactly what
    // `etaExpandMeta [Records]` expands.  The `MetaV` test is kept as well, so
    // that implementing the stub does not silently disable this check.
    let eta = {
        let h = crate::reduce::reduce(tc, meta_ty.term)?;
        match tc.st.terms.term(h) {
            Term::Def(r, _) => crate::conversion::is_eta_record(tc, r),
            _ => false,
        }
    };
    if eta || !matches!(tc.st.terms.term(term), Term::MetaV(..)) {
        return Err(TCErr::NotImplemented(
            "a generalisable variable of eta-expandable record type \
             (Generalize.hs CannotGeneralizeEtaExpandable)",
        ));
    }

    Ok((
        m,
        GeneralizedValue {
            checkpoint: cp,
            term,
            ty: meta_ty,
        },
    ))
}

/// `newTelMeta`: a value meta for each entry of `tel`, each applied to the
/// current context.
///
/// Upstream's `newArgsMetaCtx''` also records the *domain's* `ArgInfo` on each
/// meta whenever `eGeneralizeMetas` is `YesGeneralizeVar` — which it is here,
/// since `createGenValues` sets it — so that a `variable A : Set ℓ` generalises
/// `ℓ` at the hiding `A`'s own telescope gave it.
fn new_tel_meta(
    tc: &mut Tc<'_>,
    st: &mut GenState,
    tel: &Telescope,
) -> TCM<(Vec<TermId>, Vec<Option<MetaId>>)> {
    let mut args: Vec<TermId> = Vec::new();
    let mut metas: Vec<Option<MetaId>> = Vec::new();
    for e in &tel.entries {
        // The entry's type, with the metas already made substituted for the
        // earlier binders.
        let dom = *tc.st.terms.dom(e.dom);
        let ty = crate::rules::term::dom_type(tc, e.dom);
        let rho = crate::substitute::parallel_s(
            &mut tc.st.terms,
            &args.iter().rev().copied().collect::<Vec<_>>(),
        );
        let ty = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, ty);
        let (m, v) = crate::meta_vars::new_value_meta(tc, ty)?;
        let info = hide_or_keep_instance(tc.st.terms.arg_info(dom.info));
        st.arg_infos.insert(m, info);
        args.push(v);
        metas.push(Some(m));
    }
    Ok((args, metas))
}

/* -------------------------------------------------------------------------- */
/* The generalisation record type                                             */
/* -------------------------------------------------------------------------- */

struct GenRec {
    name: QNameId,
    con: crate::syntax_internal::ConHeadId,
    fields: Vec<QNameId>,
}

/// `createGenRecordType`: "a not-yet correct record type for the generalized
/// telescope.  It's not yet correct since we haven't computed the telescope
/// yet, and we need the record type to do it."
///
/// Called with the `genTel` binder already dropped from the context, so the
/// record lives in Γ and `genRecTy = Def genRecName (Γ args)`.
fn create_gen_record_type(
    tc: &mut Tc<'_>,
    gen_rec_meta: Type,
    sorted_metas: &[MetaId],
) -> TCM<GenRec> {
    let gen_rec_sort = gen_rec_meta.sort;
    let mut fields: Vec<QNameId> = Vec::with_capacity(sorted_metas.len());
    for &m in sorted_metas {
        let sug = tc
            .st
            .meta_aux(tc.st.meta(m).aux)
            .and_then(|a| a.name_suggestion)
            .map_or_else(String::new, |s| s.as_str().to_string());
        fields.push(fresh_qname(tc, &format!("{GENERALIZED_FIELD_NAME}{sug}")));
    }
    let gen_rec_name = fresh_qname(tc, GENERALIZE_RECORD_NAME);
    let con_name = fresh_qname(tc, GENERALIZE_CONSTRUCTOR_NAME);
    let default_info = common::default_arg_info();
    let con = tc.st.terms.intern_con_head(ConHead {
        name: con_name,
        data_record: DataOrRecord::IsRecord(PatternOrCopattern::CopatternMatching),
        inductive: Induction::Inductive,
        fields: fields
            .iter()
            .map(|f| common::Arg::new(default_info.clone(), *f))
            .collect(),
    });

    // `projIx <- succ . size <$> getContext`.
    let cxt_len = tc.env.context.len();
    let proj_ix = cxt_len + 1;

    // The field projections.  Their types are filled in later
    // (`fillInGenRecordDetails`); what matters now is that each is a
    // `Function` with a `Projection`, so that `Con … [Proj f]` reduces.
    let dummy_ty = dummy_type(tc);
    for &f in &fields {
        let d = Defn::Function(Box::new(FunctionData {
            clauses: Box::new([]),
            compiled: None,
            split_tree: None,
            treeless: None,
            mutual: Some(Box::new([])),
            terminates: Some(true),
            abstr: IsAbstract::ConcreteDef,
            projection: Some(Box::new(Projection {
                orig: Some(f),
                from_type: gen_rec_name,
                index: proj_ix,
            })),
            flags: FunctionFlags::default(),
            ext_lam: None,
            with: None,
            is_kan_op: None,
            opaque: IsOpaque::TransparentDef,
        }));
        let ty = tc.st.terms.promote_ty(dummy_ty);
        crate::rules::data::add_definition(tc, f, ty, common::default_modality(), d);
    }

    // The constructor; its type is filled in later.
    let ty = tc.st.terms.promote_ty(dummy_ty);
    crate::rules::data::add_definition(
        tc,
        con_name,
        ty,
        common::default_modality(),
        Defn::Constructor(Box::new(ConstructorData {
inline: false,
            // `instance Abstract Defn`: `Constructor{conPars = np} -> conPars = np + size tel`.
            n_pars: cxt_len,
            arity: fields.len() as u32,
            src_con: con,
            data_name: gen_rec_name,
            abstr: IsAbstract::ConcreteDef,
            inductive: Induction::Inductive,
            comp: None,
            proj: None,
            forced: Box::new([]),
            erased: None,
            erasure: false,
        })),
    );

    // The record itself.  `recTel` is a dummy of the right length until
    // `fillInGenRecordDetails`.
    let mut dummy_tel = Tele::default();
    for _ in 0..fields.len() {
        let d = crate::rules::term::mk_dom(tc, &default_info, dummy_ty);
        dummy_tel
            .entries
            .push(TeleEntry { name: sym("_"), dom: d });
    }
    // `abstract tel (sort genRecSort)`.  `addConstant` abstracts over the
    // context; `rules::data::add_definition` does not, so it is done here.
    //
    // **Not optional.**  `genRecTy` below is `Def genRecName args` with `args`
    // the whole context, so without the abstraction the head has a non-function
    // type and `equalType genRecTy genRecMeta` fails -- which is exactly what
    // `data Vec (A : Set) : N -> Set` with a generalised index did, reporting
    // `[UnequalTypes]` for a file `agda` accepts.
    let rec_ty = crate::rules::data::sort_as_type(tc, gen_rec_sort);
    let cxt_tel = tc.context_telescope();
    let rec_ty_abs =
        crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &cxt_tel, rec_ty);
    let rec_ty_abs = tc.st.terms.promote_ty(rec_ty_abs);
    crate::rules::data::add_definition(
        tc,
        gen_rec_name,
        rec_ty_abs,
        common::default_modality(),
        Defn::Record(Box::new(RecordData {
// Set to `true` by `check_positivity` only when the policy says
            // the check ran; see `DatatypeData::positivity_checked`.
            positivity_checked: false,
            clause: None,
            con_head: con,
            named_con: false,
            fields: fields
                .iter()
                .map(|f| common::Arg::new(default_info.clone(), *f))
                .collect(),
            tel: dummy_tel,
            mutual: Some(Box::new([])),
            eta_equality: EtaEquality::Specified(true),
            pattern_matching: false,
            induction: None,
            terminates: Some(true),
            abstr: IsAbstract::ConcreteDef,
            comp: None,
        })),
    );

    // "Solve the genRecMeta": `noConstraints $ equalType genRecTy genRecMeta`.
    let args = context_args(tc);
    let t = tc.st.terms.def(Tier::Scratch, gen_rec_name, &args);
    let gen_rec_ty = Type { sort: gen_rec_sort, term: t };
    crate::constraints::no_constraints(tc, |tc| {
        crate::conversion::equal_type(tc, gen_rec_ty, gen_rec_meta)
    })?;

    Ok(GenRec { name: gen_rec_name, con, fields })
}

/// `__DUMMY_TYPE__`.
fn dummy_type(tc: &mut Tc<'_>) -> Type {
    let s = tc.st.terms.dummy_s(Tier::Scratch, sym("generalize"));
    let t = tc
        .st
        .terms
        .dummy(Tier::Scratch, sym("generalize"), &[]);
    Type { sort: s, term: t }
}

/// `fillInGenRecordDetails`: once the telescope is known, give the record, its
/// constructor and its fields their real types.
///
/// ```haskell
/// mkFieldTypes (fld : flds) (ExtendTel ty ftel) =
///     abstract cxtTel (El s $ Pi (defaultDom recTy) (Abs "r" $ unDom ty)) : …
/// conType = fullTel `abstract` raise (size fieldTel) recTy
/// ```
fn fill_in_gen_record_details(
    tc: &mut Tc<'_>,
    rec: &GenRec,
    rec_ty: Type,
    field_tel: &Telescope,
) -> TCM<()> {
    let cxt_tel = hide_and_rel_params(tc, &tc.context_telescope());
    // `fullTel = cxtTel `abstract` fieldTel`
    let mut full_tel = cxt_tel.clone();
    full_tel.entries.extend(field_tel.entries.iter().copied());

    // Field types, from `raise 1 fieldTel` with the record variable in scope.
    let raised = crate::telescope::raise_tele(&mut tc.st.terms, Tier::Scratch, 1, field_tel);
    let mut ftel = raised;
    for &fld in &rec.fields {
        let Some(e) = ftel.entries.first().copied() else {
            return crate::monad::base::impossible();
        };
        let dom_ty = crate::rules::term::dom_type(tc, e.dom);
        let rec_dom = crate::rules::term::mk_dom(tc, &common::default_arg_info(), rec_ty);
        let s = tc.st.terms.pi_sort(
            Tier::Scratch,
            rec_dom,
            rec_ty.sort,
            Abs::abs(sym("r"), dom_ty.sort),
        );
        let body = tc.st.terms.pi(
            Tier::Scratch,
            rec_dom,
            Abs::abs(sym("r"), dom_ty),
        );
        let fty = Type { sort: s, term: body };
        let fty = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &cxt_tel, fty);
        let fty = tc.st.terms.promote_ty(fty);
        set_def_type(tc, fld, fty);
        // `absApp ftel proj` where `proj = Var 0 [Proj ProjSystem fld]`.
        let proj = tc.st.terms.var(
            Tier::Scratch,
            0,
            &[Elim::Proj(common::ProjOrigin::ProjSystem, fld)],
        );
        ftel = tele_abs_app(tc, &ftel, proj);
    }

    // Constructor type.
    let n = field_tel.entries.len() as u32;
    let rt = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, n, rec_ty.term);
    let rho = crate::substitute::raise_s(&mut tc.st.terms, n);
    let rs = crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, rec_ty.sort);
    let con_ty = crate::telescope::tele_pi(
        &mut tc.st.terms,
        Tier::Scratch,
        &full_tel,
        Type { sort: rs, term: rt },
    );
    let con_ty = tc.st.terms.promote_ty(con_ty);
    let con_name = tc.st.terms.con_head(rec.con).name;
    set_def_type(tc, con_name, con_ty);

    // The record telescope: parameters *and* fields.
    set_record_tel(tc, rec.name, full_tel);

    // #7380: the field definitions also get a clause, so that a projection
    // applied to a *neutral* record value still reduces.  Not needed here:
    // `Con … [Proj f]` reduces structurally, and the only values of this record
    // this port ever builds are the `recVal`s `unpack_sub` makes.  Recorded as
    // a deviation rather than silently skipped.
    Ok(())
}

/// `absApp` on a telescope: drop the first binder, substituting `u` for it.
fn tele_abs_app(tc: &mut Tc<'_>, tel: &Telescope, u: TermId) -> Telescope {
    if tel.entries.is_empty() {
        return Tele::default();
    }
    let rest = Tele {
        entries: tel.entries[1..].to_vec(),
    };
    let rho = crate::substitute::singleton_s(&mut tc.st.terms, u);
    crate::substitute::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, rho, &rest)
}

/// `fmap hideAndRelParams <$> getContextTelescope`.
fn hide_and_rel_params(tc: &mut Tc<'_>, tel: &Telescope) -> Telescope {
    let mut out = Tele::default();
    for e in &tel.entries {
        let dom = *tc.st.terms.dom(e.dom);
        let mut info = tc.st.terms.arg_info(dom.info).clone();
        info.hiding = Hiding::Hidden;
        info.modality.relevance = common::Relevance::Relevant(Default::default());
        let ii = tc.st.terms.intern_arg_info(info);
        let d = tc.st.terms.alloc_dom(Tier::Scratch, Dom { info: ii, ..dom });
        out.entries.push(TeleEntry { name: e.name, dom: d });
    }
    out
}

/* -------------------------------------------------------------------------- */
/* computeGeneralization                                                      */
/* -------------------------------------------------------------------------- */

/// `computeGeneralization`.
///
/// Returns the telescope of generalised variables, the `variable` name (if any)
/// each entry came from, and a substitution from that telescope back to the
/// current context — `Γ Δ ⊢ ρ : Γ (r : R)`.
fn compute_generalization(
    tc: &mut Tc<'_>,
    st: &GenState,
    gen_rec_meta: Type,
    meta_lo: usize,
) -> TCM<(Telescope, Vec<Option<QNameId>>, SubstId)> {
    // `mvs = Map.assocs (openMetas allmetas) ++ Map.assocs (solvedMetas allmetas)`,
    // filtered by `isFreshMeta`.  Meta ids are dense and monotone, so "created
    // while checking the problem" is `id >= meta_lo` — which also subsumes
    // issue #4727's checkpoint filter, since a meta created *before* the
    // bracket cannot have an id in range.
    let hi = tc.st.meta_count();
    let mvs: Vec<MetaId> = (meta_lo..hi).map(local_meta_id).collect();

    // `constrainedMetas <- Set.unions <$> mapM (constraintMetas . clValue . theConstraint) cs`
    // over `stAwakeConstraints ++ stSleepingConstraints`.
    let constrained = constrained_metas(tc)?;

    let is_open = |tc: &Tc<'_>, m: MetaId| tc.st.meta(m).instantiation.is_open();
    let is_sort = |tc: &Tc<'_>, m: MetaId| matches!(tc.st.meta(m).judgement, Judgement::IsSort { .. });
    // ```haskell
    // isGeneralizable (x, mv) = Map.member x nameMap ||
    //                           not (isConstrained x) && NoGeneralize /= unArg (miGeneralizable (mvInfo mv))
    // ```
    //
    // Upstream's note: "Always generalize named metas even if they are
    // constrained.  We freeze them so they won't be instantiated by the
    // constraint, and we do want the nice error from checking the constraint
    // after generalization.  See #3276."
    let is_generalizable = |tc: &Tc<'_>, m: MetaId| {
        st.name_map.contains_key(&m)
            || (!constrained.contains(&m) && tc.st.meta(m).info.generalizable)
    };

    let mut generalizable_open: Vec<MetaId> = Vec::new();
    let mut generalizable_closed: Vec<MetaId> = Vec::new();
    let mut open_sort_metas: Vec<MetaId> = Vec::new();
    let mut nongeneralizable_open: Vec<MetaId> = Vec::new();
    for &m in &mvs {
        if is_generalizable(tc, m) {
            if is_open(tc, m) {
                if is_sort(tc, m) {
                    open_sort_metas.push(m);
                } else {
                    generalizable_open.push(m);
                }
            } else {
                generalizable_closed.push(m);
            }
        } else if is_open(tc, m) {
            nongeneralizable_open.push(m);
        }
    }

    // Issue 3301: we can't generalize over sorts.  Upstream emits
    // `CantGeneralizeOverSorts` and carries on into the pruning path; this port
    // has no pruning, so it refuses rather than produce a telescope whose
    // dependencies the unsolved sort meta does not respect.
    if !open_sort_metas.is_empty() {
        return Err(TCErr::NotImplemented(
            "generalisation over a sort metavariable \
             (Generalize.hs CantGeneralizeOverSorts, needs pruneUnsolvedMetas)",
        ));
    }

    // "Any meta in the solution of a generalizable meta should be generalized
    // over (if possible)."
    let cp = tc.env.current_checkpoint;
    let mut inherited: FxHashSet<MetaId> = FxHashSet::default();
    for &x in &generalizable_closed {
        let MetaInstantiation::InstV(id) = tc.st.meta(x).instantiation.clone() else {
            return crate::monad::base::impossible();
        };
        let body = tc.st.instantiation(id).body.get();
        let body = instantiate_full(tc, body)?;
        let mut ms: Vec<MetaId> = Vec::new();
        crate::meta_vars::all_metas_in(tc, body, &mut ms);
        for m in ms {
            if can_generalize(tc, cp, m)? {
                inherited.insert(m);
            }
        }
    }

    let (also_generalize, really_dont): (Vec<MetaId>, Vec<MetaId>) = nongeneralizable_open
        .iter()
        .partition(|m| inherited.contains(m));
    let mut generalize_over = generalizable_open.clone();
    generalize_over.extend(also_generalize.iter().copied());
    let gen_set: FxHashSet<MetaId> = generalize_over.iter().copied().collect();

    // "Sort metas in dependency order.  Include open metas that we are not
    // generalizing over, since they will need to be pruned appropriately."
    let mut to_sort = generalize_over.clone();
    to_sort.extend(really_dont.iter().copied());
    let Some(all_sorted) = dependency_sort_metas(tc, &to_sort)? else {
        return Err(TCErr::NotImplemented(
            "cyclic dependency between generalisable variables \
             (Generalize.hs GeneralizeCyclicDependency)",
        ));
    };
    let sorted: Vec<MetaId> = all_sorted
        .iter()
        .copied()
        .filter(|m| gen_set.contains(m))
        .collect();

    // `pruneUnsolvedMetas` runs iff some meta in `allSortedMetas` is not
    // generalised: those metas keep a dependency on the record variable that
    // is about to disappear, and are re-homed after the telescope is built
    // (see [`prune_unsolved_metas`]).
    let ungeneralised: Vec<MetaId> = all_sorted
        .iter()
        .copied()
        .filter(|m| !gen_set.contains(m))
        .collect();

    // Create the pre-record type, one context level out.
    let rec = drop_cxt(tc, |tc| create_gen_record_type(tc, gen_rec_meta, &sorted))?;

    // "Solve the generalizable metas.  Each generalizable meta is solved by
    // projecting the corresponding field from the genTel record."
    let inst_tel = context_inst_tel(tc);
    for (&m, &fld) in sorted.iter().zip(rec.fields.iter()) {
        // "m should not be instantiated, but if we don't check constraints
        // properly it could be (#3666 and #3667).  Fail hard instead of
        // generating bogus types."
        if crate::meta_vars::is_instantiated_meta(tc, m)?.is_some() {
            return crate::monad::base::impossible();
        }
        let v = tc.st.terms.var(
            Tier::Scratch,
            0,
            &[Elim::Proj(common::ProjOrigin::ProjSystem, fld)],
        );
        // A named `variable`'s meta was frozen in `create_gen_value`; solving it
        // here is the one assignment that is meant to happen.
        tc.st
            .set_frozen(m, crate::monad::base::Frozen::Instantiable);
        crate::meta_vars::assign_term(tc, m, &inst_tel, v)?;
    }

    // Record the named variables in the telescope.
    let tel_names: Vec<Option<QNameId>> =
        sorted.iter().map(|m| st.name_map.get(m).copied()).collect();

    // Build the telescope of generalised metas.
    let n_ctx = tc.env.context.len() as usize;
    let mut tele_types: Vec<(ArgInfo, Symbol, Type)> = Vec::with_capacity(sorted.len());
    for &m in &sorted {
        let mut info = hide_or_keep_instance(
            st.arg_infos
                .get(&m)
                .unwrap_or(&common::default_arg_info()),
        );
        info.origin = Origin::Generalization;
        let tt = crate::meta_vars::meta_teletype(tc, m);
        if tt.tel.entries.len() < n_ctx {
            return Err(TCErr::NotImplemented(
                "generalising a metavariable created in a shorter context \
                 (Generalize.hs mvPermutation)",
            ));
        }
        // `piApplyM t $ permute (takeP (length args) perm) args` with the
        // identity permutation and `args = getContextArgs`: applying a
        // `telePi Γ Δ A` to the identity spine of Γ is exactly `telePi Δ A`,
        // and this port's meta types are already stored in that split form.
        let rest = Tele {
            entries: tt.tel.entries[n_ctx..].to_vec(),
        };
        let ty = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &rest, tt.ty);
        let ty = instantiate_full_ty(tc, ty)?;
        let sug = tc
            .st
            .meta_aux(tc.st.meta(m).aux)
            .and_then(|a| a.name_suggestion)
            .unwrap_or_else(|| sym("_"));
        tele_types.push((info, sug, ty));
    }
    let gen_tel = build_generalize_tel(tc, rec.con, &tele_types);

    // Fill in the missing details of the telescope record.
    drop_cxt(tc, |tc| {
        fill_in_gen_record_details(tc, &rec, gen_rec_meta, &gen_tel)
    })?;

    let infos: Vec<ArgInfo> = tele_types.iter().map(|(i, _, _)| i.clone()).collect();
    let sub = unpack_sub(tc, rec.con, &infos, tele_types.len() as u32);
    let gen_tel = instantiate_full_tele(tc, &gen_tel)?;
    prune_unsolved_metas(tc, &rec, &gen_tel, sub, &ungeneralised)?;
    Ok((gen_tel, tel_names, sub))
}

/// `pruneUnsolvedMetas genRecName genRecCon genTel genRecFields … metas`:
/// re-home every unsolved meta that is **not** generalised so that it no
/// longer depends on the record variable `r : GenRec`.
///
/// ```haskell
/// pruneMeta _Θ x = … enterClosure mv $ \ _ -> whenJustM (findGenRec mv) $ \ i -> do
///   --   Γ (r : GenTel) Δ ⊢ x : A      the meta to prune
///   --   Γ Θγ Δσ                      the context of the fresh meta
///   (y, u) <- newMetaFromOld mv ρ Aρ
///   instantiate x := u ρ⁻¹           -- i.e. y with r's fields for Θ
/// ```
///
/// # Deviation from the Haskell original
///
/// This port's metas are closed teletypes rather than closures, so "the
/// context of x" is its own telescope `Γ (r : GenRec) Δ`, `findGenRec` is the
/// position of `r` in it (the length of the context the generalisation runs
/// in), and `x := λ Γ r Δ → y Γ (r .f₁) … (r .fₙ) Δ` is an ordinary
/// assignment.  Two cases are refused rather than guessed:
///
/// * `prePrune` (issue #3672b): a generalised field whose *type* mentions
///   `x`, which upstream first strengthens out of `Δ`.
/// * a meta that is not open (a blocked term or a postponed problem):
///   upstream leaves a blocked term alone, and a postponed problem here would
///   be re-checked in a context that no longer exists.
fn prune_unsolved_metas(
    tc: &mut Tc<'_>,
    rec: &GenRec,
    gen_tel: &Telescope,
    sub: SubstId,
    metas: &[MetaId],
) -> TCM<()> {
    if metas.is_empty() {
        return Ok(());
    }
    let n_ctx = tc.env.context.len() as usize; // |Γ| + 1: `r` is innermost
    let mut in_gen_tel: FxHashSet<MetaId> = FxHashSet::default();
    for e in &gen_tel.entries {
        let ty = tc.st.terms.dom(e.dom).as_type();
        all_metas_deep_ty(tc, ty, &mut in_gen_tel);
    }
    for &x in metas {
        if !matches!(tc.st.meta(x).instantiation, MetaInstantiation::OpenMeta(_)) {
            if crate::meta_vars::is_instantiated_meta(tc, x)?.is_some() {
                continue;
            }
            return Err(TCErr::NotImplemented(
                "pruneUnsolvedMetas on a blocked term or postponed problem \
                 (Generalize.hs pruneUnsolvedMetas)",
            ));
        }
        if in_gen_tel.contains(&x) {
            return Err(TCErr::NotImplemented(
                "a generalised variable whose type mentions an unsolved \
                 non-generalised meta (Generalize.hs prePrune, issue #3672b)",
            ));
        }
        let tt = crate::meta_vars::meta_teletype(tc, x);
        // `findGenRec`: no `r` in scope means nothing to prune.
        if tt.tel.len() < n_ctx {
            continue;
        }
        let gamma = &tt.tel.entries[..n_ctx - 1];
        let delta = Tele { entries: tt.tel.entries[n_ctx..].to_vec() };
        let i = delta.len() as u32;
        // `Γ Θ ⊢ σ : Γ (r : GenRec)`; `Δσ`, and `Aσ` lifted over `Δ`.
        let delta_s = crate::substitute::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, sub, &delta);
        let rho = crate::substitute::lift_s(&mut tc.st.terms, i, sub);
        let a_s = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, tt.ty);
        let mut new_tel = Tele::empty();
        for e in gamma.iter().chain(gen_tel.entries.iter()).chain(delta_s.entries.iter()) {
            new_tel.entries.push(e.clone());
        }
        let judgement = match &tc.st.meta(x).judgement {
            crate::monad::base::Judgement::HasType { cmp, .. } => crate::monad::base::Judgement::HasType {
                cmp: *cmp,
                ty: crate::telescope::Teletype { tel: new_tel.clone(), ty: a_s },
            },
            crate::monad::base::Judgement::IsSort { .. } => crate::monad::base::Judgement::IsSort {
                ty: crate::telescope::Teletype { tel: new_tel.clone(), ty: a_s },
            },
        };
        let kind = match tc.st.meta(x).instantiation {
            MetaInstantiation::OpenMeta(k) => k,
            _ => return crate::monad::base::impossible(),
        };
        // `newMetaFromOld`, in the context `Γ Θ Δσ` it lives in, so that its
        // closure information agrees with its teletype.
        let mut outer = tc.env.context.entries_inner_first();
        outer.remove(0);
        let mut cx = Context::empty();
        for e in outer.iter().rev() {
            cx.push(*e);
        }
        for e in gen_tel.entries.iter().chain(delta_s.entries.iter()) {
            cx.push(CxEntry { name: e.name, dom: e.dom });
        }
        let raise = crate::substitute::raise_s(&mut tc.st.terms, delta_s.len() as u32);
        let d = crate::substitute::compose_subst(&mut tc.st.terms, Tier::Scratch, raise, sub);
        let cp = tc.st.new_checkpoint(tc.env.current_checkpoint, d);
        let y = tc.scoped(
            |env| {
                env.context = cx;
                env.current_checkpoint = cp;
            },
            |tc| crate::meta_vars::new_meta_with(tc, judgement, kind, MetaInstantiation::OpenMeta(kind)),
        )?;
        // `x := λ Γ r Δ → y Γ (r .f₁) … (r .fₙ) Δ`, in `x`'s own telescope.
        let len = tt.tel.len() as u32;
        let mut es: Vec<Elim> = Vec::with_capacity(new_tel.len());
        for (j, e) in gamma.iter().enumerate() {
            let info = tc.st.terms.dom(e.dom).info;
            es.push(Elim::Apply(info, tc.st.terms.var(Tier::Scratch, len - 1 - j as u32, &[])));
        }
        for (e, &fld) in gen_tel.entries.iter().zip(rec.fields.iter()) {
            let info = tc.st.terms.dom(e.dom).info;
            let r = tc.st.terms.var(
                Tier::Scratch,
                i,
                &[Elim::Proj(common::ProjOrigin::ProjSystem, fld)],
            );
            es.push(Elim::Apply(info, r));
        }
        for (k, e) in delta.entries.iter().enumerate() {
            let info = tc.st.terms.dom(e.dom).info;
            es.push(Elim::Apply(info, tc.st.terms.var(Tier::Scratch, i - 1 - k as u32, &[])));
        }
        let body = match kind {
            crate::monad::base::MetaKind::Sort => {
                let s = tc.st.terms.meta_s(Tier::Scratch, y, &es);
                tc.st.terms.sort_term(Tier::Scratch, s)
            }
            _ => tc.st.terms.meta_v(Tier::Scratch, y, &es),
        };
        let inst_tel = crate::meta_vars::tele_to_args(tc, &tt.tel);
        crate::meta_vars::assign_term(tc, x, &inst_tel, body)?;
    }
    Ok(())
}

/// `canGeneralize`: may the meta `x` be generalised over?
///
/// ```haskell
/// case (msub, mvPermutation mv) of
///   (Just IdS,        Perm m xs) -> xs == [0 .. m - 1]
///   (Just (Wk n IdS), Perm m xs) -> xs == [0 .. m - n - 1]
///   _                            -> False
/// ```
///
/// "We can only generalize if the metavariable takes the context variables of
/// the current context as arguments."
fn can_generalize(tc: &mut Tc<'_>, cp: CheckpointId, x: MetaId) -> TCM<bool> {
    let mv_cp = tc.st.meta(x).info.checkpoint;
    // `enterClosure mv $ \_ -> checkpointSubstitution' cp`.
    let Some(sub) = tc
        .st
        .checkpoints
        .substitution_from(&mut tc.st.terms, Tier::Scratch, cp, mv_cp)
    else {
        return Ok(false);
    };
    // A `None` permutation is the identity, which is what both arms want.
    if tc
        .st
        .meta_aux(tc.st.meta(x).aux)
        .and_then(|a| a.permutation.clone())
        .is_some()
    {
        return Ok(false);
    }
    Ok(match tc.st.terms.subst(sub) {
        Subst::IdS => true,
        Subst::Wk { tail, .. } => tail == SubstId::ID,
        _ => false,
    })
}

/* -------------------------------------------------------------------------- */
/* The entry points                                                           */
/* -------------------------------------------------------------------------- */

/// `withGenRecVar`: "add a placeholder variable that will be substituted with a
/// record value packing up all the generalized variables".
///
/// The meta type is in `Set₀`.  Upstream: "It won't necessarily fit in Set₀,
/// but since it's only used locally the sort shouldn't matter.  Another option
/// would be to put it in Setω, which is a bit more honest, but this leads to
/// performance problems (see #3306)."
fn with_gen_rec_var<R>(
    tc: &mut Tc<'_>,
    k: impl FnOnce(&mut Tc<'_>, Type) -> TCM<R>,
) -> TCM<R> {
    let l0 = tc.st.terms.closed_level(Tier::Scratch, 0);
    let s0 = tc.st.terms.univ_sort(Tier::Scratch, crate::syntax_internal::Univ::UType, l0);
    let ty_of = crate::rules::data::sort_as_type(tc, s0);
    let (_, v) = crate::meta_vars::new_value_meta(tc, ty_of)?;
    let gen_rec_meta = Type { sort: s0, term: v };
    let d = crate::rules::term::mk_dom(tc, &common::default_arg_info(), gen_rec_meta);
    // `crate::rules::add_context_var`, **not** `Tc::add_context`: the elaborator
    // resolves an `A.Var` through the parallel `VarStack`, so a context entry
    // pushed without one shifts every de Bruijn index the type-checking action
    // computes.  With `Tc::add_context` here, `module M (A : Set) where postulate
    // f : P n -> A` read `A` as the `genTel` variable and reported
    // `[UnequalTerms]` for a file `agda` accepts.  The binder has no abstract
    // name, which is right: nothing may refer to `genTel` by name.
    crate::rules::add_context_var(
        tc,
        None,
        CxEntry { name: sym("genTel"), dom: d },
        |tc| k(tc, gen_rec_meta),
    )
}

/// `generalizeType`: check `action` in a context where the named `variable`s
/// are metas, then abstract the result over them.
///
/// `names` must be sorted by range — `createGenValues`'s
/// `sortBy (compare `on` getRange)` — because that order is what the dependency
/// sort falls back on when two variables do not depend on each other.
pub fn generalize_type(
    tc: &mut Tc<'_>,
    names: &[QNameId],
    action: impl FnOnce(&mut Tc<'_>) -> TCM<Type>,
) -> TCM<(Vec<Option<QNameId>>, Type)> {
    let (ns, t, ()) = generalize_type_(tc, names, |tc| Ok((action(tc)?, ())))?;
    Ok((ns, t))
}

/// `generalizeType'`: [`generalize_type`], letting the action return more.
pub fn generalize_type_<A>(
    tc: &mut Tc<'_>,
    names: &[QNameId],
    action: impl FnOnce(&mut Tc<'_>) -> TCM<(Type, A)>,
) -> TCM<(Vec<Option<QNameId>>, Type, A)> {
    with_gen_rec_var(tc, |tc, gen_rec_meta| {
        let mut st = GenState::default();
        let meta_lo = tc.st.meta_count();
        let genvals = create_gen_values(tc, &mut st, names)?;
        // `locallyTC eGeneralizedVars (const genvals) typecheckAction`.
        //
        // `eGeneralizeMetas` is *not* set here: upstream sets
        // `YesGeneralizeMeta` only around the type of a `variable`
        // declaration (`checkGeneralize`, `Rules/Decl.hs:576`, this port's
        // `rules::decl` caller), never for `A.Generalized` in `isType_`.
        // Setting it here generalised the `_` of `s : (A : Type ℓ) → Type _`
        // into a second level binder, which the clause `s A = A` could then
        // not meet (`Cubical.Foundations.Prelude`'s `singlP`).
        let (t, userdata) = tc.scoped(
            |e| {
                let cold = std::rc::Rc::make_mut(&mut e.cold);
                cold.generalized_vars = Some(std::rc::Rc::new(genvals));
            },
            action,
        )?;
        let (gen_tel, gen_tel_names, sub) =
            compute_generalization(tc, &st, gen_rec_meta, meta_lo)?;
        // `t' <- abstract genTel . applySubst sub <$> instantiateFull t`
        let t = instantiate_full_ty(tc, t)?;
        let t = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, sub, t);
        let t = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &gen_tel, t);
        Ok((gen_tel_names, t, userdata))
    })
}

/// What [`generalize_telescope`]'s type-checking action hands back from inside
/// the checked telescope: the telescope `Θ` itself (in `Γ (r : R)`) and the
/// name-stack entries of its binders, outermost first.
pub struct CheckedTel {
    tel: Telescope,
    vars: Vec<crate::rules::VarEntry>,
}

/// The continuation [`generalize_telescope`]'s type-checking action must call
/// *inside* the telescope it checks: it reads `Θ` off the context.
pub fn capture_checked_tel(tc: &mut Tc<'_>, outer_len: u32, outer_bound: u32) -> TCM<CheckedTel> {
    let n = (tc.env.context.len() - outer_len) as usize;
    let inner = tc.env.context.entries_inner_first();
    let mut tel = Telescope::empty();
    for e in inner[..n].iter().rev() {
        tel.entries.push(crate::syntax_internal::TeleEntry { name: e.name, dom: e.dom });
    }
    let mut vars = Vec::new();
    let mut cur = tc.env.vars.clone();
    while let Some(node) = cur {
        if node.bound <= outer_bound && !matches!(node.entry, crate::rules::VarEntry::Let { .. }) {
            break;
        }
        if matches!(node.entry, crate::rules::VarEntry::Let { .. }) {
            // `letbinds' <- applySubst (liftS (size tel) sub) <$> instantiateFull
            // letbinds` (#3470): a `let` in a module telescope has to be carried
            // across the context change, which is not ported.
            return Err(TCErr::NotImplemented(
                "a `let` binding in a module telescope that generalises \
                 (Generalize.hs generalizeTelescope's letbinds', issue #3470)",
            ));
        }
        vars.push(node.entry.clone());
        cur = node.parent.clone();
    }
    vars.reverse();
    if vars.len() != n {
        return crate::monad::base::impossible();
    }
    Ok(CheckedTel { tel, vars })
}

/// `generalizeTelescope vars typecheckAction ret`.
///
/// ```haskell
/// generalizeTelescope vars typecheckAction ret = withGenRecVar $ \ genRecMeta -> do
///   ((cxtNames, tel, letbinds, anons), namedMetas, allmetas) <-
///     createMetasAndTypeCheck s $ typecheckAction $ \ tel -> …
///   (genTel, genTelNames, sub) <- computeGeneralization genRecMeta namedMetas allmetas
///   let boundVar q = fromMaybe __IMPOSSIBLE__ $ Map.lookup q vars
///       genTelVars = (map . fmap) boundVar genTelNames
///   tel' <- applySubst sub <$> instantiateFull tel
///   …
///   -- Γ (r : R) ⊢ Θ;  Γ ⊢ Δ = genTel;  Γ Δ ⊢ ρ : Γ (r : R);  Γ ⊢ Δ Θρ
///   updateContext sub (cxPrepend genTelCxt . cxDrop 1) $
///     updateContext (raiseS (size tel')) (cxPrepend newTelCxt) $
///       … ret genTelVars $ abstract genTel tel'
/// ```
///
/// The two `updateContext`s are one context switch here: `Γ (r : R) ↦
/// Γ Δ Θρ`, with a single checkpoint whose substitution is
/// `raiseS |Θρ| ∘ ρ`.  The name stack follows: the `genTel` placeholder's
/// entry is dropped, `Δ`'s binders get the abstract names the scope checker
/// bound for them (`vars`), and `Θ`'s keep their own.
///
/// # Deviations from the Haskell original
///
/// * `let` bindings in the telescope are refused (see
///   [`capture_checked_tel`]) rather than carried across.
/// * Anonymous modules created while checking the telescope (#6670, #6916:
///   module applications in it) are not re-registered; `check_telescope` has
///   no module-application binder, so there are none to carry.
/// * `ret` receives the generalised binders' name ids (`genTelVars`) but not
///   the telescope: `Δ Θρ` is the top of the context by construction, and the
///   callers read it back from there.
pub fn generalize_telescope<R>(
    tc: &mut Tc<'_>,
    names: &[QNameId],
    vars: &std::collections::BTreeMap<agda_syntax::abstract_syntax::name::QName, agda_syntax::abstract_syntax::name::Name>,
    typecheck_action: impl FnOnce(&mut Tc<'_>) -> TCM<CheckedTel>,
    ret: impl FnOnce(&mut Tc<'_>, &[Option<agda_syntax::abstract_syntax::name::NameId>]) -> TCM<R>,
) -> TCM<R> {
    if vars.is_empty() {
        return Err(TCErr::NotImplemented(
            "generalize_telescope with no variables (the caller checks the telescope directly)",
        ));
    }
    with_gen_rec_var(tc, |tc, gen_rec_meta| {
        let mut st = GenState::default();
        let meta_lo = tc.st.meta_count();
        let genvals = create_gen_values(tc, &mut st, names)?;
        // As in [`generalize_type_`]: `eGeneralizedVars` only.
        let checked = tc.scoped(
            |e| {
                let cold = std::rc::Rc::make_mut(&mut e.cold);
                cold.generalized_vars = Some(std::rc::Rc::new(genvals));
            },
            typecheck_action,
        )?;
        let (gen_tel, gen_tel_names, sub) =
            compute_generalization(tc, &st, gen_rec_meta, meta_lo)?;
        // `tel' <- applySubst sub <$> instantiateFull tel`.
        let tel = instantiate_full_tele(tc, &checked.tel)?;
        let tel2 = crate::substitute::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, sub, &tel);

        // The new context `Γ Δ Θρ`: `cxDrop 1` removes `(r : R)`.
        let mut outer = tc.env.context.entries_inner_first();
        if outer.is_empty() {
            return crate::monad::base::impossible();
        }
        outer.remove(0);
        let mut cx = Context::empty();
        for e in outer.iter().rev() {
            cx.push(*e);
        }
        let mut vs = tc.env.vars.as_ref().and_then(|v| v.parent.clone());
        let mut gen_ids: Vec<Option<agda_syntax::abstract_syntax::name::NameId>> = Vec::new();
        for (e, q) in gen_tel.entries.iter().zip(gen_tel_names.iter()) {
            cx.push(CxEntry { name: e.name, dom: e.dom });
            // `boundVar q = fromMaybe __IMPOSSIBLE__ $ Map.lookup q vars`; an
            // unnamed entry (a generalised *meta*) has no source name.
            let name = match q {
                Some(q) => {
                    let qn = tc.st.terms.qname(*q).clone();
                    match vars.get(&qn) {
                        Some(n) => Some(n.id),
                        None => return crate::monad::base::impossible(),
                    }
                }
                None => None,
            };
            gen_ids.push(name);
            let modality = {
                let info = tc.st.terms.dom(e.dom).info;
                tc.st.terms.arg_info(info).modality.clone()
            };
            vs = Some(crate::rules::VarStack::push(
                &vs,
                crate::rules::VarEntry::Bound { name, modality },
            ));
        }
        for (e, v) in tel2.entries.iter().zip(checked.vars.into_iter()) {
            cx.push(CxEntry { name: e.name, dom: e.dom });
            vs = Some(crate::rules::VarStack::push(&vs, v));
        }
        let raise = crate::substitute::raise_s(&mut tc.st.terms, tel2.len() as u32);
        let delta = crate::substitute::compose_subst(&mut tc.st.terms, Tier::Scratch, raise, sub);
        let cp = tc.st.new_checkpoint(tc.env.current_checkpoint, delta);
        tc.scoped(
            |env| {
                env.context = cx;
                env.current_checkpoint = cp;
                env.vars = vs;
            },
            |tc| ret(tc, &gen_ids),
        )
    })
}

/// `inferDef`'s `GeneralizableVar{}` arm.
///
/// ```haskell
/// val <- fromMaybe __IMPOSSIBLE__ <$> viewTC (eGeneralizedVars . key x)
/// sub <- checkpointSubstitution (genvalCheckpoint val)
/// let (v, t) = applySubst sub (genvalTerm val, genvalType val)
/// ```
///
/// The `None` case is *not* `__IMPOSSIBLE__` here: upstream can only get here
/// with the variable in the map because its scope checker put the name in the
/// `A.Generalized` set that opened the bracket.  This port refuses instead, so
/// that a generalisable variable reaching a position no bracket covers is a
/// rejection rather than a wrong answer.
pub fn generalized_var(tc: &mut Tc<'_>, x: QNameId) -> TCM<(TermId, Type)> {
    let Some(val) = tc
        .env
        .cold
        .generalized_vars
        .as_ref()
        .and_then(|m| m.get(&x).cloned())
    else {
        if crate::monad::base::debug_constraints_enabled() {
            let q = tc.st.terms.qname(x).clone();
            eprintln!("[generalize] ungeneralised variable {q:?}");
        }
        return Err(TCErr::NotImplemented(
            "a generalisable variable used where nothing generalises it \
             (Generalize.hs eGeneralizedVars)",
        ));
    };
    let sub = tc.checkpoint_substitution(val.checkpoint)?;
    let v = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sub, val.term);
    let t = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, sub, val.ty);
    Ok((v, t))
}

/* -------------------------------------------------------------------------- */
/* Small adapters                                                             */
/* -------------------------------------------------------------------------- */

fn sym(s: &str) -> Symbol {
    Symbol::from(s)
}

/// The `MetaId` of the `i`th local meta.  Ids are dense and monotone (see
/// [`crate::monad::state::MetaStore`]), which is what makes "the metas this
/// bracket created" a range.
fn local_meta_id(i: usize) -> MetaId {
    MetaId::new(
        i as u64,
        agda_syntax::top_level_module_name::ModuleNameHash::NONE,
    )
}

/// `modifyGlobalDefinition q $ \d -> d { defType = ty }`.
fn set_def_type(tc: &mut Tc<'_>, q: QNameId, ty: crate::syntax_internal::Persistent<Type>) {
    if let Some(d) = tc.st.def_id(q) {
        tc.st.patch_defn(d, crate::monad::state::DefnPatch::DefType(ty));
    }
}

/// `modifyGlobalDefinition name $ set (lensTheDef . lensRecord . lensRecTel) tel`.
fn set_record_tel(tc: &mut Tc<'_>, q: QNameId, tel: Telescope) {
    if let Some(d) = tc.st.def_id(q) {
        tc.st.patch_defn(d, crate::monad::state::DefnPatch::RecTel(tel));
    }
}


/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
mod tests {
    use super::*;

    fn m(i: u64) -> MetaId {
        local_meta_id(i as usize)
    }

    /// Build a `deps` map from `(node, [nodes that must come before it])`.
    fn graph(edges: &[(u64, &[u64])]) -> (Vec<MetaId>, FxHashMap<MetaId, FxHashSet<MetaId>>) {
        let mut deps: FxHashMap<MetaId, FxHashSet<MetaId>> = FxHashMap::default();
        let mut nodes: Vec<MetaId> = Vec::new();
        for (a, bs) in edges {
            nodes.push(m(*a));
            deps.insert(m(*a), bs.iter().map(|b| m(*b)).collect());
        }
        nodes.sort_unstable();
        (nodes, deps)
    }

    fn sorted(edges: &[(u64, &[u64])]) -> Option<Vec<u64>> {
        let (nodes, mut deps) = graph(edges);
        top_sort(&nodes, &mut deps).map(|v| v.into_iter().map(|x| x.id).collect())
    }

    /// With no edges the sort is the identity on the (ascending) input.
    ///
    /// This is the property `createGenValues`' `sortBy (compare `on` getRange)`
    /// leans on: two independent `variable`s keep the order they were written
    /// in (issue #3354).
    #[test]
    fn an_edgeless_graph_is_left_alone() {
        assert_eq!(sorted(&[(0, &[]), (1, &[]), (2, &[])]), Some(vec![0, 1, 2]));
    }

    /// `variable A : Set; n : N; xs : Vec A n` — `xs` depends on both, `n` on
    /// neither, so the answer is the order they were declared in.
    #[test]
    fn the_vec_example_sorts_to_a_n_xs() {
        assert_eq!(
            sorted(&[(0, &[]), (1, &[]), (2, &[0, 1][..])]),
            Some(vec![0, 1, 2])
        );
    }

    /// The case the sort exists for: a dependency that runs *backwards* along
    /// the input order has to move its target left.
    ///
    /// `A` is created last but `xs`'s type mentions it, so `A` must come first.
    #[test]
    fn a_backwards_dependency_moves_its_target_left() {
        // 0 = xs, needs 2 = A; 1 = n, independent.
        assert_eq!(
            sorted(&[(0, &[2][..]), (1, &[]), (2, &[])]),
            Some(vec![2, 0, 1])
        );
    }

    /// Issue #4253: the *direct* edges are not enough.
    ///
    /// `0` needs `1`, `1` needs `2`, and nothing says directly that `0` needs
    /// `2`.  Without the transitive closure the insertion sort can leave `2`
    /// after `0`.
    #[test]
    fn the_transitive_closure_is_not_optional() {
        let out = sorted(&[(0, &[1][..]), (1, &[2][..]), (2, &[])]).unwrap();
        let pos = |x: u64| out.iter().position(|y| *y == x).unwrap();
        assert!(pos(2) < pos(1), "{out:?}");
        assert!(pos(1) < pos(0), "{out:?}");
    }

    /// A cycle has no order, and saying so is the whole point: upstream turns
    /// this `Nothing` into `GeneralizeCyclicDependency`.
    #[test]
    fn a_cycle_has_no_topological_order() {
        assert_eq!(sorted(&[(0, &[1][..]), (1, &[0][..])]), None);
        // …including one that only closes transitively.
        assert_eq!(sorted(&[(0, &[1][..]), (1, &[2][..]), (2, &[0][..])]), None);
    }

    /// Every output is a permutation of the input, and every edge is respected.
    /// Checked on a fan-in/fan-out graph that no other test covers.
    #[test]
    fn the_output_is_a_permutation_respecting_every_edge() {
        let edges: &[(u64, &[u64])] = &[
            (0, &[3, 4][..]),
            (1, &[3][..]),
            (2, &[][..]),
            (3, &[5][..]),
            (4, &[5][..]),
            (5, &[][..]),
        ];
        let out = sorted(edges).unwrap();
        let mut s = out.clone();
        s.sort_unstable();
        assert_eq!(s, vec![0, 1, 2, 3, 4, 5], "not a permutation: {out:?}");
        let pos = |x: u64| out.iter().position(|y| *y == x).unwrap();
        for (a, bs) in edges {
            for b in *bs {
                assert!(pos(*b) < pos(*a), "edge {b} -> {a} violated in {out:?}");
            }
        }
    }

    /// `unpackSub`'s arity bookkeeping, the part that can be checked without a
    /// signature: `i` field variables and `ar - i` dummies, and the tail is
    /// `Wk i IdS`.
    ///
    /// Getting this wrong is not a type error, it is a term that projects a
    /// field out of a record value whose *other* fields are `__DUMMY_TERM__` —
    /// which is sound only because the dependency sort guarantees that the
    /// `i`th type mentions no field past `i`.
    #[test]
    fn unpack_sub_pads_with_dummies_past_the_defined_fields() {
        use crate::monad::state::TCState;
        let mut st = TCState::new();
        let mut tc = Tc::new(&mut st);
        let q = fresh_qname(&mut tc, "C");
        let con = tc.st.terms.intern_con_head(ConHead {
            name: q,
            data_record: DataOrRecord::IsRecord(PatternOrCopattern::CopatternMatching),
            inductive: Induction::Inductive,
            fields: Box::new([]),
        });
        let infos = vec![common::default_arg_info(); 3];
        let rho = unpack_sub(&mut tc, con, &infos, 2);
        let Subst::Cons { terms, tail } = tc.st.terms.subst(rho) else {
            panic!("unpackSub must be `recVal :# …`")
        };
        assert_eq!(terms.len, 1, "one cons cell, the record value");
        let head = tc.st.terms.subst_run(terms)[0];
        // `Wk 2 IdS`.
        match tc.st.terms.subst(tail) {
            Subst::Wk { n, tail } => {
                assert_eq!(n, 2);
                assert_eq!(tail, SubstId::ID);
            }
            s => panic!("tail should be `Wk 2 IdS`, got {s:?}"),
        }
        let Term::Con(c, _, _) = tc.st.terms.term(head) else {
            panic!("head should be the record constructor")
        };
        assert_eq!(c, con);
        let spine: Vec<Elim> = tc.st.terms.spine(head).to_vec();
        assert_eq!(spine.len(), 3, "one argument per field");
        // `[var 1, var 0, __DUMMY_TERM__]`.
        let arg = |e: &Elim| match e {
            Elim::Apply(_, t) => *t,
            _ => panic!("unpackSub builds only `Apply` elims"),
        };
        assert!(matches!(tc.st.terms.term(arg(&spine[0])), Term::Var(1, _)));
        assert!(matches!(tc.st.terms.term(arg(&spine[1])), Term::Var(0, _)));
        assert!(matches!(tc.st.terms.term(arg(&spine[2])), Term::Dummy(..)));
    }

    /// `hideExplicit` and `hideOrKeepInstance` differ on exactly one input, and
    /// that input is what decides whether a generalised binder is `{x}` or
    /// `⦃ x ⦄`.
    #[test]
    fn hiding_is_forced_but_an_instance_argument_is_kept() {
        let mut i = common::default_arg_info();
        assert_eq!(i.hiding, Hiding::NotHidden);
        assert_eq!(hide_explicit(&i).hiding, Hiding::Hidden);
        assert_eq!(hide_or_keep_instance(&i).hiding, Hiding::Hidden);

        i.hiding = Hiding::Hidden;
        assert_eq!(hide_explicit(&i).hiding, Hiding::Hidden);
        assert_eq!(hide_or_keep_instance(&i).hiding, Hiding::Hidden);

        let inst = Hiding::Instance(Default::default());
        i.hiding = inst;
        assert_eq!(hide_explicit(&i).hiding, inst);
        assert_eq!(hide_or_keep_instance(&i).hiding, inst);
    }
}
