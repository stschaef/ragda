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
//! `CantGeneralizeOverSorts` (`#3301`) is raised as upstream raises it, a
//! *warning* followed by pruning ([`cant_generalize_over_sorts`]).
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
    Abs, ConHead, Dom, Elim, QNameId, Subst, SubstId,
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
pub(crate) const GENERALIZE_RECORD_NAME: &str = ".GeneralizeTel";
const GENERALIZE_CONSTRUCTOR_NAME: &str = ".mkGeneralizeTel";
const GENERALIZED_FIELD_NAME: &str = ".generalizedField-";

/// `getGeneralizedFieldName` (`Monad/Base.hs:7255`):
///
/// ```haskell
/// getGeneralizedFieldName :: A.QName -> Maybe String
/// getGeneralizedFieldName = List.stripPrefix generalizedFieldName . prettyShow . nameConcrete . qnameName
/// ```
pub(crate) fn get_generalized_field_name(concrete: &str) -> Option<&str> {
    concrete.strip_prefix(GENERALIZED_FIELD_NAME)
}

/* -------------------------------------------------------------------------- */
/* instantiateFull                                                            */
/* -------------------------------------------------------------------------- */

/// `instantiateFull`: replace every *solved* metavariable by its solution,
/// everywhere, without unfolding any definition.
///
/// `Generalize.hs` needs it because, after the generalised metas have been
/// solved with projections out of the record variable, the checked type still
/// *mentions* them, and the type that goes into the signature must not.
///
/// There is one implementation, [`crate::meta_vars::instantiate_full`]:
/// iterative (a term's depth is user-controlled), memoised on the node so a
/// shared subterm is rebuilt once, structural through compound sorts and
/// sort-meta spines, and returning a node unchanged when nothing under it is
/// solved.  These are thin re-exports under the names this module's callers
/// use.
pub fn instantiate_full(tc: &mut Tc<'_>, t: TermId) -> TCM<TermId> {
    crate::meta_vars::instantiate_full::instantiate_full(tc, t)
}

/// [`instantiate_full`] on a [`Type`].
pub fn instantiate_full_ty(tc: &mut Tc<'_>, t: Type) -> TCM<Type> {
    crate::meta_vars::instantiate_full::instantiate_full_type(tc, t)
}

/// [`instantiate_full`] on a [`Telescope`].
pub fn instantiate_full_tele(tc: &mut Tc<'_>, tel: &Telescope) -> TCM<Telescope> {
    crate::meta_vars::instantiate_full::instantiate_full_tele(tc, tel)
}

/* -------------------------------------------------------------------------- */
/* Meta bookkeeping                                                           */
/* -------------------------------------------------------------------------- */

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

pub(crate) fn constraint_metas(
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
        // `UnBlock x -> Set.insert x . Set.unions <$> (mapM listenerMetas =<<
        // getMetaListeners x)`, with `listenerMetas (CheckConstraint _ c) =
        // constraintMetas (clValue $ theConstraint c)` "for blocked constant
        // twin variables".  A listener is a `ValueCmp` (the twin link), so
        // this is one level deep.
        C::UnBlock(x) => {
            out.insert(*x);
            for l in tc.st.check_listeners(*x).to_vec() {
                if let C::ValueCmp { lhs, rhs, .. } = tc.st.constraint(l).constraint.value.clone() {
                    all_metas_deep(tc, lhs.get(), out);
                    all_metas_deep(tc, rhs.get(), out);
                }
            }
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
        // `UnquoteTactic t h g -> gatherMetas (t, h, g)`.
        C::UnquoteTactic { tac, hole, goal, .. } => {
            all_metas_deep(tc, tac.get(), out);
            all_metas_deep(tc, hole.get(), out);
            all_metas_deep(tc, goal.get().term, out);
        }
        // `CheckLockedVars a b c d -> gatherMetas (a, b, c, d)`.
        C::CheckLockedVars { t, ty, lk } => {
            all_metas_deep(tc, t.get(), out);
            all_metas_deep(tc, ty.get().term, out);
            all_metas_deep(tc, lk.get(), out);
        }
        // `mempty` upstream, every one of them.
        C::IsEmpty(..)
        | C::ResolveInstanceHead { .. }
        | C::CheckFunDef { .. }
        | C::HasBiggerSort(_)
        | C::CheckDataSort { .. }
        | C::UsableAtModality { .. }
        | C::HasPTSRule(_)
        | C::CheckMetaInst(_)
        | C::CheckSizeLtSat(_) => {}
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
pub(crate) fn dependency_sort_metas(tc: &mut Tc<'_>, metas: &[MetaId]) -> TCM<Option<Vec<MetaId>>> {
    let set: FxHashSet<MetaId> = metas.iter().copied().collect();
    // `deps m` = the nodes that must come before `m`, i.e. the metas occurring
    // in `m`'s type.
    let mut deps: FxHashMap<MetaId, FxHashSet<MetaId>> = FxHashMap::default();
    for &m in metas {
        let mut ms: FxHashSet<MetaId> = FxHashSet::default();
        // "Sort metas don't have types, but we still want to sort them."
        // `HasType{ jMetaType = t } -> Just <$> instantiateFull t`, then
        // `allMetas` (`MetaVars.hs:2006-2022`).  `instantiateFull` applies a
        // solution's spine with `applyE`, which projects a record
        // constructor: `(A .proj₁ , _snd) .proj₁` is `A .proj₁`, and `_snd`
        // is *not* a dependency.  Following solutions without that
        // reduction (this used to be `all_metas_deep_ty`) put `_snd` before
        // `B` in `test/Succeed/Issue4970`, and `{snd}` became WrongHidingInLHS.
        if let Judgement::HasType { .. } = tc.st.meta(m).judgement {
            let ty = crate::meta_vars::meta_type(tc, m)?;
            let ty = instantiate_full_ty(tc, ty)?;
            let mut v: Vec<MetaId> = Vec::new();
            crate::meta_vars::all_metas_in_ty(tc, ty, &mut v);
            ms.extend(v);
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
        // `dom = defaultNamedArgDom (getArgInfo name) (unArg name)`
        // (`Generalize.hs:850`): the entry's `domName` is the variable's
        // name, whatever its binder is renamed to later.  Without it the
        // label was the binder's, and a constructor's generalised `{σ}`
        // bound by a pattern `{σ = τ}` was labelled `τ` in the clause
        // telescope: the stripped with-clause pattern `{σ = τ}` then found
        // no argument, `[WrongHidingInLHS]` (1lab `Cat.CartesianClosed.Free`,
        // `dec-same-ne α β (fstₙ {σ = τ} x) y with y`).
        let label = common::WithOrigin::new(
            common::Origin::Inserted,
            common::unranged(*name),
        );
        let d = crate::rules::term::mk_dom_named(tc, info, Some(&label), ty2);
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
    fresh_qname_at(tc, s, agda_syntax::position::Range::None)
}

/// [`fresh_qname`] with `setRange r`, which sets the ranges of the module
/// part (`killRange`d first) and of the name alike.
pub(crate) fn fresh_qname_at(tc: &mut Tc<'_>, s: &str, r: agda_syntax::position::Range) -> QNameId {
    use agda_syntax::abstract_syntax::name::{Name, QName};
    use agda_syntax::position::SetRange as _;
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
    let q = QName::new(m, n);
    let q = if matches!(r, agda_syntax::position::Range::None) { q } else { q.set_range(r) };
    tc.st.terms.intern_qname(q)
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
    names: &[(QNameId, agda_syntax::position::Range)],
) -> TCM<GeneralizedVars> {
    let mut out: GeneralizedVars = FxHashMap::default();
    // `locallyTC eGeneralizeMetas (const YesGeneralizeVar)`.
    let saved = tc.env.cold.generalize_metas;
    set_generalize_metas(tc, DoGeneralize::YesGeneralizeVar);
    let r = (|tc: &mut Tc<'_>| -> TCM<()> {
        for (x, xr) in names {
            let x = *x;
            // `createGenValue x = setCurrentRange x $ …` (`Generalize.hs:872`),
            // `x`'s range being its first *use* (see
            // `rules::decl::generalizable_names`).
            let r = crate::monad::base::CallRange::of(xr.clone());
            let (m, v) = tc.trace_range(r, |tc| create_gen_value(tc, st, x))?;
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
    // `def <- instantiateDef =<< getConstInfo x`: a `variable` declared in a
    // parameterised module is stored abstracted over the module telescope
    // (`rules::decl::check_generalize`), and inside that module the
    // parameters are applied back: `piApply` on the type and `apply
    // (SomeGeneralizableArgs n) args = SomeGeneralizableArgs (n - length
    // args)` on the count (`Substitute.hs:307`).  Outside it,
    // `module_params_to_apply` is empty and the parameters stay as leading
    // generalisable arguments, as upstream's do.
    let module = {
        let mn = tc.st.terms.qname(x).module_name.clone();
        tc.st.side.intern_module(mn)
    };
    let vs = crate::rules::decl::module_params_to_apply(tc, module)?;
    let (ty, n_gen) = if vs.is_empty() {
        (def.ty.get(), n_gen)
    } else {
        let Some(n_gen) = n_gen.checked_sub(vs.len()) else {
            return crate::monad::base::impossible();
        };
        let (ty, _) = crate::rules::decl::instantiate_def(tc, def.ty.get(), def.the_def.clone(), &vs)?;
        (ty, n_gen)
    };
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
    // `newNamedValueMeta` is `newValueMeta`, i.e. `newValueMetaCtx`:
    // `etaExpandMetaSafe` (`etaExpandMeta [SingletonRecords, Levels]`) and
    // then `secondM instantiateFull` (`MetaVars.hs:303`), so a meta of a
    // *singleton* record type comes back as a constructor application.
    let (m, term) = crate::meta_vars::new_value_meta_eta(tc, meta_ty)?;
    // `newNamedValueMeta DontRunMetaOccursCheck` (`Generalize.hs:892`).
    crate::meta_vars::dont_run_meta_occurs_check(tc, m);
    let term = instantiate_full(tc, term)?;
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
    // Ported as written: the meta above was made by `new_value_meta_eta`
    // and instantiated, so it is a `Con` exactly when `etaExpandMetaSafe`
    // expanded it -- a *singleton* record (`isSingletonRecord`), not every
    // record with eta.  This used to test "the type is an eta record", which
    // is `etaExpandMeta [Records]`, and refused every generalisable variable
    // of type `Σ …` (ccl `Cubical.Functions.Logic`'s `P Q R : hProp ℓ`),
    // which `agda` accepts.  `test/Fail/CannotGeneralizeEtaExpandable`'s `⊤`
    // is a singleton and is still refused.
    //
    // Upstream's verdict is the type error; this port has no
    // `TypeError::CannotGeneralizeEtaExpandable` in agda-cli's vetted table,
    // so it stays a refusal (exit 86).
    if !matches!(tc.st.terms.view(term), Term::MetaV(..)) {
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

    // The field projections.  Their final types are filled in later
    // (`fillInGenRecordDetails`); each is a `Function` with a `Projection`,
    // so that `Con … [Proj f]` reduces.
    //
    // Until then a field's type is its meta's type (`fieldTy <- getMetaType
    // meta`, `Generalize.hs:952`), not a dummy: solving the generalised metas
    // wakes constraints that mention `genTel .f`, and comparing those needs
    // the projection's type (`Succeed/Issue5147`'s `P x =< P _x`, where
    // `_P := genTel .P` must then solve `_x := x`).
    let dummy_ty = dummy_type(tc);
    let field_tys: Vec<Type> = sorted_metas
        .iter()
        .map(|&m| {
            let tt = crate::meta_vars::meta_teletype(tc, m);
            crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &tt.tel, tt.ty)
        })
        .collect();
    for (&f, &field_ty) in fields.iter().zip(field_tys.iter()) {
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
                like_orig: None,
            })),
            flags: FunctionFlags::default(),
            ext_lam: None,
            with: None,
            is_kan_op: None,
            inv: Default::default(),
            opaque: IsOpaque::TransparentDef,
        }));
        let ty = tc.st.terms.promote_ty(field_ty);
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
    // `addConstant'` abstracts the definition over the context
    // (`instance Abstract Defn`, `Substitute.hs:743`: `recPars = np + size
    // tel`, `recTel = abstract tel tel'`), so between here and
    // `fillInGenRecordDetails` the record's telescope is the context followed
    // by the dummy fields.  `pruneUnsolvedMetas` runs in that window, and its
    // assignments eta-expand the record variable (`expandRecordVar`), which
    // applies `recTel` to the record's parameters, i.e. the context: with the
    // fields alone that application did not fit, the expansion was abandoned
    // and stdlib's Data.List.Fresh.Relation.Unary.Any fell into the doPrune
    // refusal.
    let dummy_tel = {
        let mut t = tc.context_telescope();
        t.entries.extend(dummy_tel.entries);
        t
    };    // `abstract tel (sort genRecSort)`.  `addConstant` abstracts over the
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
            universe_check_off: false,
            termination_off: false,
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

    // ```haskell
    // -- Issue 3301: We can't generalize over sorts
    // List1.unlessNull openSortMetas $ \ ms ->
    //   warning $ CantGeneralizeOverSorts $ Set1.fromList $ fmap fst ms
    // ```
    //
    // (`Generalize.hs:351-353`.)  A warning, and the check carries on: the
    // sort metas are not generalised over; they stay open and are pruned with
    // the other open metas below (`allSortedMetas`).
    if !open_sort_metas.is_empty() {
        cant_generalize_over_sorts(tc, &open_sort_metas);
    }

    // "Any meta in the solution of a generalizable meta should be generalized
    // over (if possible)."
    let cp = tc.env.current_checkpoint;
    let mut inherited: FxHashSet<MetaId> = FxHashSet::default();
    for &x in &generalizable_closed {
        let MetaInstantiation::InstV(id) = tc.st.meta(x).instantiation.clone() else {
            return crate::monad::base::impossible();
        };
        let raw_body = tc.st.instantiation(id).body.get();
        let body = instantiate_full(tc, raw_body)?;
        let mut ms: Vec<MetaId> = Vec::new();
        crate::meta_vars::all_metas_in(tc, body, &mut ms);
        let mut metas: Vec<MetaId> = Vec::new();
        for m in ms {
            // `canGeneralize x | isConstrained x = return False`
            // (`Generalize.hs:362`): a meta mentioned by a constraint is not
            // inherited into the generalisation, it stays a meta and the
            // constraint is reported (`test/Fail/Issue3340`).  Without this,
            // the constrained meta was solved by a `genTel` projection and the
            // constraint then failed as UnequalTerms.
            if !constrained.contains(&m) && can_generalize(tc, cp, m)? && !metas.contains(&m) {
                metas.push(m);
            }
        }
        // `Set.toList . allMetas Set.singleton`: in `MetaId` order.
        metas.sort();
        // "#4291: Override existing meta name suggestion.  Don't suggest
        // names for explicitly named generalizable metas." (`Generalize.hs:396`)
        //
        // ```haskell
        // case filter (`Map.notMember` nameMap) metas of
        //   -- If we solved the parent with a new meta use the parent name for that.
        //   [m] | MetaV{} <- instBody inst -> setMetaNameSuggestion m parentName
        //   -- Otherwise suffix with a number.
        //   ms -> zipWithM_ (\ i m -> setMetaNameSuggestion m (parentName ++ "." ++ show i)) [1..] ms
        // ```
        //
        // The names are the binder names of the generalised telescope, which
        // reflection observes (`Succeed/Issue4291`: `x.A.1`, not `_`).
        if !metas.is_empty() {
            let parent = tc
                .st
                .meta_aux(tc.st.meta(x).aux)
                .and_then(|a| a.name_suggestion)
                .map(|s| s.as_str().to_string())
                .unwrap_or_default();
            let unnamed: Vec<MetaId> =
                metas.iter().copied().filter(|m| !st.name_map.contains_key(m)).collect();
            let body_is_meta = matches!(tc.st.terms.view(raw_body), Term::MetaV(..));
            let names: Vec<(MetaId, String)> = if unnamed.len() == 1 && body_is_meta {
                vec![(unnamed[0], parent.clone())]
            } else {
                unnamed
                    .iter()
                    .enumerate()
                    .map(|(i, m)| (*m, format!("{parent}.{}", i + 1)))
                    .collect()
            };
            for (m, n) in names {
                let mut aux = tc.st.meta_aux(tc.st.meta(m).aux).cloned().unwrap_or(MetaAux {
                    permutation: None,
                    name_suggestion: None,
                });
                aux.name_suggestion = Some(sym(&n));
                tc.st.set_meta_aux(m, aux);
            }
        }
        inherited.extend(metas);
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
    // `generalizeOver ++! reallyDontGeneralize ++! map' fst openSortMetas`
    // (`Generalize.hs:418`).
    to_sort.extend(open_sort_metas.iter().copied());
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
    // generalised.  Refuse rather than skip it: without the rewrite those metas
    // keep a dependency on the record variable that is about to disappear.
    //
    // # The one case that *is* ported: blocked terms
    //
    // ```haskell
    // prune cxt tel (x : xs) | not (isGeneralized x) = do
    //   -- If x is a blocked term we shouldn't instantiate it.
    //   whenM (not <$> isBlockedTerm x) $ do …
    //   prune cxt tel xs
    // ```
    //
    // A non-generalised meta that is a blocked term (`BlockedConst`, made by
    // `blockTermOnProblem` — every `coerce` that leaves a constraint behind)
    // is skipped by `pruneUnsolvedMetas` without being touched.  When every
    // non-generalised meta is one, the pass does nothing at all, and refusing
    // would only hide the error the constraint reports once the generalised
    // variables are rigid (`Fail/Issue3276`, `Fail/Issue8126`).
    //
    // The other metas are pruned by [`prune_unsolved_metas`], after the
    // generalised ones are solved and the telescope is built, which is where
    // upstream calls it.
    let unpruned = all_sorted
        .iter()
        .filter(|m| !gen_set.contains(m) && !crate::meta_vars::is_blocked_term(tc, **m))
        .count();
    // `RAGDA_GEN_DEBUG`: the metas `pruneUnsolvedMetas` will see.
    if std::env::var_os("RAGDA_GEN_DEBUG").is_some() {
        for &m in &all_sorted {
            eprintln!(
                "GENDEBUG sorted {m:?} generalised={} blocked={} constrained={}",
                gen_set.contains(&m),
                crate::meta_vars::is_blocked_term(tc, m),
                constrained.contains(&m)
            );
        }
        eprintln!("GENDEBUG mvs {:?} nongen_open {:?}", mvs.len(), nongeneralizable_open);
    }

    // Create the pre-record type, one context level out.
    // `createGenRecordType … = noMutualBlock $ do` (`Generalize.hs:937`): the
    // generalisation record, its constructor and its fields get mutual blocks
    // of their own, not the one of the declaration being generalised.  Without
    // this the declaration's block also holds them, which (among other
    // things) keeps `checkProjectionLikeness_`'s singleton test from ever
    // seeing a generalised function.
    let rec = tc.scoped(
        |e| std::rc::Rc::make_mut(&mut e.cold).mutual_block = None,
        |tc| drop_cxt(tc, |tc| create_gen_record_type(tc, gen_rec_meta, &sorted)),
    )?;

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

    // "Now we need to prune the unsolved metas to make sure they respect the
    // new dependencies (#3672)."
    if unpruned != 0 {
        let infos: Vec<ArgInfo> = tele_types.iter().map(|(i, _, _)| i.clone()).collect();
        prune_unsolved_metas(tc, rec.con, &rec.fields, &infos, &gen_tel, &all_sorted, &gen_set)?;
    }

    // Fill in the missing details of the telescope record.
    drop_cxt(tc, |tc| {
        fill_in_gen_record_details(tc, &rec, gen_rec_meta, &gen_tel)
    })?;

    let infos: Vec<ArgInfo> = tele_types.iter().map(|(i, _, _)| i.clone()).collect();
    let sub = unpack_sub(tc, rec.con, &infos, tele_types.len() as u32);
    let gen_tel = instantiate_full_tele(tc, &gen_tel)?;
    Ok((gen_tel, tel_names, sub))
}

/// `warning $ CantGeneralizeOverSorts ms` (`Generalize.hs:353`), at the
/// current range, with no frame:
///
/// ```haskell
/// CantGeneralizeOverSorts ms -> do
///   rms <- forM (Fold.toList ms) \ x -> (,x) <$> getMetaRange x
///   vcat
///     [ text "Cannot generalize over unsolved sort metas:"
///     , nest 2 $ vcat [ prettyTCM x <+> text "at" <+> pretty r | (r,x) <- List.sort rms ]
///     , fsep $ pwords "Suggestion: add a `variable Any : Set _` and replace unsolved metas by Any"
///     ]
/// ```
///
/// (`Pretty/Warning.hs:220`.)  `prettyTCM x` is `NamedMeta` with the meta's
/// name suggestion (`_1`, or `_s_1` for a suggestion `s` other than `_`).
/// Deferred when a range involved is one this port does not compute.
fn cant_generalize_over_sorts(tc: &mut Tc<'_>, ms: &[MetaId]) {
    use crate::monad::state::{PrintedTerms, TCWarning};
    use agda_syntax::common::pretty::{fsep, nest, pwords, render, text, vcat, Doc};
    let name = "CantGeneralizeOverSorts";
    let known = tc.env_range().ok();
    let mut printable = known.is_some();
    let mut rms: Vec<(agda_syntax::position::Range, MetaId)> = Vec::with_capacity(ms.len());
    for &x in ms {
        let r = tc.st.meta(x).info.range;
        if r.is_unknown() {
            printable = false;
        }
        rms.push((tc.st.side.range(r).clone(), x));
    }
    rms.sort();
    let range = known.map_or(crate::monad::base::RangeId::NONE, |r| tc.st.side.intern_range(r));
    if !printable {
        tc.st.warn(TCWarning {
            name,
            range,
            message: "".into(),
            context: None,
            deferred: true,
            terms: PrintedTerms::No,
        });
        return;
    }
    let lines: Vec<Doc> = rms
        .iter()
        .map(|(r, x)| {
            let sug = tc
                .st
                .meta_aux(tc.st.meta(*x).aux)
                .and_then(|a| a.name_suggestion)
                .map(|s| s.as_str().to_string())
                .unwrap_or_default();
            let m = if sug.is_empty() || sug == "_" {
                format!("_{}", x.id)
            } else {
                format!("_{sug}_{}", x.id)
            };
            text(format!("{m} at {r}"))
        })
        .collect();
    let doc: Doc = vcat(vec![
        text("Cannot generalize over unsolved sort metas:"),
        nest(2, vcat(lines)),
        fsep(pwords(
            "Suggestion: add a `variable Any : Set _` and replace unsolved metas by Any",
        )),
    ]);
    tc.st.warn(TCWarning {
        name,
        range,
        message: render(&doc).into(),
        context: None,
        deferred: false,
        terms: PrintedTerms::No,
    });
}

/// `pruneUnsolvedMetas` (`Generalize.hs:510-760`), for the shapes this port
/// can express; every other shape refuses.
///
/// ```haskell
/// prune cxt tel (x : xs) | not (isGeneralized x) = do
///   whenM (not <$> isBlockedTerm x) $ do
///     x <- if null tel then return x else prePrune x
///     pruneMeta (telFromList $ reverse cxt) x
///   prune cxt tel xs
/// prune cxt (ExtendTel a tel) (x : xs) = prune (fmap (x,) a : cxt) (unAbs tel) xs
/// ```
///
/// A meta that is not generalised over may still depend on the record
/// variable `r : GenRec` that is about to be substituted away.  It is
/// re-created over the prefix `Θ` of the generalised telescope that is in
/// scope at its position in the dependency order, and the old meta is solved
/// with the new one under `ρ⁻¹`, which reads `Θ`'s variables back as
/// projections of `r`.  Nothing is guessed: both substitutions are
/// upstream's.
///
/// # Deviations and refusals
///
/// * `doPrune`'s `assign DirEq x (getArgs v) uρ'` is `assign_term` here: `x`
///   is open (checked) and `uρ'` is a fresh meta under a substitution, so the
///   occurs check and pruning `assign` would run have nothing to find.
/// * Refused: a meta with a permutation (pruned arguments), one not created
///   in an extension of the current context (`prePrune`'s
///   `GeneralizationPrepruneErrorRefinedContext`), one already instantiated
///   by an earlier prune (`doPrune`'s `equalTerm` arm), and one whose type
///   mentions the binders after `r` when more generalised variables follow
///   (`GeneralizationPrepruneErrorCyclicDependencies`, a type error
///   upstream).
/// `doPrune x mv mt v u` (`Generalize.hs:742`), with `noConstraints` and the
/// `catchError` of its call sites:
///
/// ```haskell
/// doPrune x mv mt v u =
///   case mt of
///     _ | isOpen -> assign DirEq x (getArgs v) u $ maybe AsTypes AsTermsOf mt
///     Nothing    -> equalSort (unwrapSort v) (unwrapSort u)
///     Just t     -> equalTerm t v u
///   where isOpen = isOpenMeta $ mvInstantiation mv
/// ```
///
/// "If x has been instantiated by some constraint unblocked by previous
/// pruning or generalization, use equalTerm instead of assigning to x."
///
/// `ext` extends the current context to `x`'s, `inst` names `x`'s whole
/// context, and `mt` and `u` live in it.  `v` is `x` applied to that
/// context.  The open arm stays `assign_term`: `x` is open and `u` is a fresh
/// meta under a substitution, so `assign`'s occurs check and pruning have
/// nothing to find.  Upstream turns a failure of either arm into a type error
/// (`niceError`, `GeneralizationPrepruneErrorFailedToInstantiate`); that
/// message is not ported, so a failure is a refusal here.
fn do_prune(
    tc: &mut Tc<'_>,
    x: MetaId,
    ext: &Telescope,
    mt: Option<Type>,
    inst: &[common::Arg<Symbol>],
    u: TermId,
    keep: Option<&[u32]>,
) -> TCM<()> {
    // `assign DirEq x (getArgs v) u`: with `x` taking every context variable
    // the arguments are pattern variables in order and `assign_term` is that
    // assignment.  A `killArgs`ed `x` (`keep`) takes only some of them, and
    // `u` may still mention the others: that is `assign`'s pruning, reached
    // here through the conversion checker on `v = x (kept vars)`.
    if keep.is_none() && tc.st.meta(x).instantiation.is_open() {
        return crate::meta_vars::assign_term(tc, x, inst, u);
    }
    let r = tc.add_context_tele(ext, |tc| {
        crate::constraints::no_constraints(tc, |tc| {
            let cx = tc.context_telescope();
            let es = match keep {
                None => crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &cx),
                Some(keep) => {
                    let n = cx.len() as u32;
                    let mut es = Vec::with_capacity(keep.len());
                    for &p in keep {
                        let Some(e) = cx.entries.get(p as usize) else {
                            return crate::monad::base::impossible();
                        };
                        let info = tc.st.terms.dom(e.dom).info;
                        let var = tc.st.terms.var(Tier::Scratch, n - 1 - p, &[]);
                        es.push(Elim::Apply(info, var));
                    }
                    es
                }
            };
            match mt {
                Some(t) => {
                    let v = tc.st.terms.meta_v(Tier::Scratch, x, &es);
                    if std::env::var_os("RAGDA_META_DEBUG").is_some() {
                        let r = |tc: &Tc<'_>, t| {
                            agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, t))
                        };
                        let vi = crate::meta_vars::instantiate_full::instantiate_full(tc, v)?;
                        eprintln!("doPrune equalTerm {x:?}: {} == {} : {}", r(tc, vi), r(tc, u), r(tc, t.term));
                    }
                    crate::conversion::equal_term(tc, t, v, u)
                }
                None => {
                    let vs = tc.st.terms.meta_s(Tier::Scratch, x, &es);
                    let Term::Sort(us) = tc.st.terms.view(u) else {
                        return crate::monad::base::impossible();
                    };
                    crate::conversion::sorts::equal_sort(tc, vs, us)
                }
            }
        })
    });
    match r {
        Ok(()) => Ok(()),
        Err(TCErr::NotImplemented(w)) => Err(TCErr::NotImplemented(w)),
        Err(e) => Err({
            if std::env::var_os("RAGDA_META_DEBUG").is_some() {
                eprintln!("doPrune failed: {e:?}");
                if let TCErr::TypeError(d) = &e {
                    if let crate::monad::base::TypeError::UnsolvedConstraints(cs) = &d.kind {
                        for c in cs.iter() {
                            eprintln!("  constraint: {:?}", tc.st.constraint(*c));
                        }
                    }
                }
            }
            TCErr::NotImplemented(
            "a generalised meta whose earlier solution disagrees with its pruned \
             form (Generalize.hs doPrune's equalTerm arm; upstream's niceError \
             GeneralizationPrepruneErrorFailedToInstantiate is not ported)",
            )
        }),
    }
}

/// The modality half of `pruneMeta`'s `enterClosure mv` (`Generalize.hs:591`):
/// the fresh meta (`newMetaFromOld` takes its `miModality` from the
/// environment, `createMetaInfo'`) and `doPrune` run at the modality `x` was
/// created at.  Without it the replacement for an irrelevant meta — the
/// instance argument of `_%_` under `.{{_ : NonZero o}}` in stdlib
/// `Data.Nat.DivMod`'s `%-congˡ` — came out relevant, so `assign` could not
/// put the irrelevant instance variable in its solution and `doPrune`'s
/// `noConstraints` failed.
fn in_meta_modality<T>(
    tc: &mut Tc<'_>,
    x: MetaId,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<T>,
) -> TCM<T> {
    let m = tc.st.meta(x).info.modality.clone();
    // `newMetaFromOld mv ρ mA = setCurrentRange mv $ …` (`Generalize.hs:726`):
    // the fresh meta has the old one's range.
    let r = tc.call_range_of(tc.st.meta(x).info.range);
    tc.scoped(
        |e| std::rc::Rc::make_mut(&mut e.cold).modality = m,
        |tc| tc.trace_range(r, k),
    )
}

/// `prePrune x`'s test (`Generalize.hs:531-543`):
///
/// ```haskell
/// cp <- viewTC eCurrentCheckpoint
/// (i, _A) <- enterClosure mv $ \ _ -> do
///   δ <- checkpointSubstitution cp
///   …
///   case δ of
///     Wk n IdS -> return (n, _A)
///     IdS      -> return (0, _A)
///     _        -> typeError . GeneralizationPrepruneErrorRefinedContext =<< buildClosure x
/// ```
///
/// "If one of the fields depend on this meta, we have to make sure that this
/// meta doesn't depend on any variables introduced after the genRec."  The
/// caller asks only while generalised fields remain (`null tel`).  The rest
/// of `prePrune` (the actual pruning) is `prune_unsolved_metas`'.
///
/// The error's range is `envRange` inside `enterClosure mv`, i.e. the meta's
/// own range (`Fail/Issue8161`: `26.55-59`), so it is recorded explicitly
/// rather than read from `cold.range`.  A meta whose creation checkpoint has
/// no substitution to `cp` at all is upstream's `checkpointSubstitution`
/// `__IMPOSSIBLE__`; it is refused.
fn pre_prune_refined_context(tc: &mut Tc<'_>, x: MetaId) -> TCM<()> {
    let cp = tc.env.current_checkpoint;
    let mv_cp = tc.st.meta(x).info.checkpoint;
    let Some(sub) = tc
        .st
        .checkpoints
        .substitution_from(&mut tc.st.terms, Tier::Scratch, cp, mv_cp)
    else {
        return Err(TCErr::NotImplemented(
            "prePrune: a metavariable with no checkpoint substitution to the \
             generalisation's context (Generalize.hs checkpointSubstitution)",
        ));
    };
    match tc.st.terms.subst(sub) {
        Subst::IdS => Ok(()),
        Subst::Wk { tail, .. } if tail == SubstId::ID => Ok(()),
        _ => {
            let range = tc.st.meta(x).info.range;
            let range = if range.is_unknown() { crate::monad::base::RangeId::NONE } else { range };
            let context = tc.intern_context();
            Err(TCErr::TypeError(Box::new(crate::monad::base::TypeErrorData {
                call: tc.env.call.clone(),
                range,
                context,
                checkpoint: tc.env.current_checkpoint,
                site: 0,
                kind: crate::monad::base::TypeError::GeneralizationPrepruneErrorRefinedContext(x),
            })))
        }
    }
}

fn prune_unsolved_metas(
    tc: &mut Tc<'_>,
    con: crate::syntax_internal::ConHeadId,
    fields: &[QNameId],
    infos: &[ArgInfo],
    gen_tel: &Telescope,
    all_sorted: &[MetaId],
    gen_set: &FxHashSet<MetaId>,
) -> TCM<()> {
    let refuse = |what: &'static str| -> TCM<()> { Err(TCErr::NotImplemented(what)) };
    // `newMetaFromOld mv ρ mA`: a sort meta for a sort meta, a value meta of
    // type `Aρ` otherwise; the result as a term in the current context.
    fn new_meta_from_old(tc: &mut Tc<'_>, old: MetaId, a: Option<Type>) -> TCM<TermId> {
        match a {
            None => {
                let s = crate::meta_vars::new_sort_meta(tc)?;
                Ok(tc.st.terms.sort_term(Tier::Scratch, s))
            }
            // `newNamedValueMeta DontRunMetaOccursCheck (miNameSuggestion $
            // mvInfo mv)` (`Generalize.hs:733`): the new meta is named as
            // the one it replaces (a goal listing prints `_T_23`, not `_23`).
            Some(a) => {
                let (m, v) = crate::meta_vars::new_value_meta(tc, a)?;
                crate::meta_vars::dont_run_meta_occurs_check(tc, m);
                let name = tc.st.meta_aux(tc.st.meta(old).aux).and_then(|x| x.name_suggestion);
                if let Some(name) = name {
                    let mut aux = tc.st.meta_aux(tc.st.meta(m).aux).cloned().unwrap_or(MetaAux {
                        permutation: None,
                        name_suggestion: None,
                    });
                    aux.name_suggestion = Some(name);
                    tc.st.set_meta_aux(m, aux);
                }
                // An inserted implicit's suggestion, which this port keeps
                // for printing only (`rules::application::inserted_meta`).
                if let Some(s) = tc.st.printing.meta_suggestions.get(&old).copied() {
                    tc.st.printing.meta_suggestions.entry(m).or_insert(s);
                }
                Ok(v)
            }
        }
    }
    fn inst_of(tc: &Tc<'_>, tel: &Telescope) -> Vec<common::Arg<Symbol>> {
        tel.entries
            .iter()
            .map(|e| {
                let info = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
                common::Arg::new(info, e.name)
            })
            .collect()
    }
    // `ips :: Map MetaId InteractionId`, the interaction points whose meta is
    // one of this generalisation's (`Generalize.hs:476-482`), fixed before any
    // pruning: `setInteractionPoint x y` looks `x` up in it
    // (`Generalize.hs:738-740`).
    let ips: FxHashMap<MetaId, crate::monad::state::InteractionId> = {
        let mine: FxHashSet<MetaId> = all_sorted.iter().copied().collect();
        tc.st
            .interaction_points()
            .filter_map(|(ii, ip)| ip.meta.filter(|m| mine.contains(m)).map(|m| (m, ii)))
            .collect()
    };
    // `setInteractionPoint x y`: "If x is a hole, update the hole to point to
    // y instead."
    fn set_interaction_point(
        tc: &mut Tc<'_>,
        ips: &FxHashMap<MetaId, crate::monad::state::InteractionId>,
        x: MetaId,
        u: TermId,
    ) -> TCM<()> {
        let Some(&ii) = ips.get(&x) else { return Ok(()) };
        let y = match tc.st.terms.view(u) {
            Term::MetaV(y, _) => y,
            Term::Sort(s) => match tc.st.terms.view_sort(s) {
                crate::syntax_internal::Sort::MetaS(y, _) => y,
                _ => return crate::monad::base::impossible(),
            },
            _ => return crate::monad::base::impossible(),
        };
        tc.st.connect_interaction_point(ii, y);
        Ok(())
    }
    let n_ctx = tc.env.context.len() as usize;
    let cur = tc.context_telescope();
    let mut k = 0usize;
    for &x in all_sorted {
        if gen_set.contains(&x) {
            k += 1;
            continue;
        }
        // "If x is a blocked term we shouldn't instantiate it."
        if crate::meta_vars::is_blocked_term(tc, x) {
            continue;
        }
        // `x <- if null tel then return x else prePrune x`: while generalised
        // fields remain after `x` in dependency order, they may depend on it.
        if k < gen_tel.len() {
            pre_prune_refined_context(tc, x)?;
        }
        let mv = tc.st.meta(x).clone();
        // `_A <- case mvJudgement mv of IsSort{} -> Nothing; HasType{} -> Just …`.
        let (mut tt, is_sort) = match mv.judgement.clone() {
            Judgement::HasType { ty, .. } => (ty, false),
            Judgement::IsSort { ty } => (ty, true),
        };
        // `getMetaTypeInContext` instantiates: an earlier prune may have
        // solved a meta in this one's type (a sort meta `?s` in `_ : Set ?s`),
        // and its *old* spine must not count as a dependency on `Δ`.
        tt.ty = instantiate_full_ty(tc, tt.ty)?;
        let mut keep: Option<Box<[u32]>> = None;
        if let Some(perm) = tc.st.meta_aux(mv.aux).and_then(|a| a.permutation.clone()) {
            // A meta made by `killArgs`: it takes only the context variables
            // its permutation names.  `findGenRec` (`Generalize.hs:710-723`):
            //
            // ```haskell
            // notPruned = VarSet.fromList $ permute (takeP n $ mvPermutation mv) $ downFrom n
            // case [ i | (i, CtxVar _ (Def q _)) <- cxWithIndex (,) cxt
            //          , q == genRecName, i `VarSet.member` notPruned ] of
            //   [] -> return Nothing     -- "it's already been pruned"
            // ```
            //
            // Two shapes are handled, both with the creation context an
            // extension of the current `Γ (r : GenRec)` (so `r` sits at
            // left-to-right position `|Γ| - 1` of it, and the permutation
            // lists positions in that context, outermost first):
            //
            // * the record variable is not kept: the meta cannot depend on
            //   it and `pruneMeta` has nothing to do (`prePrune`, which would
            //   first re-create it in `Γ (r : GenRec)`, applies only when it
            //   sits under binders and generalised variables follow; that
            //   case is refused);
            // * exactly `Γ (r : GenRec)` is kept (below).
            //
            // Any other permutation is refused.
            let full: Vec<CxEntry> = {
                let mut es = tc.st.contexts.entries(mv.info.context);
                es.reverse();
                es
            };
            let n_ctx = tc.env.context.len() as usize;
            let cur = tc.context_telescope();
            let extends = full.len() >= n_ctx
                && full[..n_ctx].iter().zip(cur.entries.iter()).all(|(a, b)| a.dom == b.dom);
            let r_pos = n_ctx.checked_sub(1).map(|p| p as u32);
            let keeps_r = r_pos.is_none_or(|p| perm.contains(&p));
            let later_fields = k < gen_tel.len() && full.len() > n_ctx;
            if extends && !keeps_r && !later_fields {
                continue;
            }
            // The other shape `killArgs` leaves under a signature: the meta
            // kept exactly `Γ (r : GenRec)` and dropped every binder `Δ` after
            // it (`perm = [0 .. |Γ|]`).  Its telescope *is* the current
            // context and its type does not mention `Δ`, which is what
            // `prePrune` would have produced (`strengthenS ⊥ |Δ|` into a fresh
            // meta of `Γ (r : GenRec)`), so it is pruned as a meta of
            // `Γ (r : GenRec)` directly.  A kept prefix's types are the
            // context's own, so the telescope can be read as the context.
            let is_prefix = perm.len() == n_ctx
                && perm.iter().enumerate().all(|(j, &p)| p as usize == j)
                && tt.tel.entries.len() == n_ctx;
            if extends && is_prefix {
                tt.tel = cur.clone();
            } else if extends && keeps_r && tt.tel.entries.len() == perm.len() {
                // The general shape upstream handles: `pruneMeta` works in
                // `enterClosure mv`, i.e. in the meta's whole creation
                // context `Γ (r : GenRec) Δ`, with
                //
                //   v  <- MetaV x . map Apply <$> getMetaContextArgs mv
                //   _A <- getMetaTypeInContext x
                //
                // `getMetaContextArgs` is the *kept* variables
                // (`permute (mvPermutation mv) ctxArgs`), and
                // `getMetaTypeInContext` is the meta's type instantiated at
                // them, so a type in the whole context.  Everything after that
                // is the unpermuted case below with `Δ` the whole tail of the
                // creation context, and `doPrune`'s `assign DirEq x (getArgs
                // v) uρ'` given the kept variables only: `uρ'` mentions every
                // variable of `Δ`, and `assign` prunes the fresh meta's
                // arguments at the dropped ones (`keep` in [`do_prune`]).
                //
                // The permutation ranges over all the arguments the original
                // meta was applied to when `killArgs` ran, which can be more
                // than its context: `getMetaContextArgs` is
                // `permute (takeP n perm) ctxArgs`, `n` the context's size, so
                // positions `>= n` are not context arguments, and the
                // corresponding binders of the pruned meta's telescope stay in
                // its type (`getMetaTypeInContext` only applies the context
                // arguments).  Those positions come last (`takeP` keeps the
                // prefix below `n`).
                //
                //   Γ (r : GenRec) Δ ⊢ A = (Π extra → tt.ty)[kept_j := var (perm j)]
                let m = full.len() as u32;
                let kc = perm.iter().take_while(|&&p| p < m).count();
                if perm[kc..].iter().any(|&p| p < m) || (is_sort && kc != perm.len()) {
                    return refuse(
                        "pruning a metavariable whose permutation interleaves \
                         context and non-context arguments (Generalize.hs \
                         getMetaContextArgs, takeP)",
                    );
                }
                let extra = Tele { entries: tt.tel.entries[kc..].to_vec() };
                let ty_ext = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &extra, tt.ty);
                let mut kept: Vec<TermId> = Vec::with_capacity(kc);
                for &p in perm[..kc].iter() {
                    kept.push(tc.st.terms.var(Tier::Scratch, m - 1 - p, &[]));
                }
                kept.reverse();
                let rho = crate::substitute::parallel_s(&mut tc.st.terms, &kept);
                tt.ty = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, ty_ext);
                let perm: Box<[u32]> = perm[..kc].to_vec().into_boxed_slice();
                tt.tel = Tele {
                    entries: full
                        .iter()
                        .map(|e| crate::syntax_internal::TeleEntry { name: e.name, dom: e.dom })
                        .collect(),
                };
                keep = Some(perm.clone());
            } else {
                return refuse(
                    "pruning a metavariable with a permutation that keeps some \
                     binders after the generalisation record, or drops part of \
                     the context before it (Generalize.hs pruneUnsolvedMetas \
                     findGenRec / prePrune)",
                );
            }
        }
        // `findGenRec`: the meta must live in an extension of the current
        // context `Γ (r : GenRec)`.
        if tt.tel.entries.len() < n_ctx
            || tt.tel.entries[..n_ctx]
                .iter()
                .zip(cur.entries.iter())
                .any(|(a, b)| a.dom != b.dom)
        {
            return refuse(
                "pruning a metavariable not created under the generalisation \
                 record (Generalize.hs prePrune, GeneralizationPrepruneErrorRefinedContext)",
            );
        }
        let i = (tt.tel.entries.len() - n_ctx) as u32;
        let more_fields = k < gen_tel.len();

        // `x <- if null tel then return x else prePrune x`.
        if keep.is_some() && more_fields && i > 0 {
            return refuse(
                "pre-pruning a metavariable with a permutation (Generalize.hs \
                 prePrune under killArgs)",
            );
        }
        let (x, a, i, delta, x_inst) = if more_fields && i > 0 {
            // "We can only do this if A does not depend on Δ."
            if !is_sort {
                for j in 0..i {
                    if crate::free::free_in(&mut tc.st.terms, j, &tt.ty) {
                        return refuse(
                            "a metavariable whose type depends on binders after the \
                             generalisation record (Generalize.hs \
                             GeneralizationPrepruneErrorCyclicDependencies)",
                        );
                    }
                }
            }
            //   Γ (r : GenRec) ⊢ ρ : Γ (r : GenRec) Δ,  ρ = strengthenS ⊥ i
            let rho = crate::substitute::strengthen_s(&mut tc.st.terms, i, SubstId::ID);
            let a = (!is_sort)
                .then(|| crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, tt.ty));
            let u = in_meta_modality(tc, x, |tc| new_meta_from_old(tc, x, a))?;
            let y = match tc.st.terms.view(u) {
                Term::MetaV(y, _) => y,
                Term::Sort(s) => match tc.st.terms.view_sort(s) {
                    crate::syntax_internal::Sort::MetaS(y, _) => y,
                    _ => return crate::monad::base::impossible(),
                },
                _ => return crate::monad::base::impossible(),
            };
            // `doPrune x mv _A v (raiseS i u)` in x's context.
            let u_raised = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, i, u);
            let inst = inst_of(tc, &tt.tel);
            let ext = Tele { entries: tt.tel.entries[n_ctx..].to_vec() };
            in_meta_modality(tc, x, |tc| {
                do_prune(tc, x, &ext, (!is_sort).then_some(tt.ty), &inst, u_raised, None)
            })?;
            // `setInteractionPoint x y` (`Generalize.hs:582`).
            set_interaction_point(tc, &ips, x, u)?;
            let x_inst = context_inst_tel(tc);
            (y, a, 0, Tele::empty(), x_inst)
        } else {
            let delta = Tele { entries: tt.tel.entries[n_ctx..].to_vec() };
            let x_inst = inst_of(tc, &tt.tel);
            (x, (!is_sort).then_some(tt.ty), i, delta, x_inst)
        };

        // `pruneMeta (telFromList $ reverse cxt) x`.  With the meta's context
        // `Γ (r : GenRec) Δ` an extension of the current one, `δ` is `Wk i`
        // and `γ` is the identity, so:
        //   Γ Θ ⊢ σ : Γ (r : GenRec)              σ   = unpackSub con infos |Θ|
        //   Γ Θ Δσ ⊢ ρ : Γ (r : GenRec) Δ         ρ   = liftS i σ
        //   Γ (r : GenRec) Δ ⊢ ρ⁻¹ : Γ Θ Δσ       ρ⁻¹ = liftS i ([r.fₖ₋₁ … r.f₀] ++# raiseS 1)
        let sigma = unpack_sub(tc, con, infos, k as u32);
        let delta_sigma =
            crate::substitute::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, sigma, &delta);
        let rho = crate::substitute::lift_s(&mut tc.st.terms, i, sigma);
        let a_rho = a.map(|a| crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, a));
        let mut new_cxt = Tele { entries: gen_tel.entries[..k].to_vec() };
        new_cxt.entries.extend(delta_sigma.entries.iter().copied());
        // `newMetaFromOld mv ρ _A` in `Γ Θγ Δσ`.
        // `rΔσ = zipWith CtxVar (map ctxEntryName rΔ) …` (`Generalize.hs:665`):
        // `Δσ` keeps `x`'s own names for `Δ`, which is what a `Cmd_give` or
        // `Cmd_context` at a hole pruned here resolves and lists.  This port
        // keeps the names on the variable stack ([`crate::rules::VarStack`]),
        // so the stack `x` was made under (`DisplaySites::meta_sites`, an
        // interaction load only) is re-aligned to `Γ Θγ Δσ`: `Γ`'s entries,
        // then `rΘ` (`freshName_ s` for each of `Θγ`'s names, `:660`), then
        // `Δ`'s.  `None` (no site, or a `Δ` with a `let` in it) leaves the
        // stack as it was.
        //
        // `localScope $ do outsideLocalVars i $ addNamedVariablesToScope rΘ`
        // (`Generalize.hs:673`, #3341, #3735): the named variables of `rΘ`
        // (no `.` in the name, `:807-811`) become locals of the scope the new
        // meta is made in, *outside* the innermost `i` locals (`Δ`'s).
        let new_vars = delta_vars(tc, x, i).map(|dv| {
            let mut s = tc.env.vars.as_ref().and_then(|v| v.parent.clone());
            let mut theta_locals: Vec<(agda_syntax::concrete::name::Name, agda_syntax::scope::base::LocalVar)> =
                Vec::new();
            for e in gen_tel.entries[..k].iter() {
                let modality = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).modality.clone();
                let id = tc.st.fresh_name_id();
                let str_name = agda_utils::resolve(e.name);
                if !str_name.contains('.') {
                    use agda_syntax::abstract_syntax::name::MkName;
                    let nm = str_name.mk_name_(id);
                    theta_locals.push((
                        nm.concrete.clone(),
                        agda_syntax::scope::base::LocalVar::new(
                            nm,
                            agda_syntax::scope::base::BindingSource::LambdaBound,
                        ),
                    ));
                }
                s = Some(crate::rules::VarStack::push(
                    &s,
                    crate::rules::VarEntry::Bound { name: Some(id), modality },
                ));
            }
            for e in dv {
                s = Some(crate::rules::VarStack::push(&s, e));
            }
            (s, theta_locals)
        });
        // `enterClosure mv` (`Generalize.hs:591`): the scope the locals are
        // added to is the meta's own (`miClosRange`'s), not whichever one is
        // installed while generalisation runs (`test/interaction/Issue3735`:
        // the hole's `{a : Set}` shadows the generalised `a`).
        let meta_scope = tc.st.meta(x).info.scope;
        let scope_saved = match &new_vars {
            Some((_, theta_locals)) if !theta_locals.is_empty() => tc.st.display.as_deref_mut().and_then(|d| {
                let cur = d.current;
                let mut sc = (**d.scope(meta_scope)?).clone();
                // `outsideLocalVars i`: the innermost `i` locals stay
                // innermost; `bindVariable` puts each new one innermost of
                // the rest, so the last of `rΘ` is the innermost of them.
                let at = (i as usize).min(sc.locals.len());
                for l in theta_locals.iter() {
                    sc.locals.insert(at, l.clone());
                }
                d.scopes.push(std::rc::Rc::new(sc));
                d.current = crate::monad::base::ScopeId(d.scopes.len() as u32);
                Some(cur)
            }),
            _ => None,
        };
        let u = in_meta_modality(tc, x, |tc| {
            drop_cxt(tc, |tc| {
                tc.add_context_tele(&new_cxt, |tc| match new_vars {
                    Some((vars, _)) => tc.scoped(|e| e.vars = vars, |tc| new_meta_from_old(tc, x, a_rho)),
                    None => new_meta_from_old(tc, x, a_rho),
                })
            })
        });
        if let (Some(cur), Some(d)) = (scope_saved, tc.st.display.as_deref_mut()) {
            d.current = cur;
        }
        let u = u?;
        let mut rho_inv = crate::substitute::wk_s(&mut tc.st.terms, 1, SubstId::ID);
        for &fld in &fields[..k] {
            let p = tc.st.terms.var(
                Tier::Scratch,
                0,
                &[Elim::Proj(common::ProjOrigin::ProjSystem, fld)],
            );
            rho_inv = crate::substitute::cons_s(&mut tc.st.terms, p, rho_inv);
        }
        let rho_inv = crate::substitute::lift_s(&mut tc.st.terms, i, rho_inv);
        let u_inv = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho_inv, u);
        // `doPrune x mv _A v uρ'`.
        in_meta_modality(tc, x, |tc| do_prune(tc, x, &delta, a, &x_inst, u_inv, keep.as_deref()))?;
        // `setInteractionPoint x y` (`Generalize.hs:706`).  `u` is the fresh
        // meta in `Γ Θγ Δσ`, `MetaV y` (or `Sort (MetaS y)`) applied there.
        set_interaction_point(tc, &ips, x, u)?;
    }
    Ok(())
}

/// The names of the innermost `i` binders of the context meta `x` was made
/// in, outermost first, from the variable stack recorded for it on an
/// interaction load.  `None` when nothing was recorded, when the stack is not
/// aligned with `x`'s context, or when a `let` sits among those binders (its
/// value would need re-basing).
fn delta_vars(tc: &Tc<'_>, x: MetaId, i: u32) -> Option<Vec<crate::rules::VarEntry>> {
    let site = tc.st.display.as_deref()?.meta_sites.get(&x)?;
    let n = tc.st.contexts.entries(tc.st.meta(x).info.context).len() as u32;
    let stack = site.vars.clone();
    if stack.as_ref().map_or(0, |s| s.bound) != n {
        return None;
    }
    let mut out = Vec::with_capacity(i as usize);
    let mut cur = stack;
    while (out.len() as u32) < i {
        let node = cur?;
        match &node.entry {
            e @ crate::rules::VarEntry::Bound { .. } => out.push(e.clone()),
            crate::rules::VarEntry::Let { .. } => return None,
        }
        cur = node.parent.clone();
    }
    out.reverse();
    Some(out)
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
    // A `killArgs` permutation lists the kept positions of the meta's
    // creation context (outermost first), whose length is upstream's `m`.
    let perm = tc.st.meta_aux(tc.st.meta(x).aux).and_then(|a| a.permutation.clone());
    let m = tc.st.contexts.len(tc.st.meta(x).info.context) as usize;
    let is_prefix = |len: usize| match &perm {
        None => true,
        Some(p) => p.len() == len && p.iter().enumerate().all(|(j, &q)| q as usize == j),
    };
    Ok(match tc.st.terms.subst(sub) {
        // `(Just IdS, Perm m xs) -> xs == [0 .. m - 1]`
        Subst::IdS => is_prefix(m),
        // `(Just (Wk n IdS), Perm m xs) -> xs == [0 .. m - n - 1]`
        Subst::Wk { n, tail } if tail == SubstId::ID => {
            m.checked_sub(n as usize).is_some_and(is_prefix)
        }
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
    names: &[(QNameId, agda_syntax::position::Range)],
    action: impl FnOnce(&mut Tc<'_>) -> TCM<Type>,
) -> TCM<(Vec<Option<QNameId>>, Type)> {
    let (ns, t, ()) = generalize_type_(tc, names, |tc| Ok((action(tc)?, ())))?;
    Ok((ns, t))
}

/// `generalizeType'`: [`generalize_type`], letting the action return more.
pub fn generalize_type_<A>(
    tc: &mut Tc<'_>,
    names: &[(QNameId, agda_syntax::position::Range)],
    action: impl FnOnce(&mut Tc<'_>) -> TCM<(Type, A)>,
) -> TCM<(Vec<Option<QNameId>>, Type, A)> {
    with_gen_rec_var(tc, |tc, gen_rec_meta| {
        let mut st = GenState::default();
        let meta_lo = tc.st.meta_count();
        let genvals = create_gen_values(tc, &mut st, names)?;
        // `locallyTC eGeneralizedVars (const genvals) typecheckAction`
        // (`createMetasAndTypeCheck`, `Generalize.hs:261`).
        //
        // `eGeneralizeMetas` is **not** set here.  Upstream sets it to
        // `YesGeneralizeMeta` in exactly one place, `checkGeneralize` (a
        // `variable` declaration, `Rules/Decl.hs:576`), which does it itself;
        // `isType_ (A.Generalized …)` and `checkConstructorType` leave it at
        // the ambient `NoGeneralize`.  Setting it here made every `_` in a
        // signature that mentions a `variable` generalisable, so
        // `postulate X : (A → A) → Set _` was accepted at
        // `X : {ℓ₁ : Level} → … → Set ℓ₁` where agda reports
        // `UnsolvedMetaVariables` (a wrong accept; generalize-tel-oracle
        // `RejUnderscoreInGeneralisedSig`), and `P : (A → A) → Set _;
        // P _ = Set` was rejected.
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

/// `generalizeTelescope` (`Generalize.hs:171-230`), for the one caller this
/// port has: `checkAxiom`'s `checkGeneralizeTelescope … $ \ genParams ptel ->
/// do t <- workOnTypes $ isType_ e; return (genParams, size ptel, abstract ptel t)`
/// on a `data`/`record` signature.
///
/// ```haskell
/// generalizeTelescope vars typecheckAction ret = withGenRecVar $ \ genRecMeta -> do
///   ((cxtNames, tel, letbinds, anons), namedMetas, allmetas) <-
///     createMetasAndTypeCheck (Map.keysSet vars) $ typecheckAction $ \ tel -> do
///       xs <- take' (size tel) <$> getContextNames'
///       …; return (xs, tel, lbs, anons)
///   (genTel, genTelNames, sub) <- computeGeneralization genRecMeta namedMetas allmetas
///   let boundVar q = fromMaybe __IMPOSSIBLE__ $ Map.lookup q vars
///       genTelVars = (map . fmap) boundVar genTelNames
///   tel' <- applySubst sub <$> instantiateFull tel
///   …
///   updateContext sub (cxPrepend genTelCxt . cxDrop 1) $
///     updateContext (raiseS (size tel')) (cxPrepend newTelCxt) $
///       … $ ret genTelVars $ abstract genTel tel'
/// ```
///
/// The parameter telescope Θ is checked *inside* the bracket, with every
/// `variable` it mentions a meta; the continuation `body` is run *after*
/// generalisation, in `Γ Δ Θρ`, so the metas it creates are not generalised
/// (`ret` is outside `createMetasAndTypeCheck` upstream too).  `Δ`'s entries
/// are bound under the local names the scope checker minted for the
/// variables (`A.GeneralizeTel`'s map), so the signature's *type* — where a
/// `variable` is an ordinary bound name (`GenTel`, then `toAbstract t`) —
/// resolves to the generalised parameter.
///
/// # What this does not do, and refuses instead
///
/// * Upstream's `updateContext` also carries the telescope's `let` bindings
///   (#3470) and anonymous modules (#6916) across.  A `data`/`record`
///   telescope has no `let` (the scope checker rejects one), and one that
///   reaches this caller is refused; for a module telescope see
///   [`generalize_telescope`].
/// * The continuation cannot return anything that lives in the rewritten
///   context; it returns the signature's type, which is closed over `Γ Δ Θρ`
///   and abstracted at once.  A module telescope (`newSection`), whose
///   continuation checks a whole module body, is a different caller and
///   still refuses (`rules/decl.rs`'s `check_section`).
///
/// Returns `genTelVars` (each generalised parameter's bound name, or `None`
/// for one generalised from an unnamed meta), `size ptel` (generalised
/// parameters plus Θ) and `abstract ptel t`.
pub fn generalize_telescope_sig(
    tc: &mut Tc<'_>,
    gtel: &agda_syntax::abstract_syntax::GeneralizeTelescope,
    body: impl FnOnce(&mut Tc<'_>) -> TCM<Type>,
) -> TCM<(Vec<Option<agda_syntax::abstract_syntax::name::NameId>>, u32, Type)> {
    generalize_telescope(tc, gtel, false, |tc, gen_vars, ptel| {
        let t = body(tc)?;
        // `abstract (abstract genTel tel') t`.
        let n_pars = ptel.len() as u32;
        let t = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &ptel, t);
        Ok((gen_vars, n_pars, t))
    })
}

/// `generalizeTelescope vars typecheckAction ret` (`Generalize.hs:171-230`),
/// for any continuation: `ret` runs in `Γ Δ Θρ` and is handed `genTelVars`
/// and `abstract genTel tel'`.  [`generalize_telescope_sig`] is the
/// `checkAxiom` caller; `rules::decl::check_section` (`newSection`) is the
/// other.  See [`generalize_telescope_sig`] for the algorithm.
///
/// # A `let` in the telescope (`section`)
///
/// A module telescope may hold `let`s (a `data`/`record` telescope may not:
/// `IllegalLetInTelescope`), and `section` says this is one.  Upstream takes
/// two things across the change of context from `Γ (r : R) Θ` to `Γ Δ Θρ`:
///
/// ```haskell
/// -- And we shouldn't forget about the let-bindings (#3470)
/// --   Γ (r : R) Θ ⊢ letbinds
/// --   Γ Δ Θρ      ⊢ letbinds' = letbinds(lift |Θ| ρ)
/// letbinds' <- applySubst (liftS (size tel) sub) <$> instantiateFull letbinds
/// …
/// updateContext sub (cxPrepend genTelCxt . cxDrop 1) $
///   updateContext (raiseS (size tel')) (cxPrepend newTelCxt) $
///     flip (foldr $ uncurry withAnonymousModule) newAnonymousModules $
///     flip (foldr addLet) letbinds' $
///     ret genTelVars $ abstract genTel tel'
/// ```
///
/// * The let-bindings, substituted: [`telescope_let_bindings`] collects every
///   `let` the telescope bound, whichever binding made it.
/// * A module the telescope made (`(open M args)`, `(let module N = M args)`;
///   stdlib `Data.Tree.AVL.Indexed.Relation.Unary.Any.Properties.Singleton`'s
///   `module _ {V : Value v} (open Value V renaming (family to Val)) k
///   (v : Val k) (l<k<u : l < k < u)` with `l`, `u` generalised).  Its copies
///   are abstracted over `Γ (r : R)` and the binders before the `let`
///   (`checkLetBinding'`'s `new`), and stay so (upstream's `TODO #6916`): a
///   use after the telescope applies them to `r` *as `ρ` sees it* and to
///   those binders.  Upstream gets that from `updateContext sub`, which
///   composes every checkpoint — the one the copies' section was added at
///   among them — with `ρ`, and from re-installing the anonymous modules the
///   telescope added.  This port rebuilds the context instead of rewriting
///   it, so when the telescope added an anonymous module the continuation is
///   entered under a checkpoint that hangs off the telescope's own, with
///   substitution `lift |Θ| ρ`: `Γ Δ Θρ ⊢ lift |Θ| ρ : Γ (r : R) Θ`.  With no
///   such module nothing is re-rooted and the continuation runs as before.
pub fn generalize_telescope<R>(
    tc: &mut Tc<'_>,
    gtel: &agda_syntax::abstract_syntax::GeneralizeTelescope,
    section: bool,
    ret: impl FnOnce(
        &mut Tc<'_>,
        Vec<Option<agda_syntax::abstract_syntax::name::NameId>>,
        Telescope,
    ) -> TCM<R>,
) -> TCM<R> {
    use agda_syntax::abstract_syntax as a;

    // Θ's binders, in order: the names the continuation's context gives them
    // (`getContextNames'`), and the abstract `NameId`s an `A.Var` resolves by.
    let mut binders: Vec<(Symbol, a::name::NameId)> = Vec::new();
    for b in gtel.telescope.iter() {
        match b {
            // A `let` binds no parameter.  In a `data`/`record` telescope the
            // scope checker has already rejected it (`ensureNoLetStms`).
            a::TypedBinding::TLet(l) if section => {
                // A module macro *after* a binder of the same telescope: only
                // a top-level module's telescope has that shape (a nested
                // module starts a wrapper module at the `let`).  agda 2.9.0
                // dies on it with an internal error (`__IMPOSSIBLE__` at
                // Rules/LHS.hs:685, measured on
                // `module T (k : Nat) (open R l) (q : Q l) where` with a
                // definition in the body), so there is no verdict to agree
                // with and it is refused.
                if !binders.is_empty()
                    && l.bindings.iter().any(|b| matches!(b, a::LetBinding::LetApply(_)))
                {
                    return Err(TCErr::NotImplemented(
                        "a module macro after a binder in a generalising top-level \
                         module telescope (agda 2.9.0: internal error, Rules/LHS.hs:685)",
                    ));
                }
            }
            a::TypedBinding::TLet(_) => {
                return Err(TCErr::NotImplemented(
                    "a `let` in a generalising data/record telescope \
                     (Generalize.hs generalizeTelescope's letbinds, #3470)",
                ))
            }
            a::TypedBinding::TBind(tb) => {
                for x in tb.names.iter() {
                    let n = x.thing.thing.name.un_bind();
                    binders.push((agda_utils::intern(&n.to_arg_name()), n.id));
                }
            }
        }
    }
    let k = binders.len();

    // `boundVar q = Map.lookup q vars`.
    let bound: FxHashMap<QNameId, a::name::NameId> = gtel
        .vars
        .iter()
        .map(|(q, y)| (tc.st.terms.intern_qname(q.clone()), y.id))
        .collect();
    let names = crate::rules::decl::generalizable_names(tc, gtel.vars.keys());

    // `anonymousModulesBefore <- viewTC eAnonymousModules`.
    let anons_before = tc.env.cold.anonymous_modules;
    let (gen_tel, gen_tel_names, theta, letbinds, rebase) = with_gen_rec_var(tc, |tc, gen_rec_meta| {
        let mut st = GenState::default();
        let meta_lo = tc.st.meta_count();
        let genvals = create_gen_values(tc, &mut st, &names)?;
        // The name stack as the telescope starts: every `let` above it at the
        // continuation was bound by the telescope.
        let base = tc.env.vars.clone();
        // `createMetasAndTypeCheck s $ typecheckAction $ \ tel -> do
        //    xs <- take (size tel) <$> getContextNames'
        //    lbs <- getLetBindings   -- valid in the current context
        //    anons <- viewTC eAnonymousModules
        //    return (xs, tel, lbs, anons)`;
        // `eGeneralizeMetas` stays as it is (see [`generalize_type_`]).
        let (theta, letbinds, anons, cp_theta) = tc.scoped(
            |e| {
                let cold = std::rc::Rc::make_mut(&mut e.cold);
                cold.generalized_vars = Some(std::rc::Rc::new(genvals));
            },
            |tc| {
                let ret = |tc: &mut Tc<'_>| {
                    let full = tc.context_telescope();
                    let n = full.entries.len();
                    if n < k {
                        return crate::monad::base::impossible();
                    }
                    let lbs = telescope_let_bindings(tc, &base)?;
                    Ok((
                        Tele { entries: full.entries[n - k..].to_vec() },
                        lbs,
                        tc.env.cold.anonymous_modules,
                        tc.env.current_checkpoint,
                    ))
                };
                // `newSection`'s telescope is a section telescope: a module
                // macro may stand in it (`check_section_telescope`).
                if section {
                    crate::rules::decl::check_section_telescope(tc, &gtel.telescope, ret)
                } else {
                    crate::rules::decl::check_telescope(tc, &gtel.telescope, ret)
                }
            },
        )?;
        let (gen_tel, gen_tel_names, sub) =
            compute_generalization(tc, &st, gen_rec_meta, meta_lo)?;
        // `tel' <- applySubst sub <$> instantiateFull tel`.
        let theta = instantiate_full_tele(tc, &theta)?;
        let theta = crate::substitute::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, sub, &theta);
        // "And we shouldn't forget about the let-bindings (#3470)":
        //   Γ (r : R) Θ ⊢ letbinds
        //   Γ Δ Θρ      ⊢ letbinds' = letbinds(lift |Θ| ρ)
        // `letbinds' <- applySubst (liftS (size tel) sub) <$> instantiateFull letbinds`.
        let lsub = crate::substitute::lift_s(&mut tc.st.terms, k as u32, sub);
        let mut letbinds2 = Vec::with_capacity(letbinds.len());
        for (name, v, t, modality, inst) in letbinds {
            let v = instantiate_full(tc, v)?;
            let t = instantiate_full_ty(tc, t)?;
            let v = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, lsub, v);
            let t = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, lsub, t);
            letbinds2.push((name, v, t, modality, inst));
        }
        // `newAnonymousModules`: the telescope added some exactly when the
        // list grew.  Then the continuation needs the telescope's checkpoint
        // (the copies' section hangs off it) and `lift |Θ| ρ` from it.
        let rebase = (anons != anons_before).then_some((cp_theta, lsub, anons));
        Ok((gen_tel, gen_tel_names, theta, letbinds2, rebase))
    })?;

    // `genTelVars = (map . fmap) boundVar genTelNames`.  A name the map does
    // not have is `__IMPOSSIBLE__` upstream; here it is `None`, i.e. a binder
    // nothing can refer to, which can only make the continuation reject.
    let gen_vars: Vec<Option<a::name::NameId>> = gen_tel_names
        .iter()
        .map(|q| q.and_then(|q| bound.get(&q).copied()))
        .collect();

    // `Γ ⊢ Δ` then `Γ Δ ⊢ Θρ`: bind both, named, and run the continuation.
    //
    // `cxtEntry (mname, dom) = do name <- maybe (setNotInScope <$> freshName_ s)
    // return mname` (`Generalize.hs:198-201`): a parameter generalised from an
    // *unnamed* meta (e.g. the level `A.ℓ` of `variable A : Type ℓ` when `ℓ`
    // itself is not mentioned) still gets a context name upstream, a fresh
    // one that is not in scope.  No source text can spell it, but
    // `getContextNames'` hands it to reflection (`ReflectedToAbstract`), whose
    // `A.Var` then resolves through `getVarInfo` by that name.  Binding the
    // entry with no name instead made every reflected term that mentions it
    // (e.g. `quoteTC f` inside `unquoteDef`, in a generalising module) fail
    // with "variable A.ℓ is not in scope".  `genTelVars` itself, what `ret`
    // is handed, stays `Nothing` for these, as upstream.
    let mut entries: Vec<(Option<a::name::NameId>, TeleEntry)> = Vec::with_capacity(gen_tel.len() + k);
    for (e, v) in gen_tel.entries.iter().zip(gen_vars.iter()) {
        let id = match v {
            Some(id) => *id,
            None => {
                use agda_syntax::abstract_syntax::name::MkName;
                let s = agda_utils::resolve(e.name);
                let n = (&*s).mk_name(
                    agda_syntax::position::Range::None,
                    agda_syntax::common::NameId::EMPTY,
                );
                tc.st.fresh_name_like(&n).id
            }
        };
        entries.push((Some(id), *e));
    }
    for (e, (s, id)) in theta.entries.iter().zip(binders.iter()) {
        entries.push((Some(*id), TeleEntry { name: *s, dom: e.dom }));
    }
    // `ret genTelVars $ abstract genTel tel'`, in `Γ Δ Θρ`.
    let mut ptel = gen_tel.clone();
    ptel.entries.extend(theta.entries.iter().copied());
    // `flip (foldr addLet) letbinds' $ ret genTelVars $ abstract genTel tel'`.
    bind_named_entries(tc, &entries, |tc| {
        let Some((cp_theta, lsub, anons)) = rebase else {
            return add_let_bindings(tc, &letbinds, |tc| ret(tc, gen_vars, ptel));
        };
        // `updateContext sub (cxPrepend genTelCxt . cxDrop 1) $
        //    updateContext (raiseS (size tel')) (cxPrepend newTelCxt) $
        //      flip (foldr $ uncurry withAnonymousModule) newAnonymousModules $ …`:
        // every checkpoint of `Γ (r : R) Θ`, composed with `lift |Θ| ρ`, is
        // a checkpoint of `Γ Δ Θρ`.  One new checkpoint under the
        // telescope's does that for all of them.
        let cp = tc.st.new_checkpoint(cp_theta, lsub);
        tc.scoped(
            |e| {
                e.current_checkpoint = cp;
                std::rc::Rc::make_mut(&mut e.cold).anonymous_modules = anons;
            },
            |tc| add_let_bindings(tc, &letbinds, |tc| ret(tc, gen_vars, ptel)),
        )
    })
}

/// One `let` binding of a generalised telescope, valid in the context the
/// telescope's continuation ran in: name, value, type, modality, instance.
type TelLet = (
    agda_syntax::abstract_syntax::name::NameId,
    TermId,
    Type,
    agda_syntax::common::Modality,
    bool,
);

/// `getLetBindings` at the end of the telescope, restricted to the bindings
/// the telescope itself made (everything on the name stack above `base`):
/// each value and type raised to the full context, oldest first.
///
/// A binding stored relative to a checkpoint (`open_at`, only made by
/// `rules::def::flatten_gamma`) is refused; a module telescope never makes
/// one.
fn telescope_let_bindings(
    tc: &mut Tc<'_>,
    base: &Option<std::rc::Rc<crate::rules::VarStack>>,
) -> TCM<Vec<TelLet>> {
    let top_bound = tc.env.vars.as_ref().map_or(0, |n| n.bound);
    let mut out = Vec::new();
    let mut cur = tc.env.vars.clone();
    while let Some(node) = cur {
        if base.as_ref().is_some_and(|b| std::rc::Rc::ptr_eq(b, &node)) {
            cur = Some(node);
            break;
        }
        if let crate::rules::VarEntry::Let { name, value, ty, modality, instance, open_at, inserted: _ } = &node.entry {
            if open_at.is_some() {
                return Err(TCErr::NotImplemented(
                    "a checkpoint-relative let binding in a generalised telescope",
                ));
            }
            // The value lives in the context of this node; `bound` counts the
            // `Bound` entries at or below it.
            let above = top_bound - node.bound;
            let rho = crate::substitute::raise_s(&mut tc.st.terms, above);
            let v = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, value.get());
            let t = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, ty.get());
            out.push((*name, v, t, modality.clone(), instance.is_some()));
        }
        cur = node.parent.clone();
    }
    // Ran off the bottom without meeting `base`: the telescope did not push
    // onto the stack it started from.
    if base.is_some() && cur.is_none() {
        return crate::monad::base::impossible();
    }
    out.reverse();
    Ok(out)
}

/// `foldr addLet letbinds'`: bind them oldest first, each in the full context.
fn add_let_bindings<R>(
    tc: &mut Tc<'_>,
    lbs: &[TelLet],
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let Some(((name, v, t, modality, inst), rest)) = lbs.split_first() else {
        return k(tc);
    };
    crate::rules::add_let_binding(tc, *name, *v, *t, modality.clone(), *inst, |tc| {
        add_let_bindings(tc, rest, k)
    })
}

/// `cxPrepend`, for [`generalize_telescope_sig`]: bind each entry under its
/// abstract name (or none) and run `k` innermost.  Depth is the number of
/// parameters in one signature, a source-bounded quantity.
fn bind_named_entries<R>(
    tc: &mut Tc<'_>,
    entries: &[(Option<agda_syntax::abstract_syntax::name::NameId>, TeleEntry)],
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let Some(((id, e), rest)) = entries.split_first() else {
        return k(tc);
    };
    crate::rules::add_context_var(tc, *id, CxEntry { name: e.name, dom: e.dom }, |tc| {
        bind_named_entries(tc, rest, k)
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
        let Term::Con(c, _, _) = tc.st.terms.view(head) else {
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
        assert!(matches!(tc.st.terms.view(arg(&spine[0])), Term::Var(1, _)));
        assert!(matches!(tc.st.terms.view(arg(&spine[1])), Term::Var(0, _)));
        assert!(matches!(tc.st.terms.view(arg(&spine[2])), Term::Dummy(..)));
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
