//! `Agda.TypeChecking.Injectivity`: constructor-headedness of functions
//! defined by pattern matching, and its use to solve constraints that are
//! blocked on an application of such a function.
//!
//! ```text
//! isZero : Nat → Bool
//! isZero zero    = true
//! isZero (suc n) = false
//! ```
//!
//! is constructor-headed: every right-hand side has a distinct constructor
//! head.  So on `isZero ?X = false`, blocked on `?X`, we learn `?X = suc ?Y`.
//!
//! The two halves:
//!
//! * [`check_injectivity`] (`checkInjectivity`, run by `Rules/Def.hs` on a
//!   function's checked clauses) computes the [`FunctionInverse`] stored in
//!   [`crate::monad::state::FunctionData::inv`];
//! * [`use_injectivity`] (`useInjectivity`, called by `compareAtom` when
//!   exactly one side is blocked) reads it back.
//!
//! # Soundness
//!
//! Inverting a function *solves* metas: it commits to the unique clause whose
//! head matches.  Every restriction upstream places on that is reproduced
//! here, and where this port could not reproduce a step exactly it does
//! *less*, so that the comparison falls back to being postponed:
//!
//! * `reduceHead`'s one-step unfolding of an alias is done by `whnf` with the
//!   environment's `envReduceDefs` narrowed to that one name, so arguments that
//!   only match after unfolding *another* definition stay stuck.  The clause's
//!   head is then the alias itself — a `Function`, so no head at all — and an
//!   unknown head is a candidate for every inversion, which only ever stops one.
//! * `unfoldDefinitionStep`'s progress check is a `whnf`: if the result is
//!   still headed by the inverted function the inversion is rolled back, even
//!   when upstream's single step would have counted as progress.
//! * A candidate clause with a projection or `DefP` pattern is not inverted
//!   (upstream's `getOriginalProjection` and the cubical `DefP` are not here).
//! * An `abstract` function has no inverse, as upstream's `defInverse` of an
//!   `AbstractDefn`.
//! * The second injectivity pass `Rules/Decl.hs` runs after termination
//!   checking is not run.  It can only turn unknown heads into known ones, so
//!   omitting it inverts less, never more.
//! * Upstream checks two *blocked* sides for definitional equality and fails
//!   if they are not; this port keeps postponing those (see `conversion::atom`).

use crate::conversion::{CompareAs, CompareDirection};
use crate::monad::base::{Comparison, Tc, TCM};
use crate::monad::state::{Defn, Polarity};
use crate::syntax_internal::{
    Blocked, Clause, DeBruijnPattern, Elim, Pattern, Sort, Term, TermId, Tier, Type,
};
use crate::syntax_internal::{Blocker, QNameId};
use agda_syntax::common::{ConOrigin, NamedArg};
use std::rc::Rc;

/* -------------------------------------------------------------------------- */
/* Data                                                                       */
/* -------------------------------------------------------------------------- */

/// `TermHead`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TermHead {
    SortHead,
    PiHead,
    ConsHead(QNameId),
    /// A de Bruijn variable, or — in a stored map — a top-level argument
    /// position (see `topLevelArg`).
    VarHead(u32),
    UnknownHead,
}

/// `InversionMap Clause`: each head with the clauses that produce it.
///
/// A `Vec` rather than a `Map`: lookups are by key and the number of distinct
/// heads is the number of clauses, which is small.  Order is irrelevant —
/// every reader asks only "none, one, or several".
pub type InversionMap = Vec<(TermHead, Vec<Clause>)>;

/// `FunctionInverse`.
#[derive(Clone, Debug, Default)]
pub enum FunctionInverse {
    #[default]
    NotInjective,
    Inverse(Rc<InversionMap>),
}

fn join_into(m: &mut InversionMap, h: TermHead, mut cs: Vec<Clause>) {
    if let Some((_, v)) = m.iter_mut().find(|(k, _)| *k == h) {
        v.append(&mut cs);
    } else {
        m.push((h, cs));
    }
}

/* -------------------------------------------------------------------------- */
/* Patterns                                                                   */
/* -------------------------------------------------------------------------- */

/// `properlyMatching' False False`, iteratively.
fn properly_matching(tc: &Tc<'_>, p: &DeBruijnPattern) -> bool {
    let mut stack: Vec<&DeBruijnPattern> = vec![p];
    while let Some(p) = stack.pop() {
        match p {
            // `ConP con ci ps | conPRecord ci -> isNothing <$> isEtaRecordConstructor
            //   (conName con) `or2M` anyM (properlyMatching . namedArg) ps
            //   | otherwise -> return True`
            Pattern::ConP(c, ci, ps) => {
                if !ci.record {
                    return true;
                }
                let name = tc.st.terms.con_head(*c).name;
                if !is_eta_record_con(tc, name) {
                    return true;
                }
                for a in ps.iter() {
                    stack.push(&a.thing.thing);
                }
            }
            Pattern::LitP(..) | Pattern::DefP(..) => return true,
            // `ProjP{} -> return projP` with `projP = False`.
            Pattern::ProjP(..) => {}
            Pattern::VarP(..) | Pattern::DotP(..) | Pattern::IApplyP(..) => {}
        }
    }
    false
}

fn is_eta_record_con(tc: &Tc<'_>, c: QNameId) -> bool {
    match tc.st.def_id(c).and_then(|i| tc.st.definition(i)) {
        Some(d) => match &d.the_def {
            Defn::Constructor(cd) => crate::conversion::is_eta_record(tc, cd.data_name),
            _ => false,
        },
        None => false,
    }
}

/// Does any pattern (at any depth) satisfy `p`?
fn any_pattern(pats: &[NamedArg<DeBruijnPattern>], p: impl Fn(&DeBruijnPattern) -> bool) -> bool {
    let mut stack: Vec<&DeBruijnPattern> = pats.iter().map(|a| &a.thing.thing).collect();
    while let Some(q) = stack.pop() {
        if p(q) {
            return true;
        }
        if let Pattern::ConP(_, _, ps) | Pattern::DefP(_, _, ps) = q {
            for a in ps.iter() {
                stack.push(&a.thing.thing);
            }
        }
    }
    false
}

/// `topLevelArg`: which top-level argument position is exactly the variable
/// with de Bruijn index `i`.
fn top_level_arg(c: &Clause, i: u32) -> Option<TermHead> {
    let mut found = None;
    for (n, a) in c.named_pats.iter().enumerate() {
        if let Pattern::VarP(_, v) = &a.thing.thing {
            if v.index == i {
                if found.is_some() {
                    // Upstream's `_:_:_ -> __IMPOSSIBLE__`: refuse rather
                    // than guess.
                    return None;
                }
                found = Some(TermHead::VarHead(n as u32));
            }
        }
    }
    found
}

/* -------------------------------------------------------------------------- */
/* Heads                                                                      */
/* -------------------------------------------------------------------------- */

/// `canonicalName` on a constructor: the source constructor of a copy.
fn canonical_con(tc: &Tc<'_>, c: QNameId) -> QNameId {
    match tc.st.def_id(c).and_then(|i| tc.st.definition(i)) {
        Some(d) => match &d.the_def {
            Defn::Constructor(cd) => tc.st.terms.con_head(cd.src_con).name,
            _ => c,
        },
        None => c,
    }
}

/// `isPathCons`: a path constructor of a higher inductive type.
fn is_path_cons(tc: &Tc<'_>, c: QNameId) -> bool {
    let Some(d) = tc.st.def_id(c).and_then(|i| tc.st.definition(i)) else {
        return false;
    };
    let Defn::Constructor(cd) = &d.the_def else {
        return false;
    };
    match tc.st.def_id(cd.data_name).and_then(|i| tc.st.definition(i)) {
        Some(dd) => match &dd.the_def {
            Defn::Datatype(dt) => dt.path_cons.contains(&c),
            _ => false,
        },
        None => false,
    }
}

/// `isUnstableDef` (`TypeChecking/Injectivity.hs:136`): a matchable
/// definition, or constructor, which reduces based on interval
/// substitutions -- the six cubical primitives upstream names, and a
/// function that is a generated Kan operation (`funIsKanOp`).
///
/// This port once treated *every* primitive as unstable.  That made
/// `headSymbol'` give no head for a neutral `m * suc k` (`_*_` is the
/// primitive NATTIMES), so `_+_`'s inversion map lost its variable head and
/// `_ + m * suc k = k + m * suc k` was never inverted: a wrong reject of
/// stdlib's `Data.Nat.Properties` (`*-cancelʳ-≤`), which `agda` accepts.
fn is_unstable_def(tc: &Tc<'_>, g: QNameId) -> bool {
    use agda_syntax::builtin::PrimitiveId as P;
    let prims = [P::PrimHComp, P::PrimComp, P::PrimTrans, P::PrimGlue, P::Prim_glue, P::Prim_glueU];
    if prims
        .iter()
        .any(|&p| crate::monad::builtin::get_primitive_name(tc.st, p) == Some(g))
    {
        return true;
    }
    match tc.st.def_id(g).and_then(|i| tc.st.definition(i)) {
        Some(d) => match &d.the_def {
            Defn::Function(fd) => fd.is_kan_op.is_some(),
            _ => false,
        },
        // Not upstream (`getConstInfo` would fail there): an unknown name
        // gets no head, the conservative direction.
        None => true,
    }
}

/// The definition with any `AbstractDefn` wrappers removed, as
/// `ignoreAbstractMode $ getConstInfo` sees it.
fn concrete(d: &Defn) -> &Defn {
    let mut d = d;
    while let Defn::AbstractDefn(inner) = d {
        d = inner;
    }
    d
}

/// `reduceHead`: unfold only aliases — single-clause, terminating, not
/// delayed functions — and module copies of data and record types.
fn reduce_head(tc: &mut Tc<'_>, v: TermId) -> TCM<TermId> {
    let mut v = v;
    // Each round unfolds one terminating alias, so this is bounded by the
    // chain of aliases; the cap is the usual belt to the braces.
    for _ in 0..1024 {
        v = crate::conversion::atom::constructor_form(tc, v);
        let Term::Def(f, _) = tc.st.terms.view(v) else {
            return Ok(v);
        };
        let unfoldable = match tc.st.def_id(f).and_then(|i| tc.st.definition(i)) {
            Some(d) => match &d.the_def {
                Defn::Function(fd) => {
                    fd.clauses.len() == 1 && fd.terminates == Some(true)
                }
                Defn::Datatype(dt) => dt.clause.is_some(),
                Defn::Record(rd) => rd.clause.is_some(),
                _ => false,
            },
            None => false,
        };
        if !unfoldable {
            return Ok(v);
        }
        // `Function{ funClauses = [ _ ], funTerminates = Just True } ->
        // unfoldDefinitionE reduceHead v0 f es` (`Injectivity.hs`,
        // `reduceHead`): one `unfoldDefinitionStep` of the alias, whose match
        // forces the arguments it inspects with the ordinary reducer, and
        // `reduceHead` again on the unevaluated result.  The narrowed `whnf`
        // below could not unfold *another* definition in an argument, so
        // `inc x /ℚ inc y = inc x *ℚ invℚ (inc y)` had `_*ℚ_` for a head
        // (unknown) where upstream has the constructor `inc`, and `?a /ℚ x =
        // x /ℚ x` was never taken apart (`useInjectivity`'s `f us == f vs`
        // arm needs `not canReduceToSelf`; 1lab `Data.Rational.Properties`).
        let is_fun = matches!(
            tc.st.def_id(f).and_then(|i| tc.st.definition(i)).map(|d| &d.the_def),
            Some(Defn::Function(_))
        );
        if is_fun {
            let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
            match crate::reduce::unfold_definition_step_simplify(tc, f, &es)? {
                Some((_, r)) => {
                    v = r;
                    continue;
                }
                // `NoReduction`.
                None => return Ok(v),
            }
        }
        // `unfoldDefinitionE reduceHead (Def f []) f es`, one name at a time:
        // see the module header.  A fresh scratch node, so that the narrowed
        // result can never be written to the whnf memo under `v`'s id.
        let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
        let fresh = tc.st.terms.def(Tier::Scratch, f, &es);
        let only: rustc_hash::FxHashSet<QNameId> = std::iter::once(f).collect();
        let r = tc.scoped(
            |e| {
                Rc::make_mut(&mut e.cold).reduce_defs =
                    crate::monad::base::ReduceDefs::OnlyReduceDefs(Rc::new(only))
            },
            |tc| crate::reduce::whnf(tc, fresh),
        )?;
        let r = *r.value();
        if let Term::Def(g, _) = tc.st.terms.view(r) {
            if g == f {
                // `NoReduction`.
                return Ok(r);
            }
        }
        v = r;
    }
    Ok(v)
}

/// `headSymbol`: the head of a clause body, for the inversion map.
fn head_symbol(tc: &mut Tc<'_>, v: TermId) -> TCM<Option<TermHead>> {
    let v = reduce_head(tc, v)?;
    let v = crate::conversion::atom::constructor_form(tc, v);
    Ok(match tc.st.terms.view(v) {
        Term::Def(f, _) => {
            let Some(d) = tc.st.def_id(f).and_then(|i| tc.st.definition(i)) else {
                return Ok(None);
            };
            match concrete(&d.the_def) {
                Defn::Datatype(_) | Defn::Record(_) | Defn::DataOrRecSig { .. } => {
                    Some(TermHead::ConsHead(f))
                }
                // "Don't treat axioms in the current mutual block as
                // constructors (they might have definitions we don't know
                // about yet)."
                Defn::Axiom { .. } => {
                    let in_block = match tc.env.cold.mutual_block {
                        Some(mb) => tc.st.mutual_block(mb).contains(&f),
                        None => false,
                    };
                    if in_block {
                        None
                    } else {
                        Some(TermHead::ConsHead(f))
                    }
                }
                Defn::Function(_) | Defn::Primitive(_) => None,
                Defn::GeneralizableVar { .. } | Defn::Constructor(_) | Defn::AbstractDefn(_) => {
                    None
                }
            }
        }
        Term::Con(c, _, _) => {
            let q = canonical_con(tc, tc.st.terms.con_head(c).name);
            if is_path_cons(tc, q) {
                None
            } else {
                Some(TermHead::ConsHead(q))
            }
        }
        Term::Sort(_) => Some(TermHead::SortHead),
        Term::Pi(..) => Some(TermHead::PiHead),
        // "Only naked variables."
        Term::Var(i, _) if tc.st.terms.spine(v).is_empty() => Some(TermHead::VarHead(i)),
        _ => None,
    })
}

/// `headSymbol'`: full whnf, neutral terms rigid.  Used on the arguments of an
/// injective function and on the other side of the comparison.
fn head_symbol_prime(tc: &mut Tc<'_>, v: TermId) -> TCM<Option<TermHead>> {
    let b = crate::reduce::whnf(tc, v)?;
    if matches!(b, Blocked::Blocked(..)) {
        return Ok(None);
    }
    let v = crate::conversion::atom::constructor_form(tc, *b.value());
    Ok(match tc.st.terms.view(v) {
        Term::Def(g, _) => {
            if is_unstable_def(tc, g) {
                None
            } else {
                Some(TermHead::ConsHead(g))
            }
        }
        Term::Con(c, _, _) => {
            let q = canonical_con(tc, tc.st.terms.con_head(c).name);
            if is_path_cons(tc, q) {
                None
            } else {
                Some(TermHead::ConsHead(q))
            }
        }
        Term::Var(i, _) => Some(TermHead::VarHead(i)),
        Term::Sort(_) => Some(TermHead::SortHead),
        Term::Pi(..) => Some(TermHead::PiHead),
        _ => None,
    })
}

/* -------------------------------------------------------------------------- */
/* checkInjectivity                                                           */
/* -------------------------------------------------------------------------- */

/// `isIrrelevantOrPropM` on a clause's `Arg Type`, with a blocked sort read
/// as "maybe" (`fromRight (const True)`).
fn maybe_irrelevant(tc: &mut Tc<'_>, t: &agda_syntax::common::Arg<Type>) -> TCM<bool> {
    if agda_syntax::common::is_irrelevant(&t.info) {
        return Ok(true);
    }
    let sb = crate::conversion::sorts::reduce_sort(tc, t.thing.sort)?;
    if matches!(sb, Blocked::Blocked(..)) {
        return Ok(true);
    }
    Ok(match tc.st.terms.view_sort(*sb.value()) {
        Sort::Univ(u, _) => u == crate::syntax_internal::Univ::UProp,
        Sort::MetaS(..) => true,
        _ => false,
    })
}

/// `checkInjectivity f cs`.
pub fn check_injectivity(tc: &mut Tc<'_>, f: QNameId, cs0: &[Clause]) -> TCM<FunctionInverse> {
    let _ = f;
    // "We can filter out absurd clauses."
    let cs: Vec<&Clause> = cs0.iter().filter(|c| c.body.is_some()).collect();
    // "We need at least one proper match to get injectivity started."
    let any_proper = cs.iter().any(|c| {
        c.named_pats
            .iter()
            .any(|a| properly_matching(tc, &a.thing.thing))
    });
    if !any_proper {
        return Ok(FunctionInverse::NotInjective);
    }
    // `checkInjectivity'`.
    let mut map: InversionMap = Vec::new();
    for c in cs {
        // `hasDefP` clauses are skipped.
        if any_pattern(&c.named_pats, |p| matches!(p, Pattern::DefP(..))) {
            continue;
        }
        let (Some(body), Some(tbody)) = (c.body, c.ty.as_ref()) else {
            continue;
        };
        // `guard (null ivars)`: an `IApply` copattern fails the whole check.
        if any_pattern(&c.named_pats, |p| matches!(p, Pattern::IApplyP(..))) {
            return Ok(FunctionInverse::NotInjective);
        }
        let maybe_irr = maybe_irrelevant(tc, tbody)?;
        let h = if maybe_irr {
            TermHead::UnknownHead
        } else {
            match head_symbol(tc, body)?.unwrap_or(TermHead::UnknownHead) {
                // `varToArg`: a variable head must be a top-level argument,
                // or the whole check fails (`MaybeT` `empty`).
                TermHead::VarHead(i) => match top_level_arg(c, i) {
                    Some(h) => h,
                    None => return Ok(FunctionInverse::NotInjective),
                },
                h => h,
            }
        };
        join_into(&mut map, h, vec![c.clone()]);
    }
    // Every non-absurd clause was skipped (`hasDefP`, or no type recorded).
    // Upstream keeps the empty map, whose every inversion is an immediate
    // conversion error; with nothing known about the clauses that is a
    // verdict this port does not want to reach from an omission of its own.
    if map.is_empty() {
        return Ok(FunctionInverse::NotInjective);
    }
    // "More than one unknown head: we can't really do anything in that case."
    if let Some((_, v)) = map.iter().find(|(h, _)| *h == TermHead::UnknownHead) {
        if v.len() >= 2 {
            return Ok(FunctionInverse::NotInjective);
        }
    }
    Ok(FunctionInverse::Inverse(Rc::new(map)))
}

/* -------------------------------------------------------------------------- */
/* functionInverse                                                            */
/* -------------------------------------------------------------------------- */

struct Inv {
    f: QNameId,
    args: Vec<Elim>,
    map: InversionMap,
}

/// `instantiateVarHeads`: turn argument positions into the heads of the
/// actual arguments.  `None` if any of them has no head.
fn instantiate_var_heads(
    tc: &mut Tc<'_>,
    es: &[Elim],
    m: &InversionMap,
) -> TCM<Option<InversionMap>> {
    let mut out: InversionMap = Vec::new();
    for (h, cs) in m {
        let h2 = match h {
            TermHead::VarHead(i) => match es.get(*i as usize) {
                Some(Elim::Apply(_, a)) => match head_symbol_prime(tc, *a)? {
                    Some(h) => h,
                    None => return Ok(None),
                },
                _ => return Ok(None),
            },
            h => *h,
        };
        join_into(&mut out, h2, cs.clone());
    }
    Ok(Some(out))
}

/// `isSuperRigid`: a head that no elimination can remove.
fn is_super_rigid(tc: &Tc<'_>, h: TermHead) -> bool {
    match h {
        TermHead::SortHead
        | TermHead::PiHead
        | TermHead::VarHead(_)
        | TermHead::UnknownHead => true,
        TermHead::ConsHead(q) => match tc.st.def_id(q).and_then(|i| tc.st.definition(i)) {
            Some(d) => match &d.the_def {
                Defn::Axiom { .. }
                | Defn::DataOrRecSig { .. }
                | Defn::AbstractDefn(_)
                | Defn::Datatype(_)
                | Defn::Record(_) => true,
                Defn::Function(_) | Defn::Primitive(_) | Defn::GeneralizableVar { .. } => false,
                Defn::Constructor(cd) => {
                    let ch = tc.st.terms.con_head(cd.src_con);
                    matches!(ch.data_record, agda_syntax::common::DataOrRecord::IsData)
                        || ch.fields.is_empty()
                }
            },
            None => false,
        },
    }
}

/// `checkOverapplication` (Agda issue 2944).
fn check_overapplication(tc: &Tc<'_>, es: &[Elim], m: InversionMap) -> InversionMap {
    let mut out: InversionMap = Vec::new();
    for (h, cs) in m {
        let over = cs.iter().any(|c| es.len() > c.named_pats.len());
        let h2 = if !over || is_super_rigid(tc, h) {
            h
        } else {
            TermHead::UnknownHead
        };
        join_into(&mut out, h2, cs);
    }
    out
}

/// `functionInverse` on a term in whnf.
fn function_inverse(tc: &mut Tc<'_>, blk: TermId) -> TCM<Option<Inv>> {
    let Term::Def(f, _) = tc.st.terms.view(blk) else {
        return Ok(None);
    };
    // `inv <- defInverse <$> getConstInfo f`: the *mode-sensitive* lookup.
    // Outside its `abstract`/`opaque` scope a function is an `AbstractDefn`
    // there, and `defInverse` of anything but a `Function` is
    // `NotInjective` — so an abstract or opaque function is never inverted
    // where its clauses are hidden, and is inverted inside its own block, as
    // upstream.  `visible_defn` is that lookup; a hidden or undecoded name is
    // `None`, i.e. no inverse.
    let inv = match crate::opacity::visible_defn(tc.st, &tc.env, f) {
        Some(Defn::Function(fd)) => fd.inv.clone(),
        // `defInverse` of a `Primitive` is its `primInv`: a builtin such as
        // NATPLUS keeps its defining function's inverse (`Rules/Builtin.hs:828`).
        Some(Defn::Primitive(pd)) => pd.inv.clone(),
        _ => FunctionInverse::NotInjective,
    };
    let FunctionInverse::Inverse(m) = inv else {
        return Ok(None);
    };
    let es: Vec<Elim> = tc.st.terms.spine(blk).to_vec();
    let Some(m) = instantiate_var_heads(tc, &es, &m)? else {
        return Ok(None);
    };
    let m = check_overapplication(tc, &es, m);
    Ok(Some(Inv { f, args: es, map: m }))
}

/* -------------------------------------------------------------------------- */
/* useInjectivity                                                             */
/* -------------------------------------------------------------------------- */

/// `maxInversionDepth = optInversionMaxDepth <$> pragmaOptions`
/// (`Monad/Options.hs:477-478`), default 50, set by
/// `--inversion-max-depth=N`.
fn max_inversion_depth(tc: &Tc<'_>) -> u32 {
    tc.st.pragma_options().inversion_max_depth
}

/// `useInjectivity dir blocker ty blk neu`.
///
/// Precondition: `blk` is in whnf and blocked on `blocker`; `neu` is in whnf
/// and not blocked.  Postponing is done by throwing `PatternErr(blocker)`:
/// the caller is inside `compareAtom`'s `catchConstraint`, which turns that
/// into upstream's `addConstraint blocker (ValueCmp cmp ty blk neu)`.
pub fn use_injectivity(
    tc: &mut Tc<'_>,
    dir: CompareDirection,
    blocker: Blocker,
    ty: CompareAs,
    blk: TermId,
    neu: TermId,
) -> TCM<()> {
    let depth_now = tc.env.cold.injectivity_depth + 1;
    tc.scoped(
        |e| Rc::make_mut(&mut e.cold).injectivity_depth = depth_now,
        move |tc| use_injectivity_go(tc, dir, blocker, ty, blk, neu),
    )
}

fn use_injectivity_go(
    tc: &mut Tc<'_>,
    dir: CompareDirection,
    blocker: Blocker,
    ty: CompareAs,
    blk: TermId,
    neu: TermId,
) -> TCM<()> {
    // `cmpApp`.
    let (cmp, flip) = match dir {
        CompareDirection::DirEq => (Comparison::CmpEq, false),
        CompareDirection::DirLeq => (Comparison::CmpLeq, false),
        CompareDirection::DirGeq => (Comparison::CmpLeq, true),
    };
    let fallback = blocker.clone();
    let Some(inv) = function_inverse(tc, blk)? else {
        return compare_fallback(tc, cmp, flip, &ty, blk, neu, fallback);
    };
    // "Injectivity might cause non-termination for unsatisfiable constraints
    // (#431, #3067)."
    // `Set.size <$> viewTC eActiveProblems`, as upstream would count it.
    let n_problems = match &tc.env.active_problems {
        Some(p) => tc.st.upstream_problem_count(p),
        None => 0,
    };
    let depth = std::cmp::max(n_problems, tc.env.cold.injectivity_depth);
    let max_depth = max_inversion_depth(tc);
    if depth > max_depth {
        let range = tc.env.cold.range;
        tc.st.warn(crate::monad::state::TCWarning {
            deferred: false,
            terms: crate::monad::state::PrintedTerms::No,
            name: "InversionDepthReached",
            range,
            context: None,
            message: format!(
                "Refusing to invert pattern matching of {} because the maximum depth ({}) has \
                 been reached.",
                tc.st.terms.qname(inv.f),
                max_depth
            )
            .into_boxed_str(),
        });
        return compare_fallback(tc, cmp, flip, &ty, blk, neu, fallback);
    }
    let f = inv.f;
    let can_reduce_to_self = inv
        .map
        .iter()
        .any(|(h, _)| *h == TermHead::ConsHead(f) || *h == TermHead::UnknownHead);

    // `f us == f vs  <=>  us == vs`, when `f` cannot be a head of `f us`.
    if let Term::Def(f2, _) = tc.st.terms.view(neu) {
        if f2 == f && !can_reduce_to_self {
            let f_ty = crate::conversion::atom::compute_def_head_type(tc, f)?;
            let pol = crate::conversion::atom::polarity_of(tc, cmp, f);
            let head = tc.st.terms.def(Tier::Scratch, f, &[]);
            let neu_args: Vec<Elim> = tc.st.terms.spine(neu).to_vec();
            let (a, b) = if flip {
                (neu_args, inv.args.clone())
            } else {
                (inv.args.clone(), neu_args)
            };
            return crate::conversion::elims::compare_elims(tc, &pol, &[], f_ty, head, &a, &b);
        }
    }
    // `f us == c vs`.
    let Some(hd) = head_symbol_prime(tc, neu)? else {
        return compare_fallback(tc, cmp, flip, &ty, blk, neu, fallback);
    };
    if hd == TermHead::ConsHead(f) && can_reduce_to_self {
        return compare_fallback(tc, cmp, flip, &ty, blk, neu, fallback);
    }
    let goal = Goal::Compare { flip, ty, neu, fallback };
    invert_function(tc, cmp, blk, inv, hd, goal)
}

/// `useInjectivity`'s `fallback`:
///
/// ```haskell
/// fallback = addConstraint blocker $ app (ValueCmp cmp ty) blk neu
/// ```
///
/// The constraint is the blocked side against the neutral one, in `whnf`
/// and in `useInjectivity`'s own orientation, not the one `compareAtom` was
/// called with: `compareAtom`'s `(_, Blocked b _) -> useInjectivity
/// (flipCmp $ fromCmp cmp) b t n m` parks `n = m` with the blocked `n` on
/// the left (`test/Fail/Issue4323`: `_m + n = n`, which later fails as
/// "The terms m + n and n").  The constraint is added here, so
/// `compareAtom`'s `catchConstraint` sees no pattern violation (under
/// `pureConversion` `addConstraint` is one, as there).
fn compare_fallback(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    flip: bool,
    ty: &CompareAs,
    blk: TermId,
    neu: TermId,
    blocker: Blocker,
) -> TCM<()> {
    let (u, v) = if flip { (neu, blk) } else { (blk, neu) };
    let (as_kind, ty) = crate::conversion::promote_as(tc, ty.clone());
    let lhs = tc.st.terms.promote(u);
    let rhs = tc.st.terms.promote(v);
    crate::constraints::add_constraint(
        tc,
        blocker,
        crate::monad::state::Constraint::ValueCmp { cmp, as_kind, ty, lhs, rhs },
    )
}

/// What `invertFunction`'s `fallback`, `err` and `success` continuations do,
/// for its two callers.
enum Goal {
    /// `useInjectivity` (`Injectivity.hs:395-397`):
    /// `fallback = addConstraint blocker (ValueCmp cmp ty blk neu)`
    /// ([`compare_fallback`]), `err` a failed comparison,
    /// `success blk' = compareAs cmp ty blk' neu`.
    Compare {
        flip: bool,
        ty: CompareAs,
        neu: TermId,
        fallback: Blocker,
    },
    /// `forcePiUsingInjectivity` (`Injectivity.hs:499-508`):
    /// `fallback = return ()`, `err = typeError (ShouldBePi t)`,
    /// `success _ = return ()`.
    ForcePi(Type),
}

impl Goal {
    fn fallback(&self, tc: &mut Tc<'_>, cmp: Comparison, blk: TermId) -> TCM<()> {
        match self {
            Goal::Compare { flip, ty, neu, fallback } => {
                compare_fallback(tc, cmp, *flip, ty, blk, *neu, fallback.clone())
            }
            Goal::ForcePi(_) => Ok(()),
        }
    }
}

/// `forcePiUsingInjectivity t` (`Injectivity.hs:499`):
///
/// ```haskell
/// forcePiUsingInjectivity t = reduceB t >>= \ case
///     Blocked _ blkTy -> do
///       let blk = unEl blkTy
///       inv <- functionInverse blk
///       blkTy <$ invertFunction CmpEq blk inv PiHead fallback err success
///     NotBlocked _ t -> return t
/// ```
///
/// Called by `checkArgumentsE` on a function type that is blocked; it may
/// solve metas (by inverting the one clause of the blocked function whose
/// right-hand side is a `Pi`), after which the caller re-reduces the type.
pub fn force_pi_using_injectivity(tc: &mut Tc<'_>, t: Type) -> TCM<()> {
    let b = crate::reduce::whnf(tc, t.term)?;
    let crate::syntax_internal::Blocked::Blocked(_, blk) = b else {
        return Ok(());
    };
    // `invertFunction _ _ NoInv _ fallback _ _ = fallback`.
    let Some(inv) = function_inverse(tc, blk)? else {
        return Ok(());
    };
    let t_red = Type { sort: t.sort, term: blk };
    invert_function(tc, Comparison::CmpEq, blk, inv, TermHead::PiHead, Goal::ForcePi(t_red))
}

/// `invertFunction cmp blk inv hd fallback err success`.
fn invert_function(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    blk: TermId,
    inv: Inv,
    hd: TermHead,
    goal: Goal,
) -> TCM<()> {
    // "Clauses with unknown heads are also possible candidates."
    let mut cands: Vec<&Clause> = Vec::new();
    for (h, cs) in &inv.map {
        if *h == hd || *h == TermHead::UnknownHead {
            cands.extend(cs.iter());
        }
    }
    let cl = match cands.as_slice() {
        // `err`: no clause can produce this head.
        [] => {
            return match &goal {
                Goal::Compare { flip, ty, neu, .. } => {
                    let (u, v) = if *flip { (*neu, blk) } else { (blk, *neu) };
                    crate::conversion::fail_conversion(tc, cmp, u, v, ty.clone())
                }
                Goal::ForcePi(t) => {
                    let p = tc.st.terms.promote_ty(*t);
                    crate::rules::type_error(tc, crate::monad::base::TypeError::ShouldBePi(p))
                }
            };
        }
        [cl] => (*cl).clone(),
        _ => return goal.fallback(tc, cmp, blk),
    };
    // Projections (upstream's `getOriginalProjection`) and cubical `DefP`s
    // are not inverted here; see the module header.
    if any_pattern(&cl.named_pats, |p| {
        matches!(p, Pattern::ProjP(..) | Pattern::DefP(..) | Pattern::IApplyP(..))
    }) {
        return goal.fallback(tc, cmp, blk);
    }

    // `speculateMetas fallback $ do …`.
    let mark = tc.st.undo_mark();
    match invert_clause(tc, cmp, &goal, &inv, &cl) {
        Ok(true) => {
            tc.st.commit(mark);
            Ok(())
        }
        Ok(false) => {
            tc.st.rollback(mark);
            goal.fallback(tc, cmp, blk)
        }
        // Upstream's `localTCStateSaving` does not restore the state when
        // the computation throws.
        Err(e) => {
            tc.st.commit(mark);
            Err(e)
        }
    }
}

/// The body of `speculateMetas`: `true` is `KeepMetas`, `false`
/// `RollBackMetas`.
fn invert_clause(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    goal: &Goal,
    inv: &Inv,
    cl: &Clause,
) -> TCM<bool> {
    let f = inv.f;
    let f_ty = crate::conversion::atom::compute_def_head_type(tc, f)?;
    // `ms <- map' unArg <$> newTelMeta tel`: one meta per clause variable, in
    // the current context, each typed by the earlier ones.
    let mut ms: Vec<TermId> = Vec::with_capacity(cl.tel.len());
    for e in &cl.tel.entries {
        let a = crate::rules::term::dom_type(tc, e.dom);
        let rev: Vec<TermId> = ms.iter().rev().copied().collect();
        let rho = crate::substitute::parallel_s(&mut tc.st.terms, &rev);
        let a = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, a);
        // `newTelMeta = newArgsMeta`, whose `newArgsMetaCtx''` makes each
        // meta with `applyDomToContext dom $ newValueMetaCtx …`
        // (`MetaVars.hs:358`): under the entry's modality, and *with*
        // `etaExpandMetaSafe`, so a clause variable of singleton record type
        // is solved on the spot (`Succeed/FlexRemoval`: `D₂ (unit₂ x)`
        // inverted at `x : Unit`).
        let modality = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).modality.clone();
        let (m, v) = crate::rules::modality::apply_modality_to_context(tc, &modality, |tc| {
            crate::meta_vars::new_value_meta_eta(tc, a)
        })?;
        // `setMetaNameSuggestion m (suffixNameSuggestion "" (absName
        // codom))` (`MetaVars.hs:370`): the meta is named after the clause
        // variable (`_x_13`, `_xs_14`).  Printing only, in
        // `PrintSites::meta_suggestions`, as `application::inserted_meta` does.
        let name = e.name;
        tc.st.suggest_meta_name(m, name, false);
        ms.push(v);
    }
    // `sub = parallelS (reverse ms)`: variable `j` of the clause telescope is
    // `ms[n-1-j]`.  A `VarP` with index `j` therefore becomes exactly that
    // meta, which is what upstream's `nextMeta` over the permuted `msAux`
    // hands out.
    let rev: Vec<TermId> = ms.iter().rev().copied().collect();
    let sub = crate::substitute::parallel_s(&mut tc.st.terms, &rev);
    let mut margs: Vec<Elim> = Vec::with_capacity(cl.named_pats.len());
    for a in cl.named_pats.iter() {
        let info = tc.st.terms.intern_arg_info(a.info.clone());
        let t = meta_pat(tc, sub, &ms, &a.thing.thing);
        margs.push(Elim::Apply(info, t));
    }
    // "Since we do not care for the value of non-variant metas here, we can
    // treat 'Nonvariant' as 'Invariant'."
    let mut pol = crate::conversion::atom::polarity_of(tc, cmp, f);
    for p in pol.iter_mut() {
        if *p == Polarity::Nonvariant {
            *p = Polarity::Covariant;
        }
    }
    // "The clause might not give as many patterns as there are arguments."
    let k = std::cmp::min(margs.len(), inv.args.len());
    let blk_args: Vec<Elim> = inv.args[..k].to_vec();
    let head = tc.st.terms.def(Tier::Scratch, f, &[]);
    crate::conversion::elims::compare_elims(tc, &pol, &[], f_ty, head, &margs, &blk_args)?;

    // "Check that we made progress": `unfoldDefinitionStep (Def f []) f
    // blkArgs`.  See the module header for why this is a `whnf`.
    let fresh = tc.st.terms.def(Tier::Scratch, f, &inv.args);
    let r = crate::reduce::whnf(tc, fresh)?;
    let blk2 = *r.value();
    if let Term::Def(g, _) = tc.st.terms.view(blk2) {
        if g == f {
            return Ok(false);
        }
    }
    // `success blk'`.
    if let Goal::Compare { flip, ty, neu, .. } = goal {
        let (u, v) = if *flip { (*neu, blk2) } else { (blk2, *neu) };
        crate::conversion::compare_as(tc, cmp, ty.clone(), u, v)?;
    }
    Ok(true)
}

/// `metaPat`: a clause pattern as a term, its variables replaced by the
/// metas.  Iterative over the pattern's depth.
fn meta_pat(
    tc: &mut Tc<'_>,
    sub: crate::syntax_internal::SubstId,
    ms: &[TermId],
    p: &DeBruijnPattern,
) -> TermId {
    enum Fr<'p> {
        Visit(&'p DeBruijnPattern),
        Con(crate::syntax_internal::ConHeadId, Vec<crate::syntax_internal::ArgInfoId>),
    }
    let n = ms.len();
    let mut stack: Vec<Fr<'_>> = vec![Fr::Visit(p)];
    let mut vals: Vec<TermId> = Vec::new();
    while let Some(fr) = stack.pop() {
        match fr {
            Fr::Visit(p) => match p {
                Pattern::VarP(_, x) | Pattern::IApplyP(_, _, _, x) => {
                    let j = x.index as usize;
                    let t = if j < n {
                        ms[n - 1 - j]
                    } else {
                        tc.st.terms.var(Tier::Scratch, x.index, &[])
                    };
                    vals.push(t);
                }
                Pattern::DotP(_, v) => {
                    let t =
                        crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sub, *v);
                    vals.push(t);
                }
                Pattern::LitP(_, l) => {
                    let t = tc.st.terms.lit(Tier::Scratch, *l);
                    vals.push(t);
                }
                Pattern::ConP(c, _, ps) => {
                    let infos: Vec<_> = ps
                        .iter()
                        .map(|a| tc.st.terms.intern_arg_info(a.info.clone()))
                        .collect();
                    stack.push(Fr::Con(*c, infos));
                    for a in ps.iter().rev() {
                        stack.push(Fr::Visit(&a.thing.thing));
                    }
                }
                // Excluded by the caller.
                Pattern::ProjP(..) | Pattern::DefP(..) => {
                    let t = tc.st.terms.dummy(
                        Tier::Scratch,
                        agda_utils::intern("invertFunction:unreachable"),
                        &[],
                    );
                    vals.push(t);
                }
            },
            Fr::Con(c, infos) => {
                let k = infos.len();
                let args = vals.split_off(vals.len() - k);
                let es: Vec<Elim> = infos
                    .into_iter()
                    .zip(args)
                    .map(|(i, t)| Elim::Apply(i, t))
                    .collect();
                let t = tc.st.terms.con(Tier::Scratch, c, ConOrigin::ConOSystem, &es);
                vals.push(t);
            }
        }
    }
    vals.pop().expect("meta_pat produced a value")
}
