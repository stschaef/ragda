//! `Agda.TypeChecking.Rewriting.Confluence` and
//! `Agda.TypeChecking.Rewriting.Clause`: the *local* confluence check
//! (`--local-confluence-check`).
//!
//! # What is ported
//!
//! | upstream | here |
//! |---|---|
//! | `getClausesAsRewriteRules`, `clauseToRewriteRule`, `toNLPat` (`Clause.hs`) | [`clauses_as_rules`] |
//! | `checkConfluenceOfClauses` (`Confluence.hs:96`) | [`check_confluence_of_clauses`] |
//! | `checkConfluenceOfRules` steps 1-3 (`:115`) | [`check_confluence_of_rules`], local check only |
//! | `checkConfluenceTop` (`:191`) | [`check_top`] |
//! | `checkConfluenceSub` (`:255`) | [`check_sub`] |
//! | `forceEtaExpansion` (`:734`) | [`force_eta_expansion`] |
//! | `OneHole`, `composeHole` (`:670-700`) | [`Hole`], [`EtaHole`], [`plug`] |
//! | `checkCriticalPair` `LocalConfluenceCheck` (`:361,389`) | [`check_critical_pair`] |
//! | `tryUnification` (`:541`) | [`try_unification`] |
//! | `abstractOverMetas`, `MetasToVars` (`:651,894`) | [`check_critical_pair`], [`metas_to_vars`] |
//! | `allHoles` (`:709-890`) | [`all_holes`] |
//! | `makeHead` (`:502`) | [`make_head`], `Def` heads that are not projections |
//!
//! # What is refused (`TCErr::NotImplemented`, exit 86), and why
//!
//! * The global check (`--confluence-check`): the triangle property,
//!   `sortRulesOfSymbol` and `checkEqualLHS` are not ported.  The option table
//!   still refuses the flag; [`check_confluence_of_rules`] refuses it again.
//! * A hole at a type this port cannot take apart (upstream's lazy
//!   `~(Pi b c)` / `fromMaybe __IMPOSSIBLE__` on an ill-typed left-hand
//!   side), *when it could matter* (its head has rules, or is the symbol
//!   step 3 looks for).
//! * A hole whose `ohBoundVars` mention the rule's own variables: upstream
//!   adds them to the top context unsubstituted (`Confluence.hs:280`).
//! * A head that is a projection or projection-like (`makeHead`'s
//!   `funProjection = Right` arm), or a constructor.
//! * A critical pair whose metavariables have types mentioning other
//!   metavariables, or are sort metas:
//!   upstream's `abstractOverMetas` either leaves them as metas or (for the
//!   first) builds a telescope whose entries index past their own context.
//! * `onlyReduceTypes`: this port reduces a type's `unEl` as a term in most
//!   places, so it cannot always tell when upstream would have restored all
//!   reductions (`workOnTypes`, `Reduce.hs:451`).  The type positions
//!   conversion knows about are widened (`reduce::whnf_type`,
//!   `conversion::compare_type`), the two term positions of `compareAtom` are
//!   marked, and any *other* declined unfolding during the unification
//!   [`trip`]s the probe, which refuses.
//! * `--cumulativity` (`eConflComputingOverlap`, `Conversion.hs:1564`).
//!   `--cubical` is checked as upstream (IApply eliminations have no holes)
//!   after the `ConfluenceForCubicalNotSupported` warning; a clause with an
//!   `IApplyP` pattern is still refused (`toNLPat`, `PElim` has no `IApply`).

use crate::monad::base::{AbstractMode, Comparison, TCErr, Tc, TCM};
use crate::monad::options::ConfluenceCheck;
use crate::monad::state::{DefSing, Defn, NLPSort, NLPat, RewriteRule, TCWarning};
use crate::syntax_internal::{
    Abs, ArgInfoId, Dom, DomId, Elim, LevelId, NamedNameId, PlusLevel, QNameId, Sort, SortId,
    SubstId, Telescope, TeleEntry, Term, TermId, Tier, Type,
};
use agda_syntax::common::MetaId;
use rustc_hash::FxHashMap;
use std::cell::Cell;

/* -------------------------------------------------------------------------- */
/* The onlyReduceTypes probe                                                  */
/* -------------------------------------------------------------------------- */

thread_local! {
    static TRIPPED: Cell<bool> = const { Cell::new(false) };
}

/// Called by the reducer when, inside the probe and outside a marked term
/// position, it declines to unfold `f`.  Trips the probe when full
/// reductions could have answered differently: a function or primitive
/// (which would unfold, or report a different blocker), or any head with
/// rewrite rules (which would rewrite).
pub fn note_declined(tc: &Tc<'_>, f: QNameId) {
    let matters = !tc.st.rewrite_rules(f).is_empty()
        || tc
            .st
            .def_id(f)
            .and_then(|d| tc.st.definition(d))
            .is_some_and(|d| matches!(d.the_def, Defn::Function(_) | Defn::Primitive(_)));
    if matters {
        if std::env::var_os("RAGDA_PROBE_DEBUG").is_some() {
            eprintln!("CONF probe tripped on {}\n{}", tc.st.terms.qname(f), std::backtrace::Backtrace::force_capture());
        }
        TRIPPED.with(|c| c.set(true));
    }
}

/// `onlyReduceTypes k`.
fn only_reduce_types<R>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> TCM<R>) -> TCM<R> {
    tc.scoped(|e| e.allowed_reductions = e.allowed_reductions.only_types(), k)
}

/// Run `k` under the probe; refuse if it tripped.
fn probed<R>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> TCM<R>) -> TCM<R> {
    let outer = TRIPPED.with(|c| c.replace(false));
    let r = tc.scoped(|e| e.flags.set_confluence_probe(true), k);
    let tripped = TRIPPED.with(|c| c.replace(outer));
    let r = r?;
    if tripped {
        return Err(TCErr::NotImplemented(
            "the confluence checker's onlyReduceTypes unification declined an unfolding \
             at a position this build cannot classify as a term or a type \
             (Reduce.hs:451 workOnTypes)",
        ));
    }
    Ok(r)
}

/* -------------------------------------------------------------------------- */
/* Rules                                                                      */
/* -------------------------------------------------------------------------- */

/// An elimination pattern: `Elim' NLPat`.
pub type GElim = crate::monad::state::PElim<NLPat>;

/// `GlobalRewriteRule`, for a `REWRITE` rule or a clause.
#[derive(Clone)]
pub struct GRule {
    /// `grName`.  `None` for a clause: upstream names each with a *fresh*
    /// name on every `getClausesAsRewriteRules` call, so `sameRuleName` is
    /// never true of a clause.
    pub name: Option<QNameId>,
    pub from_clause: bool,
    pub tel: Telescope,
    pub head: QNameId,
    pub pats: Vec<GElim>,
    pub rhs: TermId,
    /// `grType`, in `tel`.
    pub ty: Type,
    /// `getRange grName`, for `getRange (CheckConfluence rule1 rule2)`.  A
    /// clause's fresh name is `QName (qnameModule f) (freshName noRange _)`
    /// (`clauseQName`, `Clause.hs:35`), so its range is that of `f`'s
    /// module part: `f`'s own range where it was declared.
    pub range: agda_syntax::position::Range,
}

/// `traceCall (CheckConfluence (grName rew1) (grName rew2))`: its range is
/// `max (getRange rule1) (getRange rule2)` (`Monad/Base.hs:4131`), and a
/// `noRange` call keeps the enclosing range (`traceCall`).
fn check_confluence_call<R>(tc: &mut Tc<'_>, rew1: &GRule, rew2: &GRule, k: impl FnOnce(&mut Tc<'_>) -> TCM<R>) -> TCM<R> {
    let r = std::cmp::max(&rew1.range, &rew2.range).clone();
    if matches!(r, agda_syntax::position::Range::None) {
        return k(tc);
    }
    let id = tc.st.side.intern_range_cached(r.clone());
    tc.scoped(
        |e| std::rc::Rc::make_mut(&mut e.cold).range = id,
        |tc| tc.trace_range(crate::monad::base::CallRange::Set(r), k),
    )
}

fn same_rule_name(a: &GRule, b: &GRule) -> bool {
    a.name.is_some() && a.name == b.name
}


/// `grType` of a `REWRITE` rule: `B = A[us/Δ]` where the rule's type is
/// `Γ → rel us lhs rhs` and `rel : Δ → A → A → Set` (`checkIsRewriteRelation`,
/// `Rewriting.hs:194-214`).  The stored [`RewriteRule::ty`] is the whole
/// type, so this recomputes it.
fn rule_type(tc: &mut Tc<'_>, r: &RewriteRule) -> TCM<Type> {
    // `ty` lives in the module telescope `gamma0` (the first entries of
    // `tel`, for a rule in a parameterised module); its `telView` is `gamma1`.
    let n_tel = r.tel.entries.len();
    let ty = r.ty.get();
    let n_ty = {
        let (g1, _) = crate::telescope::tele_view_up_to_m(tc, usize::MAX, ty)?;
        g1.entries.len()
    };
    if n_ty > n_tel {
        return Err(TCErr::NotImplemented("a rewrite rule whose telescope does not match its type"));
    }
    let gamma0 = crate::syntax_internal::Tele { entries: r.tel.entries[..n_tel - n_ty].to_vec() };
    let (gamma1, core) =
        tc.add_context_tele(&gamma0, |tc| crate::telescope::tele_view_up_to_m(tc, usize::MAX, ty))?;
    if gamma1.entries.len() != n_ty {
        return Err(TCErr::NotImplemented("a rewrite rule whose telescope does not match its type"));
    }
    let Term::Def(rel, _) = tc.st.terms.view(core.term) else {
        return Err(TCErr::NotImplemented("a rewrite rule whose type is not a relation"));
    };
    let vs: Option<Vec<TermId>> = tc
        .st
        .terms
        .spine(core.term)
        .iter()
        .map(|e| match *e {
            Elim::Apply(_, v) => Some(v),
            _ => None,
        })
        .collect();
    let Some(vs) = vs.filter(|v| v.len() >= 2) else {
        return Err(TCErr::NotImplemented("a rewrite relation applied to a non-Apply elimination"));
    };
    let us = &vs[..vs.len() - 2];
    let Some(rel_ty) = tc.st.def_id(rel).and_then(|d| tc.st.definition(d)).map(|d| d.ty.get()) else {
        return Err(TCErr::NotImplemented("a rewrite relation with no definition"));
    };
    let (rtel, _) = crate::telescope::tele_view_up_to_m(tc, usize::MAX, rel_ty)?;
    if rtel.entries.len() != us.len() + 2 {
        return Err(TCErr::NotImplemented("rewriteRelationDom: an unexpected relation type"));
    }
    let a = tc.st.terms.dom(rtel.entries[us.len()].dom).as_type();
    let rev: Vec<TermId> = us.iter().rev().copied().collect();
    let rho = crate::substitute::parallel_s(&mut tc.st.terms, &rev);
    let b = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, a);
    crate::meta_vars::instantiate_full::instantiate_full_type(tc, b)
}

fn grule_of(tc: &mut Tc<'_>, r: &RewriteRule) -> TCM<GRule> {
    let ty = rule_type(tc, r)?;
    Ok(GRule {
        range: r.range.clone(),
        name: Some(r.name),
        from_clause: false,
        tel: r.tel.clone(),
        head: r.head,
        pats: r.pats.to_vec(),
        rhs: r.rhs.get(),
        ty,
    })
}

/// `getGlobalRewriteRulesFor`.
fn global_rules_for(tc: &mut Tc<'_>, f: QNameId) -> TCM<Vec<GRule>> {
    let rs = tc.st.visible_rewrite_rules(f);
    let mut out = Vec::with_capacity(rs.len());
    for r in &rs {
        out.push(grule_of(tc, r)?);
    }
    Ok(out)
}

/// `getAllRulesFor f = (++) <$> getGlobalRewriteRulesFor f <*>
/// getClausesAsRewriteRules f` (`Confluence.hs:526`).
fn all_rules_for(tc: &mut Tc<'_>, f: QNameId) -> TCM<Vec<GRule>> {
    let mut out = global_rules_for(tc, f)?;
    out.extend(clauses_as_rules(tc, f)?);
    Ok(out)
}

/// A pattern being converted, for the explicit stack of [`pat_to_nl`].
enum PFrame<'a> {
    Visit(&'a crate::syntax_internal::DeBruijnPattern),
    Con(QNameId, Vec<ArgInfoId>),
}

/// `toNLPat` on an `Apply` pattern (`Clause.hs:74`).  `Err` is a refusal.
fn pat_to_nl(
    tc: &mut Tc<'_>,
    p: &crate::syntax_internal::DeBruijnPattern,
) -> TCM<NLPat> {
    use crate::syntax_internal::Pattern as P;
    let mut stack: Vec<PFrame<'_>> = vec![PFrame::Visit(p)];
    let mut out: Vec<NLPat> = Vec::new();
    while let Some(fr) = stack.pop() {
        match fr {
            PFrame::Visit(p) => match p {
                P::VarP(_, x) => out.push(NLPat::Var { sing: DefSing::Maybe, i: x.index, bvs: Box::new([]) }),
                P::DotP(_, u) => {
                    let u = crate::meta_vars::instantiate_full::instantiate_full(tc, *u)?;
                    out.push(NLPat::Term(tc.st.terms.promote(u)));
                }
                P::LitP(_, l) => {
                    let u = tc.st.terms.lit(Tier::Scratch, *l);
                    out.push(NLPat::Term(tc.st.terms.promote(u)));
                }
                P::ConP(c, _, ps) => {
                    let name = tc.st.terms.con_head(*c).name;
                    let infos: Vec<ArgInfoId> =
                        ps.iter().map(|a| tc.st.terms.intern_arg_info(a.info.clone())).collect();
                    stack.push(PFrame::Con(name, infos));
                    for a in ps.iter().rev() {
                        stack.push(PFrame::Visit(&a.thing.thing));
                    }
                }
                P::ProjP(..) => {
                    return Err(TCErr::NotImplemented(
                        "a projection pattern inside a constructor pattern (toNLPat)",
                    ))
                }
                P::IApplyP(..) | P::DefP(..) => {
                    return Err(TCErr::NotImplemented(
                        "a clause with an interval or HIT pattern as a rewrite rule (toNLPat)",
                    ))
                }
            },
            PFrame::Con(f, infos) => {
                let n = infos.len();
                let args: Vec<NLPat> = out.split_off(out.len() - n);
                out.push(NLPat::Def {
                    f,
                    args: infos.into_iter().zip(args).map(|(i, p)| GElim::Apply(i, p)).collect::<Vec<_>>().into_boxed_slice(),
                });
            }
        }
    }
    out.pop().ok_or(TCErr::NotImplemented("toNLPat produced nothing"))
}

/// `hasDefP`, iteratively.
fn has_def_p(pats: &crate::syntax_internal::NAPs) -> bool {
    use crate::syntax_internal::Pattern as P;
    let mut stack: Vec<&crate::syntax_internal::DeBruijnPattern> =
        pats.iter().map(|a| &a.thing.thing).collect();
    while let Some(p) = stack.pop() {
        match p {
            P::DefP(..) => return true,
            P::ConP(_, _, ps) => stack.extend(ps.iter().map(|a| &a.thing.thing)),
            _ => {}
        }
    }
    false
}

/// A record projection's defining clause (`rules::record::projection_clause`)
/// with `cltype = Just $ Arg ai $ raise (1 + size ftel2) t`
/// (`Rules/Record.hs` `checkProjs`): the field's type in the clause
/// telescope, raised past the fields after it.  `None` for anything that is
/// not a proper record projection.
fn projection_clause_typed(tc: &mut Tc<'_>, f: QNameId) -> TCM<Option<(crate::syntax_internal::Clause, Type)>> {
    let Some((p, pty)) = tc.st.def_id(f).and_then(|d| tc.st.definition(d)).and_then(|d| match &d.the_def {
        Defn::Function(fd) if fd.clauses.is_empty() => {
            fd.projection.clone().filter(|p| p.orig.is_some()).map(|p| (p, d.ty.get()))
        }
        _ => None,
    }) else {
        return Ok(None);
    };
    let Some(cl) = crate::rules::record::projection_clause(tc, f, pty, &p)? else {
        return Err(TCErr::NotImplemented(
            "a record projection whose defining clause this build cannot rebuild (getClausesAsRewriteRules)",
        ));
    };
    let n = cl.tel.entries.len();
    // The body is `var j` (under `dontCare` for an irrelevant field).
    let Some(body) = cl.body else {
        return crate::monad::base::impossible();
    };
    let body = match tc.st.terms.view(body) {
        Term::DontCare(u) => u,
        _ => body,
    };
    let Term::Var(j, _) = tc.st.terms.view(body) else {
        return crate::monad::base::impossible();
    };
    let j = j as usize;
    if j >= n {
        return crate::monad::base::impossible();
    }
    let a = tc.st.terms.dom(cl.tel.entries[n - 1 - j].dom).as_type();
    let rho = crate::substitute::raise_s(&mut tc.st.terms, j as u32 + 1);
    let ty = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, a);
    Ok(Some((cl, ty)))
}

/// `getClausesAsRewriteRules f` (`Clause.hs:27`).
pub fn clauses_as_rules(tc: &mut Tc<'_>, f: QNameId) -> TCM<Vec<GRule>> {
    let clauses: Vec<crate::syntax_internal::Clause> = match tc
        .st
        .def_id(f)
        .and_then(|d| tc.st.definition(d))
        .map(|d| &d.the_def)
    {
        // `defClauses` (`Monad/Base.hs:3842-3847`): a `Primitive`'s
        // `primClauses` too (`BUILTIN NATPLUS _+_` keeps `_+_`'s clauses).
        Some(Defn::Function(fd)) => fd.clauses.to_vec(),
        Some(Defn::Primitive(pd)) => pd.clauses.to_vec(),
        _ => Vec::new(),
    };
    // A record projection is stored without its defining clause
    // `p (c x₀ … xₙ) = xᵢ` (`rules::record`'s header); upstream's
    // `defClauses` has it, and a rule on the constructor overlaps it
    // (Fail/Issue3538-2-record).  Rebuild it, with its `clauseType`.
    let mut clauses = clauses;
    if clauses.is_empty() {
        if let Some((cl, ty)) = projection_clause_typed(tc, f)? {
            let mut cl = cl;
            cl.ty = Some(agda_syntax::common::Arg::new(agda_syntax::common::default_arg_info(), ty));
            clauses.push(cl);
        }
    }
    let mut out = Vec::new();
    for cl in &clauses {
        // `clauseToRewriteRule f q cl | hasDefP (namedClausePats cl) = Nothing`.
        if has_def_p(&cl.named_pats) {
            continue;
        }
        let Some(body) = cl.body else { continue };
        let Some(ty) = cl.ty.as_ref().map(|a| a.thing) else {
            return Err(TCErr::NotImplemented("a clause with no clauseType (Clause.hs __IMPOSSIBLE__)"));
        };
        let mut pats = Vec::with_capacity(cl.named_pats.len());
        for a in cl.named_pats.iter() {
            use crate::syntax_internal::Pattern as P;
            match &a.thing.thing {
                P::ProjP(o, q) => pats.push(GElim::Proj(*o, *q)),
                // `IApplyP _ u v x -> IApply (PTerm u) (PTerm v) $ PVar MaybeSing (dbPatVarIndex x) []`
                // (`Clause.hs:97`).
                P::IApplyP(_, u, v, x) => {
                    let u = crate::meta_vars::instantiate_full::instantiate_full(tc, *u)?;
                    let v = crate::meta_vars::instantiate_full::instantiate_full(tc, *v)?;
                    let (u, v) = (tc.st.terms.promote(u), tc.st.terms.promote(v));
                    pats.push(GElim::IApply(
                        Box::new(NLPat::Term(u)),
                        Box::new(NLPat::Term(v)),
                        Box::new(NLPat::Var { sing: DefSing::Maybe, i: x.index, bvs: Box::new([]) }),
                    ));
                }
                p => {
                    let info = tc.st.terms.intern_arg_info(a.info.clone());
                    let np = pat_to_nl(tc, p)?;
                    pats.push(GElim::Apply(info, np));
                }
            }
        }
        let range = agda_syntax::position::HasRange::range(&tc.st.terms.qname(f).module_name);
        out.push(GRule { name: None, from_clause: true, tel: cl.tel.clone(), head: f, pats, rhs: body, ty, range });
    }
    Ok(out)
}

/* -------------------------------------------------------------------------- */
/* nlPatToTerm                                                                */
/* -------------------------------------------------------------------------- */

enum NFrame<'a> {
    Visit(&'a NLPat),
    Lam(ArgInfoId, agda_utils::Symbol),
    Bound(u32, Vec<GElimShape>),
    Def(QNameId, Vec<GElimShape>),
    /// `PPi a b -> Pi <$> nlPatToTerm a <*> nlPatToTerm b`: the outputs are
    /// the domain's level (if its sort has one), its `unEl`, then the
    /// codomain's level and `unEl`.
    Pi(ArgInfoId, agda_utils::Symbol, &'a NLPSort<NLPat>, &'a NLPSort<NLPat>),
    /// `PSort s -> Sort <$> nlPatToTerm s`: the output is the level, if any.
    Sort(&'a NLPSort<NLPat>),
}

/// The shape of an elimination pattern, its pattern left out: what
/// [`nl_to_term`]'s frames need to rebuild the spine.
type GElimShape = crate::monad::state::PElim<()>;

fn elim_shapes(es: &[GElim]) -> Vec<GElimShape> {
    es.iter()
        .map(|e| match e {
            GElim::Apply(i, _) => GElimShape::Apply(*i, ()),
            GElim::Proj(o, q) => GElimShape::Proj(*o, *q),
            GElim::IApply(..) => GElimShape::IApply(Box::new(()), Box::new(()), Box::new(())),
        })
        .collect()
}

/// Rebuild a spine from its shapes, taking one converted pattern off `out`
/// per `Apply` and three per `IApply`.
fn shaped_elims(out: &mut Vec<TermId>, shapes: Vec<GElimShape>) -> Vec<Elim> {
    let n: usize = shapes
        .iter()
        .map(|s| match s {
            GElimShape::Apply(..) => 1,
            GElimShape::Proj(..) => 0,
            GElimShape::IApply(..) => 3,
        })
        .sum();
    let mut args = out.split_off(out.len() - n).into_iter();
    let mut next = || args.next().expect("shaped_elims: argument");
    shapes
        .into_iter()
        .map(|s| match s {
            GElimShape::Apply(i, ()) => Elim::Apply(i, next()),
            GElimShape::Proj(o, q) => Elim::Proj(o, q),
            GElimShape::IApply(..) => {
                let x = next();
                let y = next();
                let r = next();
                Elim::IApply(x, y, r)
            }
        })
        .collect()
}

/// `instance NLPatToTerm NLPSort Sort` (`NonLinPattern.hs:258-264`), the
/// level (`nlPatToTerm >=> levelView`) already converted to a term.
fn nl_sort(tc: &mut Tc<'_>, s: &NLPSort<NLPat>, l: Option<TermId>) -> TCM<SortId> {
    use crate::syntax_internal::NodeTag;
    Ok(match (s, l) {
        (NLPSort::Univ(u, _), Some(l)) => {
            let lv = crate::conversion::levels::level_view(tc, l)?;
            let l = crate::conversion::levels::alloc(&mut tc.st.terms, Tier::Scratch, &lv);
            tc.st.terms.univ_sort(Tier::Scratch, *u, l)
        }
        (NLPSort::Inf(u, n), _) => tc.st.terms.inf_sort(Tier::Scratch, *u, *n),
        (NLPSort::SizeUniv, _) => tc.st.terms.nullary_sort(Tier::Scratch, NodeTag::SizeUniv),
        (NLPSort::LockUniv, _) => tc.st.terms.nullary_sort(Tier::Scratch, NodeTag::LockUniv),
        (NLPSort::LevelUniv, _) => tc.st.terms.nullary_sort(Tier::Scratch, NodeTag::LevelUniv),
        (NLPSort::IntervalUniv, _) => tc.st.terms.nullary_sort(Tier::Scratch, NodeTag::IntervalUniv),
        (NLPSort::Univ(..), None) => return Err(TCErr::NotImplemented("nlPatToTerm: a PUniv with no level")),
    })
}

/// `nlPatToTerm` (`NonLinPattern.hs:238`), iteratively.
fn nl_to_term(tc: &mut Tc<'_>, p: &NLPat) -> TCM<TermId> {
    let mut stack: Vec<NFrame<'_>> = vec![NFrame::Visit(p)];
    let mut out: Vec<TermId> = Vec::new();
    while let Some(fr) = stack.pop() {
        match fr {
            NFrame::Visit(p) => match p {
                NLPat::Var { i, bvs, .. } => {
                    let es: Vec<Elim> = bvs
                        .iter()
                        .map(|(info, j)| Elim::Apply(*info, tc.st.terms.var(Tier::Scratch, *j, &[])))
                        .collect();
                    out.push(tc.st.terms.var(Tier::Scratch, *i, &es));
                }
                NLPat::Term(u) => out.push(u.get()),
                NLPat::Pi { info, name, dom, cod } => {
                    stack.push(NFrame::Pi(*info, *name, &dom.sort, &cod.sort));
                    stack.push(NFrame::Visit(&cod.el));
                    stack.extend(cod.sort.level().map(NFrame::Visit));
                    stack.push(NFrame::Visit(&dom.el));
                    stack.extend(dom.sort.level().map(NFrame::Visit));
                }
                NLPat::Sort(s) => {
                    stack.push(NFrame::Sort(s));
                    stack.extend(s.level().map(NFrame::Visit));
                }
                NLPat::Lam { info, name, body } => {
                    stack.push(NFrame::Lam(*info, *name));
                    stack.push(NFrame::Visit(body));
                }
                NLPat::BoundVar { i, args } => {
                    stack.push(NFrame::Bound(*i, elim_shapes(args)));
                    stack.extend(args.iter().rev().flat_map(|e| e.pats().into_iter().rev()).map(NFrame::Visit));
                }
                NLPat::Def { f, args } => {
                    stack.push(NFrame::Def(*f, elim_shapes(args)));
                    stack.extend(args.iter().rev().flat_map(|e| e.pats().into_iter().rev()).map(NFrame::Visit));
                }
            },
            NFrame::Lam(info, name) => {
                let body = out.pop().expect("nl_to_term: lambda body");
                let kind = crate::substitute::binder_kind(&mut tc.st.terms, body);
                out.push(tc.st.terms.lam(Tier::Scratch, info, Abs { name, kind, body }));
            }
            NFrame::Bound(i, shapes) => {
                let es = shaped_elims(&mut out, shapes);
                out.push(tc.st.terms.var(Tier::Scratch, i, &es));
            }
            NFrame::Def(f, shapes) => {
                let es = shaped_elims(&mut out, shapes);
                out.push(head_term(tc, f, &es));
            }
            NFrame::Pi(info, name, ds, cs) => {
                let ce = out.pop().expect("nl_to_term: codomain");
                let cl = if cs.level().is_some() { out.pop() } else { None };
                let de = out.pop().expect("nl_to_term: domain");
                let dl = if ds.level().is_some() { out.pop() } else { None };
                let dsort = nl_sort(tc, ds, dl)?;
                let csort = nl_sort(tc, cs, cl)?;
                let dom = tc.st.terms.alloc_dom(
                    Tier::Scratch,
                    Dom {
                        info,
                        name: NamedNameId::NONE,
                        is_finite: false,
                        tactic: None,
                        sort: Some(dsort),
                        value: de,
                    },
                );
                let kind = crate::substitute::binder_kind(&mut tc.st.terms, ce);
                let cod = Abs { name, kind, body: Type { sort: csort, term: ce } };
                out.push(tc.st.terms.pi(Tier::Scratch, dom, cod));
            }
            NFrame::Sort(s) => {
                let l = if s.level().is_some() { out.pop() } else { None };
                let s = nl_sort(tc, s, l)?;
                out.push(tc.st.terms.sort_term(Tier::Scratch, s));
            }
        }
    }
    Ok(out.pop().expect("nl_to_term: result"))
}

/// `PDef f es`: `Con c ConOSystem` for a constructor, `Def f` otherwise.
pub(crate) fn head_term(tc: &mut Tc<'_>, f: QNameId, es: &[Elim]) -> TermId {
    let con = tc.st.def_id(f).and_then(|d| tc.st.definition(d)).and_then(|d| match &d.the_def {
        Defn::Constructor(cd) => Some(cd.src_con),
        _ => None,
    });
    match con {
        Some(c) => tc.st.terms.con(Tier::Scratch, c, agda_syntax::common::ConOrigin::ConOSystem, es),
        None => tc.st.terms.def(Tier::Scratch, f, es),
    }
}

fn nl_elims(tc: &mut Tc<'_>, pats: &[GElim]) -> TCM<Vec<Elim>> {
    pats.iter()
        .map(|e| {
            Ok(match e {
                GElim::Apply(i, p) => Elim::Apply(*i, nl_to_term(tc, p)?),
                GElim::Proj(o, q) => Elim::Proj(*o, *q),
                GElim::IApply(x, y, r) => Elim::IApply(nl_to_term(tc, x)?, nl_to_term(tc, y)?, nl_to_term(tc, r)?),
            })
        })
        .collect()
}

fn subst_elims(tc: &mut Tc<'_>, rho: SubstId, es: &[Elim]) -> Vec<Elim> {
    es.iter()
        .map(|e| crate::substitute::apply_subst_elim(&mut tc.st.terms, Tier::Scratch, rho, *e))
        .collect()
}

/* -------------------------------------------------------------------------- */
/* Heads and holes                                                            */
/* -------------------------------------------------------------------------- */

/// The head symbol `Elims -> Term` of a left-hand side or a hole.
#[derive(Clone, Copy, PartialEq)]
enum Head {
    Def(QNameId),
    Con(crate::syntax_internal::ConHeadId, crate::syntax_internal::ConInfo),
}

impl Head {
    fn apply(self, tc: &mut Tc<'_>, es: &[Elim]) -> TermId {
        match self {
            Head::Def(f) => tc.st.terms.def(Tier::Scratch, f, es),
            Head::Con(c, ci) => tc.st.terms.con(Tier::Scratch, c, ci, es),
        }
    }
    fn name(self, tc: &Tc<'_>) -> QNameId {
        match self {
            Head::Def(f) => f,
            Head::Con(c, _) => tc.st.terms.con_head(c).name,
        }
    }
}

fn def_type(tc: &Tc<'_>, f: QNameId) -> TCM<Type> {
    tc.st
        .def_id(f)
        .and_then(|d| tc.st.definition(d))
        .map(|d| d.ty.get())
        .ok_or(TCErr::NotImplemented("a confluence head with no definition"))
}

/// `makeHead def a` (`Confluence.hs:502`), for the heads this port handles,
/// in the rule's context (`a` is its `grType`).
fn make_head(tc: &mut Tc<'_>, f: QNameId, a: Type) -> TCM<(Type, Head)> {
    let def = tc
        .st
        .def_id(f)
        .and_then(|d| tc.st.definition(d))
        .ok_or(TCErr::NotImplemented("a confluence head with no definition"))?;
    match &def.the_def {
        // ```haskell
        // Constructor{ conSrcCon = ch } -> do
        //   ca <- snd . fromMaybe __IMPOSSIBLE__ <$> getFullyAppliedConType ch a
        //   return (ca , Con ch ConOSystem)
        // ```
        Defn::Constructor(cd) => {
            let c = cd.src_con;
            match crate::rules::lhs::fully_applied_con_type(tc, c, a)? {
                Some((_, _, ca)) => Ok((ca, Head::Con(c, agda_syntax::common::ConOrigin::ConOSystem))),
                None => Err(TCErr::NotImplemented(
                    "makeHead: a constructor rule whose type is not its data type (__IMPOSSIBLE__)",
                )),
            }
        }
        // ```haskell
        // Function { funProjection = Right proj } -> do
        //   let f          = projOrig proj
        //       r          = unArg $ projFromType proj
        //   rtype <- defType <$> getConstInfo r
        //   TelV ptel _ <- telView rtype
        //   n <- getContextSize
        //   let pars :: Args
        //       pars = raise (n - size ptel) $ teleArgs ptel
        //   ftype <- defType def `piApplyM` pars
        //   return (ftype , Def f)
        // ```
        // "we rely on the invariant that any clause is fully general in the
        // parameters, i.e. it is quantified over the parameter telescope".
        Defn::Function(fd) if fd.projection.is_some() => {
            let Some(p) = fd.projection.clone() else { unreachable!() };
            let fty = def.ty.get();
            let orig = p.orig.or(p.like_orig).unwrap_or(f);
            let rtype = def_type(tc, p.from_type)?;
            let (ptel, _) = crate::telescope::tele_view_up_to_m(tc, usize::MAX, rtype)?;
            let n = tc.env.context.len() as usize;
            let k = ptel.entries.len();
            if k > n {
                return Err(TCErr::NotImplemented(
                    "makeHead: a projection rule quantified over fewer variables than the \
                     record's parameters",
                ));
            }
            let pars: Vec<TermId> =
                (0..k).map(|j| tc.st.terms.var(Tier::Scratch, (n - 1 - j) as u32, &[])).collect();
            match crate::telescope::pi_apply_m(tc, fty, &pars)? {
                Some(ft) => Ok((ft, Head::Def(orig))),
                None => Err(TCErr::NotImplemented("makeHead: a projection type with too few Pis")),
            }
        }
        _ => Ok((def.ty.get(), Head::Def(f))),
    }
}

/// One step from a node of a left-hand side to one of its children, the
/// path of `ohPlugHole` (`Confluence.hs:670`).
#[derive(Clone, Copy, Debug, PartialEq)]
enum Step {
    /// The `k`-th elimination, an `Apply`, of the top-level spine, of a
    /// `Var`/`Def`/`Con` term, or of a `DefS` sort.
    Arg(u32),
    /// The body of a `Lam` (`instance AllHoles (Abs Term)`), a binder.
    LamBody,
    /// The domain of a `Pi`.
    PiDom,
    /// The codomain of a `Pi` (`instance AllHoles (Abs Type)`), a binder.
    PiCod,
    /// `Sort s` to `s`.
    SortOf,
    /// `Univ u l` to `l`.
    UnivLevel,
    /// `Level l` to `l`.
    LevelOf,
    /// The atom of the `j`-th `PlusLevel` of a level.
    Plus(u32),
}

/// A node on a hole's path.
#[derive(Clone, Copy)]
enum Node {
    T(TermId),
    S(SortId),
    L(LevelId),
}

/// `OneHole Elims` (`Confluence.hs:670`): the subterm at `path` from the
/// top-level spine is `head elims : ty`, under the binders `bvs`.
#[derive(Clone)]
struct Hole {
    /// `ohBoundVars`, in the rule's context.
    bvs: Telescope,
    path: Vec<Step>,
    /// `ohType`, in the rule's context extended by `bvs`.
    ty: Type,
    head: Head,
    /// `ohElims`, in the rule's context extended by `bvs`.
    elims: Vec<Elim>,
}

enum HoleItem {
    Hole(Hole),
    /// Positions `allHoles` reaches at a type this port cannot take apart
    /// (upstream's lazy `~(Pi b c)` and `fromMaybe __IMPOSSIBLE__`, which
    /// only fire on an ill-typed left-hand side): the heads of the `Def`/`Con`
    /// subterms found there.
    Opaque(Vec<QNameId>),
}

/// Every `Def`/`Con` head name in a term (and its types), iteratively.
fn head_names_in(tc: &mut Tc<'_>, roots: &[TermId], out: &mut Vec<QNameId>) {
    // An `&Terms` walk: force what it reaches first (a no-op in eager mode).
    for &r in roots {
        tc.st.terms.force_deep(r);
    }
    let tc: &Tc<'_> = tc;
    let mut stack: Vec<TermId> = roots.to_vec();
    let mut seen = rustc_hash::FxHashSet::default();
    let push_es = |stack: &mut Vec<TermId>, es: &[Elim], out: &mut Vec<QNameId>| {
        for e in es {
            match *e {
                Elim::Apply(_, v) => stack.push(v),
                Elim::Proj(_, q) => out.push(q),
                Elim::IApply(x, y, r) => stack.extend([x, y, r]),
            }
        }
    };
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        match tc.st.terms.term(t) {
            Term::Def(f, _) => {
                out.push(f);
                push_es(&mut stack, tc.st.terms.spine(t), out);
            }
            Term::Con(c, _, _) => {
                out.push(tc.st.terms.con_head(c).name);
                push_es(&mut stack, tc.st.terms.spine(t), out);
            }
            Term::Var(..) | Term::MetaV(..) => push_es(&mut stack, tc.st.terms.spine(t), out),
            Term::Lam(_, b) => stack.push(b.body),
            Term::Pi(d, b) => {
                stack.push(tc.st.terms.dom(d).value);
                stack.push(b.body.term);
            }
            Term::DontCare(v) => stack.push(v),
            Term::Level(l) => stack.extend(tc.st.terms.level_plus(l).iter().map(|p| p.atom)),
            Term::Sort(s) => match tc.st.terms.sort(s) {
                Sort::Univ(_, l) => stack.extend(tc.st.terms.level_plus(l).iter().map(|p| p.atom)),
                Sort::DefS(f, _) => {
                    out.push(f);
                    for e in tc.st.terms.sort_spine(s) {
                        if let Elim::Apply(_, v) = *e {
                            stack.push(v);
                        }
                    }
                }
                _ => {}
            },
            Term::Lit(_) | Term::Dummy(..) => {}
        }
    }
}

fn elim_terms(es: &[Elim]) -> Vec<TermId> {
    let mut v = Vec::new();
    for e in es {
        match *e {
            Elim::Apply(_, u) => v.push(u),
            Elim::Proj(..) => {}
            Elim::IApply(x, y, r) => v.extend([x, y, r]),
        }
    }
    v
}

/// `absBody` of a lambda: a `NoAbs` body raised under the binder.
fn lam_body(tc: &mut Tc<'_>, b: Abs<TermId>) -> TermId {
    match b.kind {
        crate::syntax_internal::AbsKind::Abs => b.body,
        crate::syntax_internal::AbsKind::NoAbs => {
            crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, b.body)
        }
    }
}

/// `absBody` of a `Pi`'s codomain.
fn pi_cod(tc: &mut Tc<'_>, b: Abs<Type>) -> Type {
    match b.kind {
        crate::syntax_internal::AbsKind::Abs => b.body,
        crate::syntax_internal::AbsKind::NoAbs => {
            let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
            crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, b.body)
        }
    }
}

fn extend_bvs(bvs: &Telescope, name: agda_utils::Symbol, dom: DomId) -> Telescope {
    let mut t = bvs.clone();
    t.entries.push(TeleEntry { name, dom });
    t
}

enum HTask {
    /// `allHoles (a, hd) es`, from index `k` of `es`; `hd` is `hd es[..k]`,
    /// read by a `Proj`, and `path` leads to the node owning `es`.
    Elims { bvs: Telescope, a: Type, hd: TermId, path: Vec<Step>, es: Vec<Elim>, k: usize },
    /// `allHoles a u`, `u` at `path`.
    Term { bvs: Telescope, a: Type, path: Vec<Step>, u: TermId },
    /// `allHoles_ s`.
    Sort { bvs: Telescope, path: Vec<Step>, s: SortId },
    /// `allHoles_ l`.
    Level { bvs: Telescope, path: Vec<Step>, l: LevelId },
}

impl HTask {
    fn bvs(&self) -> &Telescope {
        match self {
            HTask::Elims { bvs, .. } | HTask::Term { bvs, .. } | HTask::Sort { bvs, .. } | HTask::Level { bvs, .. } => bvs,
        }
    }
}

fn push_opaque(tc: &mut Tc<'_>, roots: &[TermId], out: &mut Vec<HoleItem>) {
    let mut names = Vec::new();
    head_names_in(tc, roots, &mut names);
    if !names.is_empty() {
        out.push(HoleItem::Opaque(names));
    }
}

/// `allHolesList (a, hd) es` (`Confluence.hs:717`, the instances at
/// `:789-890`), in upstream's order.  Runs in the rule's context; each task
/// runs with its bound variables added.
fn all_holes(tc: &mut Tc<'_>, a: Type, hd: TermId, es: &[Elim]) -> TCM<Vec<HoleItem>> {
    let mut out = Vec::new();
    let mut stack =
        vec![HTask::Elims { bvs: Telescope::empty(), a, hd, path: Vec::new(), es: es.to_vec(), k: 0 }];
    while let Some(t) = stack.pop() {
        let bvs = t.bvs().clone();
        tc.add_context_tele(&bvs, |tc| all_holes_step(tc, t, &mut out, &mut stack))?;
    }
    Ok(out)
}

fn all_holes_step(tc: &mut Tc<'_>, t: HTask, out: &mut Vec<HoleItem>, stack: &mut Vec<HTask>) -> TCM<()> {
    match t {
        // `instance AllHoles Elims`.
        HTask::Elims { bvs, a, hd, path, es, k } => {
            if k >= es.len() {
                return Ok(());
            }
            match es[k] {
                // ```haskell
                // Apply x -> do
                //   ~(Pi b c) <- unEl <$> reduce a
                //   let a'  = c `absApp` unArg x
                //       hd' = hd . (e:)
                //   (fmap ((:es) . Apply) <$> allHoles b x)
                //    <|> (fmap (e:) <$> allHoles (a' , hd') es)
                // ```
                Elim::Apply(_, x) => {
                    let ab = crate::reduce::whnf_type(tc, a.term)?.ignore();
                    let Term::Pi(dom, cod) = tc.st.terms.view(ab) else {
                        push_opaque(tc, &elim_terms(&es[k..]), out);
                        return Ok(());
                    };
                    let b = crate::rules::term::dom_type(tc, dom);
                    let a2 = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, cod, x);
                    let hd2 = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, hd, &[es[k]]);
                    let mut p2 = path.clone();
                    p2.push(Step::Arg(k as u32));
                    stack.push(HTask::Elims { bvs: bvs.clone(), a: a2, hd: hd2, path, es, k: k + 1 });
                    stack.push(HTask::Term { bvs, a: b, path: p2, u: x });
                }
                // ```haskell
                // Proj o f -> do
                //   ~(Just (El _ (Pi b c))) <- getDefType f =<< reduce a
                //   let a' = c `absApp` hd []
                //   hd' <- applyE <$> applyDef o f (argFromDom b $> hd [])
                //   fmap (e:) <$> allHoles (a' , hd') es
                // ```
                Elim::Proj(o, f) => match crate::conversion::elims::project_typed(tc, hd, a, o, f)? {
                    Some((hd2, a2)) => stack.push(HTask::Elims { bvs, a: a2, hd: hd2, path, es, k: k + 1 }),
                    None => push_opaque(tc, &elim_terms(&es[k + 1..]), out),
                },
                // `IApply x y u -> empty -- TODO: support --confluence-check + --cubical`.
                Elim::IApply(..) => {}
            }
        }
        // `instance AllHoles Term`.
        HTask::Term { bvs, a, path, u } => {
            let es: Vec<Elim> = tc.st.terms.spine(u).to_vec();
            match tc.st.terms.view(u) {
                Term::Var(i, _) => {
                    let Some(ai) = crate::conversion::elims::type_of_bv_shifted(tc, i) else {
                        return Err(TCErr::NotImplemented("allHoles: a variable out of scope"));
                    };
                    let hd = tc.st.terms.var(Tier::Scratch, i, &[]);
                    stack.push(HTask::Elims { bvs, a: ai, hd, path, es, k: 0 });
                }
                // ```haskell
                // Lam i u -> do
                //   ~(Pi b c) <- unEl <$> reduce a
                //   fmap (Lam i) <$> allHoles (b,c) u
                // ```
                // with `instance AllHoles (Abs Term)`'s `addContext` and
                // `ohAddBV (absName a) dom`.
                Term::Lam(_, lb) => {
                    let ab = crate::reduce::whnf_type(tc, a.term)?.ignore();
                    let Term::Pi(dom, cod) = tc.st.terms.view(ab) else {
                        push_opaque(tc, &[u], out);
                        return Ok(());
                    };
                    let c = pi_cod(tc, cod);
                    let body = lam_body(tc, lb);
                    let mut p2 = path;
                    p2.push(Step::LamBody);
                    stack.push(HTask::Term { bvs: extend_bvs(&bvs, cod.name, dom), a: c, path: p2, u: body });
                }
                Term::Lit(_) | Term::DontCare(_) | Term::Dummy(..) => {}
                // ```haskell
                // v@(Def f es) -> do
                //   fa <- defType <$> getConstInfo f
                //   pure (idHole a v) <|> (fmap (Def f) <$> allHoles (fa , Def f) es)
                // ```
                Term::Def(f, _) => {
                    let fa = def_type(tc, f)?;
                    out.push(HoleItem::Hole(Hole {
                        bvs: bvs.clone(),
                        path: path.clone(),
                        ty: a,
                        head: Head::Def(f),
                        elims: es.clone(),
                    }));
                    let hd = tc.st.terms.def(Tier::Scratch, f, &[]);
                    stack.push(HTask::Elims { bvs, a: fa, hd, path, es, k: 0 });
                }
                // ```haskell
                // v@(Con c ci es) -> do
                //   ca <- snd . fromMaybe __IMPOSSIBLE__ <$> do
                //     getFullyAppliedConType c =<< reduce a
                //   pure (idHole a v) <|> (fmap (Con c ci) <$> allHoles (ca , Con c ci) es)
                // ```
                Term::Con(c, ci, _) => {
                    out.push(HoleItem::Hole(Hole {
                        bvs: bvs.clone(),
                        path: path.clone(),
                        ty: a,
                        head: Head::Con(c, ci),
                        elims: es.clone(),
                    }));
                    let ar = crate::reduce::whnf_type(tc, a.term)?.ignore();
                    let ar = Type { sort: a.sort, term: ar };
                    match crate::rules::lhs::fully_applied_con_type(tc, c, ar)? {
                        Some((_, _, ca)) => {
                            let hd = tc.st.terms.con(Tier::Scratch, c, ci, &[]);
                            stack.push(HTask::Elims { bvs, a: ca, hd, path, es, k: 0 });
                        }
                        None => push_opaque(tc, &elim_terms(&es), out),
                    }
                }
                // ```haskell
                // Pi a b ->
                //   (fmap (\a -> Pi a b) <$> allHoles_ a) <|>
                //   (fmap (\b -> Pi a b) <$> allHoles a b)
                // ```
                // `instance AllHoles Type`: `allHoles (sort s) a`.
                Term::Pi(dom, cod) => {
                    let d = *tc.st.terms.dom(dom);
                    let Some(ds) = d.sort else {
                        push_opaque(tc, &[u], out);
                        return Ok(());
                    };
                    let c = pi_cod(tc, cod);
                    let ca = crate::check_internal::sort_as_type(tc, c.sort);
                    let mut pc = path.clone();
                    pc.push(Step::PiCod);
                    stack.push(HTask::Term { bvs: extend_bvs(&bvs, cod.name, dom), a: ca, path: pc, u: c.term });
                    let da = crate::check_internal::sort_as_type(tc, ds);
                    let mut pd = path;
                    pd.push(Step::PiDom);
                    stack.push(HTask::Term { bvs, a: da, path: pd, u: d.value });
                }
                Term::Sort(s) => {
                    let mut p2 = path;
                    p2.push(Step::SortOf);
                    stack.push(HTask::Sort { bvs, path: p2, s });
                }
                Term::Level(l) => {
                    let mut p2 = path;
                    p2.push(Step::LevelOf);
                    stack.push(HTask::Level { bvs, path: p2, l });
                }
                Term::MetaV(..) => {
                    return Err(TCErr::NotImplemented("allHoles: a metavariable (__IMPOSSIBLE__)"))
                }
            }
        }
        // `instance AllHoles Sort`.
        HTask::Sort { bvs, path, s } => match tc.st.terms.view_sort(s) {
            Sort::Univ(_, l) => {
                let mut p2 = path;
                p2.push(Step::UnivLevel);
                stack.push(HTask::Level { bvs, path: p2, l });
            }
            // ```haskell
            // DefS f es -> do
            //   fa <- defType <$> getConstInfo f
            //   fmap (DefS f) <$> allHoles (fa , Def f) es
            // ```
            Sort::DefS(f, _) => {
                let es: Vec<Elim> = tc.st.terms.view_sort_spine(s).to_vec();
                let fa = def_type(tc, f)?;
                let hd = tc.st.terms.def(Tier::Scratch, f, &[]);
                stack.push(HTask::Elims { bvs, a: fa, hd, path, es, k: 0 });
            }
            // `PiSort`, `FunSort`, `UnivSort`, `MetaS`: `__IMPOSSIBLE__`.
            Sort::PiSort(..) | Sort::FunSort(..) | Sort::UnivSort(..) | Sort::MetaS(..) => {
                let v = tc.st.terms.sort_term(Tier::Scratch, s);
                push_opaque(tc, &[v], out);
            }
            _ => {}
        },
        // `instance AllHoles Level`, `[PlusLevel]`, `PlusLevel`:
        // `allHoles la l` at `levelType'` for each atom, in order.
        HTask::Level { bvs, path, l } => {
            let ps: Vec<PlusLevel> = tc.st.terms.level_plus(l).to_vec();
            if ps.is_empty() {
                return Ok(());
            }
            let la = crate::monad::builtin::level_type(tc)?;
            for (j, p) in ps.iter().enumerate().rev() {
                let mut p2 = path.clone();
                p2.push(Step::Plus(j as u32));
                stack.push(HTask::Term { bvs: bvs.clone(), a: la, path: p2, u: p.atom });
            }
        }
    }
    Ok(())
}

/// The child of `n` at `s`, with binders opened as [`all_holes`] opens them.
fn navigate(tc: &mut Tc<'_>, n: Node, s: Step) -> Node {
    match (n, s) {
        (Node::T(t), Step::Arg(k)) => match tc.st.terms.spine(t)[k as usize] {
            Elim::Apply(_, v) => Node::T(v),
            _ => unreachable!("navigate: a hole path through a non-Apply elimination"),
        },
        (Node::S(x), Step::Arg(k)) => match tc.st.terms.view_sort_spine(x)[k as usize] {
            Elim::Apply(_, v) => Node::T(v),
            _ => unreachable!("navigate: a hole path through a non-Apply elimination"),
        },
        (Node::T(t), Step::LamBody) => match tc.st.terms.view(t) {
            Term::Lam(_, b) => Node::T(lam_body(tc, b)),
            _ => unreachable!("navigate: LamBody on a non-lambda"),
        },
        (Node::T(t), Step::PiDom) => match tc.st.terms.view(t) {
            Term::Pi(d, _) => Node::T(tc.st.terms.dom(d).value),
            _ => unreachable!("navigate: PiDom on a non-Pi"),
        },
        (Node::T(t), Step::PiCod) => match tc.st.terms.view(t) {
            Term::Pi(_, c) => Node::T(pi_cod(tc, c).term),
            _ => unreachable!("navigate: PiCod on a non-Pi"),
        },
        (Node::T(t), Step::SortOf) => match tc.st.terms.view(t) {
            Term::Sort(x) => Node::S(x),
            _ => unreachable!("navigate: SortOf on a non-sort"),
        },
        (Node::S(x), Step::UnivLevel) => match tc.st.terms.view_sort(x) {
            Sort::Univ(_, l) => Node::L(l),
            _ => unreachable!("navigate: UnivLevel on a non-Univ"),
        },
        (Node::T(t), Step::LevelOf) => match tc.st.terms.view(t) {
            Term::Level(l) => Node::L(l),
            _ => unreachable!("navigate: LevelOf on a non-level"),
        },
        (Node::L(l), Step::Plus(j)) => Node::T(tc.st.terms.level_plus(l)[j as usize].atom),
        _ => unreachable!("navigate: a step that does not fit its node"),
    }
}

fn replace_arg(es: &[Elim], k: u32, w: TermId) -> Vec<Elim> {
    let mut es = es.to_vec();
    if let Elim::Apply(info, _) = es[k as usize] {
        es[k as usize] = Elim::Apply(info, w);
    }
    es
}

/// `n` with its child at `s` replaced by `c`.  A binder is rebuilt as an
/// `Abs` over the opened body.
fn rebuild(tc: &mut Tc<'_>, n: Node, s: Step, c: Node) -> Node {
    let tier = Tier::Scratch;
    match (n, s, c) {
        (Node::T(t), Step::Arg(k), Node::T(w)) => {
            let es = replace_arg(tc.st.terms.spine(t), k, w);
            Node::T(match tc.st.terms.view(t) {
                Term::Var(i, _) => tc.st.terms.var(tier, i, &es),
                Term::Def(f, _) => tc.st.terms.def(tier, f, &es),
                Term::Con(h, ci, _) => tc.st.terms.con(tier, h, ci, &es),
                Term::MetaV(m, _) => tc.st.terms.meta_v(tier, m, &es),
                _ => unreachable!("rebuild: Arg on a term with no spine"),
            })
        }
        (Node::S(x), Step::Arg(k), Node::T(w)) => {
            let es = replace_arg(tc.st.terms.view_sort_spine(x), k, w);
            match tc.st.terms.view_sort(x) {
                Sort::DefS(f, _) => Node::S(tc.st.terms.def_s(tier, f, &es)),
                _ => unreachable!("rebuild: Arg on a sort that is not DefS"),
            }
        }
        (Node::T(t), Step::LamBody, Node::T(w)) => match tc.st.terms.view(t) {
            Term::Lam(info, b) => Node::T(tc.st.terms.lam(tier, info, Abs::abs(b.name, w))),
            _ => unreachable!(),
        },
        (Node::T(t), Step::PiDom, Node::T(w)) => match tc.st.terms.view(t) {
            Term::Pi(d, cod) => {
                let dom = *tc.st.terms.dom(d);
                let d2 = tc.st.terms.alloc_dom(tier, Dom { value: w, ..dom });
                Node::T(tc.st.terms.pi(tier, d2, cod))
            }
            _ => unreachable!(),
        },
        (Node::T(t), Step::PiCod, Node::T(w)) => match tc.st.terms.view(t) {
            Term::Pi(d, cod) => {
                let sort = pi_cod(tc, cod).sort;
                Node::T(tc.st.terms.pi(tier, d, Abs::abs(cod.name, Type { sort, term: w })))
            }
            _ => unreachable!(),
        },
        (Node::T(_), Step::SortOf, Node::S(x)) => Node::T(tc.st.terms.sort_term(tier, x)),
        (Node::S(x), Step::UnivLevel, Node::L(l)) => match tc.st.terms.view_sort(x) {
            Sort::Univ(u, _) => Node::S(tc.st.terms.univ_sort(tier, u, l)),
            _ => unreachable!(),
        },
        (Node::T(_), Step::LevelOf, Node::L(l)) => Node::T(tc.st.terms.level_term(tier, l)),
        (Node::L(l), Step::Plus(j), Node::T(w)) => {
            let constant = tc.st.terms.level(l).constant;
            let mut ps: Vec<PlusLevel> = tc.st.terms.level_plus(l).to_vec();
            ps[j as usize].atom = w;
            Node::L(tc.st.terms.max_level(tier, constant, &ps))
        }
        _ => unreachable!("rebuild: a step that does not fit its node"),
    }
}

/// `ohPlugHole`: the top-level spine `es` with the subterm at `path`
/// replaced by `w` (in the context extended by the hole's bound variables).
fn plug(tc: &mut Tc<'_>, es: &[Elim], path: &[Step], w: TermId) -> Vec<Elim> {
    let Some((&Step::Arg(k0), rest)) = path.split_first() else {
        unreachable!("plug: a hole path that does not start at an argument");
    };
    let Elim::Apply(_, top) = es[k0 as usize] else {
        unreachable!("plug: a hole path through a non-Apply elimination");
    };
    // nodes[i] is the node reached after rest[..i].
    let mut nodes: Vec<Node> = Vec::with_capacity(rest.len() + 1);
    nodes.push(Node::T(top));
    for &s in rest {
        let n = navigate(tc, *nodes.last().expect("non-empty"), s);
        nodes.push(n);
    }
    let mut cur = Node::T(w);
    for i in (0..rest.len()).rev() {
        cur = rebuild(tc, nodes[i], rest[i], cur);
    }
    let Node::T(cur) = cur else { unreachable!("plug: the top argument rebuilt as a non-term") };
    replace_arg(es, k0, cur)
}

/* -------------------------------------------------------------------------- */
/* Metas                                                                      */
/* -------------------------------------------------------------------------- */

/// `makeMetaSubst gamma = parallelS . reverse . map unArg <$> newTelMeta gamma`.
fn make_meta_subst(tc: &mut Tc<'_>, tel: &Telescope) -> TCM<SubstId> {
    let mut ms: Vec<TermId> = Vec::with_capacity(tel.entries.len());
    for e in &tel.entries {
        let a = crate::rules::term::dom_type(tc, e.dom);
        let rev: Vec<TermId> = ms.iter().rev().copied().collect();
        let rho = crate::substitute::parallel_s(&mut tc.st.terms, &rev);
        let a = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, a);
        let modality = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).modality.clone();
        let (_, v) = crate::rules::modality::apply_modality_to_context(tc, &modality, |tc| {
            crate::meta_vars::new_value_meta_eta(tc, a)
        })?;
        ms.push(v);
    }
    let rev: Vec<TermId> = ms.iter().rev().copied().collect();
    Ok(crate::substitute::parallel_s(&mut tc.st.terms, &rev))
}

#[derive(Clone, Copy)]
enum MJob {
    T(TermId, u32),
    S(SortId, u32),
    L(LevelId, u32),
    D(DomId, u32),
}

#[derive(Default)]
struct MMemo {
    t: FxHashMap<(TermId, u32), TermId>,
    s: FxHashMap<(SortId, u32), SortId>,
    l: FxHashMap<(LevelId, u32), LevelId>,
    d: FxHashMap<(DomId, u32), DomId>,
}

impl MMemo {
    fn done(&self, j: MJob) -> bool {
        match j {
            MJob::T(t, k) => self.t.contains_key(&(t, k)),
            MJob::S(s, k) => self.s.contains_key(&(s, k)),
            MJob::L(l, k) => self.l.contains_key(&(l, k)),
            MJob::D(d, k) => self.d.contains_key(&(d, k)),
        }
    }
    fn t(&self, t: TermId, k: u32) -> TermId {
        self.t.get(&(t, k)).copied().unwrap_or(t)
    }
    fn s(&self, s: SortId, k: u32) -> SortId {
        self.s.get(&(s, k)).copied().unwrap_or(s)
    }
    fn l(&self, l: LevelId, k: u32) -> LevelId {
        self.l.get(&(l, k)).copied().unwrap_or(l)
    }
    fn d(&self, d: DomId, k: u32) -> DomId {
        self.d.get(&(d, k)).copied().unwrap_or(d)
    }
    fn elim(&self, e: Elim, k: u32) -> Elim {
        match e {
            Elim::Apply(i, u) => Elim::Apply(i, self.t(u, k)),
            Elim::Proj(o, f) => Elim::Proj(o, f),
            Elim::IApply(x, y, r) => Elim::IApply(self.t(x, k), self.t(y, k), self.t(r, k)),
        }
    }
}

/// `metasToVars` (`Confluence.hs:894`): `MetaV x es` with `x ↦ i` becomes
/// `Var (i + depth) es`.  Iterative, memoised on (node, depth).  Sort metas
/// are left alone, as upstream's.
struct MetasToVars<'m> {
    index: &'m FxHashMap<MetaId, u32>,
    memo: MMemo,
}

impl MetasToVars<'_> {
    fn term(&mut self, tc: &mut Tc<'_>, t: TermId) -> TermId {
        self.run(tc, MJob::T(t, 0));
        self.memo.t(t, 0)
    }
    fn ty(&mut self, tc: &mut Tc<'_>, a: Type) -> Type {
        self.run(tc, MJob::T(a.term, 0));
        self.run(tc, MJob::S(a.sort, 0));
        Type { term: self.memo.t(a.term, 0), sort: self.memo.s(a.sort, 0) }
    }

    fn run(&mut self, tc: &mut Tc<'_>, root: MJob) {
        enum F {
            Visit(MJob),
            Build(MJob),
        }
        let mut stack = vec![F::Visit(root)];
        let push_es = |stack: &mut Vec<F>, es: &[Elim], k: u32| {
            for e in es {
                match *e {
                    Elim::Apply(_, u) => stack.push(F::Visit(MJob::T(u, k))),
                    Elim::Proj(..) => {}
                    Elim::IApply(x, y, r) => {
                        stack.push(F::Visit(MJob::T(x, k)));
                        stack.push(F::Visit(MJob::T(y, k)));
                        stack.push(F::Visit(MJob::T(r, k)));
                    }
                }
            }
        };
        while let Some(f) = stack.pop() {
            match f {
                F::Visit(j) => {
                    if self.memo.done(j) {
                        continue;
                    }
                    stack.push(F::Build(j));
                    match j {
                        MJob::T(t, k) => match tc.st.terms.view(t) {
                            Term::Var(..) | Term::Def(..) | Term::Con(..) | Term::MetaV(..) => {
                                let es = tc.st.terms.spine(t).to_vec();
                                push_es(&mut stack, &es, k);
                            }
                            Term::Lam(_, b) => stack.push(F::Visit(MJob::T(b.body, k + 1))),
                            Term::Pi(d, cod) => {
                                stack.push(F::Visit(MJob::D(d, k)));
                                stack.push(F::Visit(MJob::T(cod.body.term, k + 1)));
                                stack.push(F::Visit(MJob::S(cod.body.sort, k + 1)));
                            }
                            Term::Sort(s) => stack.push(F::Visit(MJob::S(s, k))),
                            Term::Level(l) => stack.push(F::Visit(MJob::L(l, k))),
                            Term::DontCare(u) => stack.push(F::Visit(MJob::T(u, k))),
                            Term::Lit(_) | Term::Dummy(..) => {}
                        },
                        MJob::S(s, k) => match tc.st.terms.view_sort(s) {
                            Sort::Univ(_, l) => stack.push(F::Visit(MJob::L(l, k))),
                            Sort::PiSort(d, s1, cod) => {
                                stack.push(F::Visit(MJob::D(d, k)));
                                stack.push(F::Visit(MJob::S(s1, k)));
                                stack.push(F::Visit(MJob::S(cod.body, k + 1)));
                            }
                            Sort::FunSort(a, b) => {
                                stack.push(F::Visit(MJob::S(a, k)));
                                stack.push(F::Visit(MJob::S(b, k)));
                            }
                            Sort::UnivSort(a) => stack.push(F::Visit(MJob::S(a, k))),
                            Sort::MetaS(..) | Sort::DefS(..) => {
                                let es = tc.st.terms.view_sort_spine(s).to_vec();
                                push_es(&mut stack, &es, k);
                            }
                            _ => {}
                        },
                        MJob::L(l, k) => {
                            for p in tc.st.terms.level_plus(l).to_vec() {
                                stack.push(F::Visit(MJob::T(p.atom, k)));
                            }
                        }
                        MJob::D(d, k) => {
                            let dom: Dom = *tc.st.terms.dom(d);
                            stack.push(F::Visit(MJob::T(dom.value, k)));
                            if let Some(s) = dom.sort {
                                stack.push(F::Visit(MJob::S(s, k)));
                            }
                            if let Some(v) = dom.tactic {
                                stack.push(F::Visit(MJob::T(v, k)));
                            }
                        }
                    }
                }
                F::Build(j) => self.build(tc, j),
            }
        }
    }

    fn build(&mut self, tc: &mut Tc<'_>, j: MJob) {
        let tier = Tier::Scratch;
        let memo = &mut self.memo;
        match j {
            MJob::T(t, k) => {
                let terms = &mut tc.st.terms;
                let node = terms.view(t);
                let r = match node {
                    Term::Var(..) | Term::Def(..) | Term::Con(..) | Term::MetaV(..) => {
                        let es = terms.spine(t).to_vec();
                        let es2: Vec<Elim> = es.iter().map(|e| memo.elim(*e, k)).collect();
                        match node {
                            Term::MetaV(m, _) if self.index.contains_key(&m) => {
                                terms.var(tier, self.index[&m] + k, &es2)
                            }
                            _ if es2 == es => t,
                            Term::Var(i, _) => terms.var(tier, i, &es2),
                            Term::Def(f, _) => terms.def(tier, f, &es2),
                            Term::Con(c, ci, _) => terms.con(tier, c, ci, &es2),
                            Term::MetaV(m, _) => terms.meta_v(tier, m, &es2),
                            _ => t,
                        }
                    }
                    Term::Lam(info, b) => {
                        let body = memo.t(b.body, k + 1);
                        if body == b.body {
                            t
                        } else {
                            terms.lam(tier, info, Abs { body, ..b })
                        }
                    }
                    Term::Pi(d, cod) => {
                        let d2 = memo.d(d, k);
                        let body = Type { sort: memo.s(cod.body.sort, k + 1), term: memo.t(cod.body.term, k + 1) };
                        if d2 == d && body.sort == cod.body.sort && body.term == cod.body.term {
                            t
                        } else {
                            terms.pi(tier, d2, Abs { body, ..cod })
                        }
                    }
                    Term::Sort(s) => {
                        let s2 = memo.s(s, k);
                        if s2 == s {
                            t
                        } else {
                            terms.sort_term(tier, s2)
                        }
                    }
                    Term::Level(l) => {
                        let l2 = memo.l(l, k);
                        if l2 == l {
                            t
                        } else {
                            terms.level_term(tier, l2)
                        }
                    }
                    Term::DontCare(u) => {
                        let u2 = memo.t(u, k);
                        if u2 == u {
                            t
                        } else {
                            terms.dont_care(tier, u2)
                        }
                    }
                    Term::Lit(_) | Term::Dummy(..) => t,
                };
                memo.t.insert((t, k), r);
            }
            MJob::S(s, k) => {
                let terms = &mut tc.st.terms;
                let r = match terms.view_sort(s) {
                    Sort::Univ(u, l) => {
                        let l2 = memo.l(l, k);
                        if l2 == l {
                            s
                        } else {
                            terms.univ_sort(tier, u, l2)
                        }
                    }
                    Sort::PiSort(d, s1, cod) => {
                        let (d2, s12, c2) = (memo.d(d, k), memo.s(s1, k), memo.s(cod.body, k + 1));
                        if d2 == d && s12 == s1 && c2 == cod.body {
                            s
                        } else {
                            terms.pi_sort(tier, d2, s12, Abs { body: c2, ..cod })
                        }
                    }
                    Sort::FunSort(a, b) => {
                        let (a2, b2) = (memo.s(a, k), memo.s(b, k));
                        if a2 == a && b2 == b {
                            s
                        } else {
                            terms.fun_sort(tier, a2, b2)
                        }
                    }
                    Sort::UnivSort(a) => {
                        let a2 = memo.s(a, k);
                        if a2 == a {
                            s
                        } else {
                            terms.univ_sort_of(tier, a2)
                        }
                    }
                    node @ (Sort::MetaS(..) | Sort::DefS(..)) => {
                        let es = terms.view_sort_spine(s).to_vec();
                        let es2: Vec<Elim> = es.iter().map(|e| memo.elim(*e, k)).collect();
                        if es2 == es {
                            s
                        } else {
                            match node {
                                Sort::MetaS(m, _) => terms.meta_s(tier, m, &es2),
                                Sort::DefS(f, _) => terms.def_s(tier, f, &es2),
                                _ => s,
                            }
                        }
                    }
                    _ => s,
                };
                memo.s.insert((s, k), r);
            }
            MJob::L(l, k) => {
                let terms = &mut tc.st.terms;
                let lv = terms.level(l);
                let ps: Vec<PlusLevel> = terms.level_plus(l).to_vec();
                let ps2: Vec<PlusLevel> =
                    ps.iter().map(|p| PlusLevel { n: p.n, atom: memo.t(p.atom, k) }).collect();
                let r = if ps2.iter().zip(&ps).all(|(a, b)| a.atom == b.atom) {
                    l
                } else {
                    terms.max_level(tier, lv.constant, &ps2)
                };
                memo.l.insert((l, k), r);
            }
            MJob::D(d, k) => {
                let dom: Dom = *tc.st.terms.dom(d);
                let value = memo.t(dom.value, k);
                let sort = dom.sort.map(|s| memo.s(s, k));
                let tactic = dom.tactic.map(|v| memo.t(v, k));
                let r = if value == dom.value && sort == dom.sort && tactic == dom.tactic {
                    d
                } else {
                    tc.st.terms.alloc_dom(tier, Dom { value, sort, tactic, ..dom })
                };
                memo.d.insert((d, k), r);
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Warnings                                                                   */
/* -------------------------------------------------------------------------- */

fn show(tc: &Tc<'_>, t: TermId) -> String {
    agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, t))
}

fn warn(tc: &mut Tc<'_>, name: &'static str, message: String) {
    let range = tc.env.cold.range;
    tc.st.warn(TCWarning { context: None, name, range, message: message.into_boxed_str(), deferred: false, terms: crate::monad::state::PrintedTerms::No });
}

/// `localTCStateSavingWarnings`: run `k`, then roll the state back, keeping
/// the warnings it raised.
fn saving_warnings(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> TCM<()>) -> TCM<()> {
    let mark = tc.st.undo_mark();
    let before = tc.st.warning_count();
    let r = k(tc);
    let kept = tc.st.take_warnings_since(before);
    tc.st.rollback(mark);
    tc.st.reapply_warnings(kept);
    r
}

/* -------------------------------------------------------------------------- */
/* The check                                                                  */
/* -------------------------------------------------------------------------- */

/// `tryUnification lhs1 lhs2 f` (`Confluence.hs:541`): `Some` when `f`
/// succeeded with no constraints left, `None` when it threw a type error;
/// `RewriteMaybeNonConfluent` and `None` when constraints are left.
fn try_unification<T>(
    tc: &mut Tc<'_>,
    lhs1: TermId,
    lhs2: TermId,
    f: impl FnOnce(&mut Tc<'_>) -> TCM<T>,
) -> TCM<Option<T>> {
    let mut out: Option<Option<T>> = None;
    let pid = probed(tc, |tc| {
        crate::constraints::new_problem(tc, |tc| {
            // `computingOverlap (Just <$> f) `catchError` \case TypeError{} ->
            // return Nothing`: `catchError` restores the state.
            let mark = tc.st.undo_mark();
            match f(tc) {
                Ok(x) => {
                    tc.st.commit(mark);
                    out = Some(Some(x));
                    Ok(())
                }
                Err(TCErr::TypeError(_)) => {
                    tc.st.rollback(mark);
                    out = Some(None);
                    Ok(())
                }
                Err(e) => {
                    tc.st.commit(mark);
                    Err(e)
                }
            }
        })
    })?;
    if std::env::var_os("RAGDA_CONF_DEBUG").is_some() {
        eprintln!(
            "CONF tryUnification {} =?= {}: unified={:?} solved={}",
            show(tc, lhs1),
            show(tc, lhs2),
            out.as_ref().map(|o| o.is_some()),
            crate::constraints::is_problem_solved(tc, pid)
        );
    }
    if crate::constraints::is_problem_solved(tc, pid) {
        return Ok(out.flatten());
    }
    let (l1, l2) = (show(tc, lhs1), show(tc, lhs2));
    warn(
        tc,
        "RewriteMaybeNonConfluent",
        format!(
            "Couldn't determine overlap between left-hand sides {l1} and {l2} because of \
             unsolved constraints"
        ),
    );
    Ok(None)
}

/// `checkCriticalPair a hd es rhs1 rhs2`, the `LocalConfluenceCheck` arm.
fn check_critical_pair(
    tc: &mut Tc<'_>,
    a: Type,
    hd: Head,
    es: Vec<Elim>,
    rhs1: TermId,
    rhs2: TermId,
) -> TCM<()> {
    use crate::meta_vars::instantiate_full::{instantiate_full, instantiate_full_type};
    let a = instantiate_full_type(tc, a)?;
    let mut es2 = Vec::with_capacity(es.len());
    for e in es {
        es2.push(match e {
            Elim::Apply(i, u) => Elim::Apply(i, instantiate_full(tc, u)?),
            Elim::Proj(o, q) => Elim::Proj(o, q),
            Elim::IApply(x, y, r) => {
                Elim::IApply(instantiate_full(tc, x)?, instantiate_full(tc, y)?, instantiate_full(tc, r)?)
            }
        });
    }
    let es = es2;
    let rhs1 = instantiate_full(tc, rhs1)?;
    let rhs2 = instantiate_full(tc, rhs2)?;

    // `ms = Set.toList $ allMetas singleton (a, es, rhs1, rhs2)`.
    let collect = |tc: &mut Tc<'_>, a: Type, es: &[Elim], r1: TermId, r2: TermId| {
        let mut ms = Vec::new();
        crate::meta_vars::all_metas_in_ty(tc, a, &mut ms);
        for u in elim_terms(es) {
            crate::meta_vars::all_metas_in(tc, u, &mut ms);
        }
        crate::meta_vars::all_metas_in(tc, r1, &mut ms);
        crate::meta_vars::all_metas_in(tc, r2, &mut ms);
        ms.sort_unstable();
        ms.dedup();
        ms
    };
    let ms = collect(tc, a, &es, rhs1, rhs2);

    // `abstractOverMetas ms`.
    let Some(sorted) = crate::generalize::dependency_sort_metas(tc, &ms)? else {
        return Err(TCErr::NotImplemented("abstractOverMetas: cyclic metas (__IMPOSSIBLE__)"));
    };
    let n = sorted.len() as u32;
    let mut index: FxHashMap<MetaId, u32> = FxHashMap::default();
    let mut gamma = Telescope::empty();
    for (k, &m) in sorted.iter().enumerate() {
        let crate::monad::base::Judgement::HasType { .. } = &tc.st.meta(m).judgement else {
            return Err(TCErr::NotImplemented("a sort metavariable in a critical pair"));
        };
        // `getMetaType`: the type over the meta's context (a hole's bound
        // variables, `addContext bvTel $ makeMetaSubst`), as an iterated
        // `Pi`; the `MetaV`'s spine applies it to that context, and
        // `metasToVars` keeps the spine.
        let mty = crate::meta_vars::meta_type(tc, m)?;
        let mty = instantiate_full_type(tc, mty)?;
        // The entry's type, with the earlier metas as the earlier entries.
        //
        // Known deviation: upstream's `metasToVars (gamma, x)` reaches entry
        // `k` under `k` binders with `metaIndex` still relative to the *whole*
        // telescope, so an earlier meta `j` becomes `Var (n-1-j+k)` rather
        // than `Var (k-1-j)` -- an index past the entry's own context.  The
        // critical pair itself (`x`) is abstracted correctly upstream, and the
        // entry types are only read for a variable's type during
        // `equalTerm`; this port builds the well-scoped telescope.
        let mut inner = Vec::new();
        crate::meta_vars::all_metas_in_ty(tc, mty, &mut inner);
        let mut local: FxHashMap<MetaId, u32> = FxHashMap::default();
        for &x in &inner {
            match sorted[..k].iter().position(|&y| y == x) {
                Some(j) => {
                    local.insert(x, (k - 1 - j) as u32);
                }
                None => {
                    return Err(TCErr::NotImplemented(
                        "a critical pair metavariable whose type mentions a metavariable \
                         that is not an earlier one of the pair (abstractOverMetas)",
                    ))
                }
            }
        }
        let mty = if local.is_empty() {
            mty
        } else {
            MetasToVars { index: &local, memo: MMemo::default() }.ty(tc, mty)
        };
        index.insert(m, n - 1 - k as u32);
        let info = tc.st.terms.intern_arg_info(agda_syntax::common::default_arg_info());
        let dom = tc.st.terms.alloc_dom(
            Tier::Scratch,
            Dom { info, name: NamedNameId::NONE, is_finite: false, tactic: None, sort: Some(mty.sort), value: mty.term },
        );
        gamma.entries.push(TeleEntry { name: agda_utils::Symbol::from("x"), dom });
    }
    let mut mv = MetasToVars { index: &index, memo: MMemo::default() };
    let a = mv.ty(tc, a);
    let es: Vec<Elim> = es
        .iter()
        .map(|e| match *e {
            Elim::Apply(i, u) => Elim::Apply(i, mv.term(tc, u)),
            Elim::Proj(o, q) => Elim::Proj(o, q),
            Elim::IApply(x, y, r) => Elim::IApply(mv.term(tc, x), mv.term(tc, y), mv.term(tc, r)),
        })
        .collect();
    let rhs1 = mv.term(tc, rhs1);
    let rhs2 = mv.term(tc, rhs2);
    if !collect(tc, a, &es, rhs1, rhs2).is_empty() {
        return Err(TCErr::NotImplemented("a critical pair with a sort metavariable left in it"));
    }

    tc.add_context_tele(&gamma, |tc| {
        if tc.st.pragma_options().confluence_check == Some(ConfluenceCheck::GlobalConfluenceCheck) {
            return global_critical_pair(tc, a, hd, &es, rhs1, rhs2);
        }
        // `dontAssignMetas $ noConstraints $ equalTerm a rhs1 rhs2
        //   `catchError` \case TypeError{} -> warning RewriteNonConfluent`.
        let r = tc.scoped(
            |e| e.flags.set_assign_metas(false),
            |tc| {
                let mark = tc.st.undo_mark();
                let r = crate::constraints::no_constraints(tc, |tc| {
                    crate::conversion::equal_term(tc, a, rhs1, rhs2)
                });
                match r {
                    Ok(()) => {
                        tc.st.commit(mark);
                        Ok(true)
                    }
                    Err(TCErr::TypeError(_)) => {
                        tc.st.rollback(mark);
                        Ok(false)
                    }
                    Err(e) => {
                        tc.st.commit(mark);
                        Err(e)
                    }
                }
            },
        )?;
        if std::env::var_os("RAGDA_CONF_DEBUG").is_some() {
            eprintln!(
                "CONF criticalPair n={} {} =?= {}: equal={r}",
                gamma.entries.len(),
                show(tc, rhs1),
                show(tc, rhs2)
            );
        }
        if !r {
            let lhs = hd.apply(tc, &es);
            let (l, r1, r2) = (show(tc, lhs), show(tc, rhs1), show(tc, rhs2));
            warn(
                tc,
                "RewriteNonConfluent",
                format!("Local confluence check failed: {l} reduces to both {r1} and {r2} which are not equal"),
            );
        }
        Ok(())
    })
}

/// `checkConfluenceTop hd rew1 rew2` (`Confluence.hs:191`).
fn check_top(tc: &mut Tc<'_>, hd: Head, rew1: &GRule, rew2: &GRule) -> TCM<()> {
    check_confluence_call(tc, rew1, rew2, |tc| saving_warnings(tc, |tc| {
        let sub1 = make_meta_subst(tc, &rew1.tel)?;
        let sub2 = make_meta_subst(tc, &rew2.tel)?;
        let f = rew1.head;
        let a1 = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, sub1, rew1.ty);
        let a2 = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, sub2, rew2.ty);
        let es1 = nl_elims(tc, &rew1.pats)?;
        let es1 = subst_elims(tc, sub1, &es1);
        let es2 = nl_elims(tc, &rew2.pats)?;
        let es2 = subst_elims(tc, sub2, &es2);
        // "Make sure we are comparing eliminations with the same arity" (#3810).
        let n = es1.len().min(es2.len());
        let (es1p, es1r) = es1.split_at(n);
        let (es2p, es2r) = es2.split_at(n);
        let esr: Vec<Elim> = es1r.iter().chain(es2r.iter()).copied().collect();
        let lhs1_es: Vec<Elim> = es1p.iter().chain(esr.iter()).copied().collect();
        let lhs2_es: Vec<Elim> = es2p.iter().chain(esr.iter()).copied().collect();
        let lhs1 = hd.apply(tc, &lhs1_es);
        let lhs2 = hd.apply(tc, &lhs2_es);
        // "Use type of rewrite rule with the most eliminations".
        let a = if es1r.is_empty() { a2 } else { a1 };
        let (es1p, es2p, es1r, es2r) = (es1p.to_vec(), es2p.to_vec(), es1r.to_vec(), es2r.to_vec());
        let pair = try_unification(tc, lhs1, lhs2, |tc| {
            let fa = def_type(tc, f)?;
            let fpol = crate::conversion::atom::polarity_of(tc, Comparison::CmpEq, f);
            let h0 = hd.apply(tc, &[]);
            only_reduce_types(tc, |tc| {
                crate::conversion::elims::compare_elims(tc, &fpol, &[], fa, h0, &es1p, &es2p)
            })?;
            let r1 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sub1, rew1.rhs);
            let r1 = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, r1, &es2r);
            let r2 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sub2, rew2.rhs);
            let r2 = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, r2, &es1r);
            Ok((r1, r2))
        })?;
        if let Some((r1, r2)) = pair {
            check_critical_pair(tc, a, hd, lhs1_es, r1, r2)?;
        }
        Ok(())
    }))
}

/// One layer of the eta-expansion `forceEtaExpansion` wraps a hole in, outer
/// first: `Lam i (mkAbs "x" _)` or `Con c ci (updateAt i (w <$) fields)`.
enum EtaLayer {
    Lam(ArgInfoId),
    Con(crate::syntax_internal::ConHeadId, crate::syntax_internal::ConInfo, Vec<(ArgInfoId, TermId)>, usize),
}

/// The `OneHole Term` `forceEtaExpansion` returns, in the context it ran in
/// (`bvTel0`): bound variables `bvs`, the contents `head elims`, and the
/// layers its `ohPlugHole` wraps a term in.
struct EtaHole {
    bvs: Telescope,
    layers: Vec<EtaLayer>,
    elims: Vec<Elim>,
}

impl EtaHole {
    /// `ohPlugHole`: wrap `w` (in the context extended by `bvs`) in the
    /// layers, innermost first.
    fn plug(&self, tc: &mut Tc<'_>, mut w: TermId) -> TermId {
        for l in self.layers.iter().rev() {
            w = match l {
                EtaLayer::Lam(info) => {
                    tc.st.terms.lam(Tier::Scratch, *info, Abs::abs(agda_utils::Symbol::from("x"), w))
                }
                EtaLayer::Con(c, ci, fields, i) => {
                    let es: Vec<Elim> = fields
                        .iter()
                        .enumerate()
                        .map(|(j, (info, u))| Elim::Apply(*info, if j == *i { w } else { *u }))
                        .collect();
                    tc.st.terms.con(Tier::Scratch, *c, *ci, &es)
                }
            };
        }
        w
    }
}

/// `forceEtaExpansion a v es` (`Confluence.hs:734`), run under `bv0`: eta-
/// expand `v : a` to the shape (`Apply`/`Proj`) of `es`.  `None` when a
/// projection's record has no eta, or `v` cannot be expanded (#8636).
fn force_eta_expansion(tc: &mut Tc<'_>, bv0: &Telescope, a: Type, v: TermId, es: &[GElim]) -> TCM<Option<EtaHole>> {
    enum Out {
        Lam(ArgInfoId, DomId, Type, TermId),
        Con(EtaLayer, Type, TermId),
        Stop,
    }
    let mut bvs1 = Telescope::empty();
    let mut layers = Vec::new();
    let (mut a, mut v) = (a, v);
    for e in es {
        let mut ctx = bv0.clone();
        ctx.entries.extend(bvs1.entries.iter().cloned());
        let out = tc.add_context_tele(&ctx, |tc| -> TCM<Out> {
            match e {
                // ```haskell
                // Apply (Arg i w) -> do
                //   dom <- defaultArgDom i <$> newTypeMeta_
                //   cod <- addContext dom $ newTypeMeta_
                //   equalType a $ mkPi (("x",) <$> dom) cod
                //   let body = raise 1 v `apply` [Arg i $ var 0]
                //   addContext dom $ fmap (ohAddBV "x" dom . fmap (Lam i . mkAbs "x")) <$>
                //     forceEtaExpansion cod body es
                // ```
                GElim::Apply(i, _) => {
                    let dt = crate::rules::term::new_type_meta(tc)?;
                    let dom = tc.st.terms.alloc_dom(
                        Tier::Scratch,
                        Dom {
                            info: *i,
                            name: NamedNameId::NONE,
                            is_finite: false,
                            tactic: None,
                            sort: Some(dt.sort),
                            value: dt.term,
                        },
                    );
                    let x = agda_utils::Symbol::from("x");
                    let tel1 = crate::syntax_internal::Tele { entries: vec![TeleEntry { name: x, dom }] };
                    let cod = tc.add_context_tele(&tel1, crate::rules::term::new_type_meta)?;
                    let term = tc.st.terms.pi(Tier::Scratch, dom, Abs::abs(x, cod));
                    let sort = tc.st.terms.pi_sort(Tier::Scratch, dom, dt.sort, Abs::abs(x, cod.sort));
                    crate::conversion::equal_type(tc, a, Type { sort, term })?;
                    let v1 = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, v);
                    let x0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
                    let body = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, v1, &[Elim::Apply(*i, x0)]);
                    Ok(Out::Lam(*i, dom, cod, body))
                }
                // ```haskell
                // Proj o f -> do
                //   r <- fromMaybe __IMPOSSIBLE__ <$> getRecordOfField f
                //   Defn{ defType = ra, theDef = RecordDefn rdef } <- getConstInfo r
                //   if not (isEtaRecordDef rdef) then return Nothing else do
                //   pars <- newArgsMeta ra
                //   s <- ra `piApplyM` pars >>= \s -> ifIsSort s return __IMPOSSIBLE__
                //   equalType a $ El s (Def r $ map' Apply pars)
                //   mcfields <- etaExpandRecord_ r pars rdef v
                //   case mcfields of
                //     Nothing -> return Nothing -- Issue #8636: cannot eta-expand
                //     Just (_, c, ci, fields) -> do
                //       let fs        = map' argFromDom $ _recFields rdef
                //           i         = fromMaybe __IMPOSSIBLE__ $ elemIndex f $ map' unArg fs
                //           fContent  = unArg $ fromMaybe __IMPOSSIBLE__ $ fields !!! i
                //           fUpdate w = Con c ci $ map' Apply $ updateAt i (w <$) fields
                //       ~(Just (El _ (Pi b c))) <- getDefType f =<< reduce a
                //       let fa = c `absApp` v
                //       fmap (fmap fUpdate) <$> forceEtaExpansion fa fContent es
                // ```
                // `IApply{} -> __IMPOSSIBLE__ -- Not yet implemented`: the
                // caller skips such rules.
                GElim::IApply(..) => Err(TCErr::NotImplemented("forceEtaExpansion: IApply (__IMPOSSIBLE__)")),
                GElim::Proj(o, f) => {
                    let r = match tc.st.def_id(*f).and_then(|d| tc.st.definition(d)).map(|d| &d.the_def) {
                        Some(Defn::Function(fd)) => match &fd.projection {
                            Some(p) if p.orig.is_some() => p.from_type,
                            _ => return Err(TCErr::NotImplemented("forceEtaExpansion: getRecordOfField (__IMPOSSIBLE__)")),
                        },
                        _ => return Err(TCErr::NotImplemented("forceEtaExpansion: getRecordOfField (__IMPOSSIBLE__)")),
                    };
                    let (ra, fields) = match tc.st.def_id(r).and_then(|d| tc.st.definition(d)) {
                        Some(d) => match &d.the_def {
                            Defn::Record(rd) => (d.ty.get(), rd.fields.clone()),
                            _ => return Err(TCErr::NotImplemented("forceEtaExpansion: a field of a non-record")),
                        },
                        None => return Err(TCErr::NotImplemented("forceEtaExpansion: a record with no definition")),
                    };
                    if !crate::conversion::is_eta_record(tc, r) {
                        return Ok(Out::Stop);
                    }
                    let pars = crate::rules::record::new_args_meta(tc, ra)?;
                    let pvs: Vec<TermId> = pars.iter().map(|(_, u)| *u).collect();
                    let Some(st) = crate::telescope::pi_apply_m(tc, ra, &pvs)? else {
                        return Err(TCErr::NotImplemented("forceEtaExpansion: a record type with too few Pis"));
                    };
                    let st = crate::reduce::whnf_type(tc, st.term)?.ignore();
                    let Term::Sort(s) = tc.st.terms.view(st) else {
                        return Err(TCErr::NotImplemented("forceEtaExpansion: ifIsSort (__IMPOSSIBLE__)"));
                    };
                    let pes: Vec<Elim> = pars.iter().map(|(i, u)| Elim::Apply(*i, *u)).collect();
                    let rt = tc.st.terms.def(Tier::Scratch, r, &pes);
                    crate::conversion::equal_type(tc, a, Type { sort: s, term: rt })?;
                    let Some(ex) = crate::conversion::atom::eta_expand_record_full(tc, false, r, &pes, v)? else {
                        return Ok(Out::Stop);
                    };
                    let Some(i) = fields.iter().position(|fd| fd.thing == *f) else {
                        return Err(TCErr::NotImplemented("forceEtaExpansion: elemIndex f (__IMPOSSIBLE__)"));
                    };
                    let Some(&(_, fcontent)) = ex.args.get(i) else {
                        return Err(TCErr::NotImplemented("forceEtaExpansion: fields !!! i (__IMPOSSIBLE__)"));
                    };
                    let a_red = Type { sort: a.sort, term: crate::reduce::whnf_type(tc, a.term)?.ignore() };
                    let Some((_, fa)) = crate::conversion::elims::project_typed(tc, v, a_red, *o, *f)? else {
                        return Err(TCErr::NotImplemented("forceEtaExpansion: getDefType f (__IMPOSSIBLE__)"));
                    };
                    Ok(Out::Con(EtaLayer::Con(ex.con, ex.con_info, ex.args.clone(), i), fa, fcontent))
                }
            }
        })?;
        match out {
            Out::Lam(info, dom, cod, body) => {
                layers.push(EtaLayer::Lam(info));
                bvs1.entries.push(TeleEntry { name: agda_utils::Symbol::from("x"), dom });
                a = cod;
                v = body;
            }
            Out::Con(layer, fa, fc) => {
                layers.push(layer);
                a = fa;
                v = fc;
            }
            Out::Stop => return Ok(None),
        }
    }
    // `forceEtaExpansion a v [] = return $ Just $ idHole a v`.
    match tc.st.terms.view(v) {
        Term::Def(..) | Term::Con(..) => {}
        _ => return Err(TCErr::NotImplemented("forceEtaExpansion: idHole of a non-Def/Con (__IMPOSSIBLE__)")),
    }
    let elims = tc.st.terms.spine(v).to_vec();
    Ok(Some(EtaHole { bvs: bvs1, layers, elims }))
}

/// Does an entry of `bvs` (in the rule's context) mention one of the rule's
/// own variables?  Upstream adds `ohBoundVars` to the *top* context
/// unsubstituted (`addContext bvTel0`, `Confluence.hs:280`), so such an
/// entry's type would index past its context there.
fn bvs_mention_rule_vars(tc: &mut Tc<'_>, bvs: &Telescope) -> bool {
    for (j, e) in bvs.entries.iter().enumerate() {
        let d = *tc.st.terms.dom(e.dom);
        let mut fv = crate::free::free_var_list(&mut tc.st.terms, &d.value);
        if let Some(s) = d.sort {
            let st = tc.st.terms.sort_term(Tier::Scratch, s);
            fv.extend(crate::free::free_var_list(&mut tc.st.terms, &st));
        }
        if fv.iter().any(|&x| x >= j as u32) {
            return true;
        }
    }
    false
}

/// `checkConfluenceSub hdf hdg rew1 rew2 hole0` (`Confluence.hs:255`).
fn check_sub(tc: &mut Tc<'_>, hdf: Head, rew1: &GRule, rew2: &GRule, top_es: &[Elim], hole0: &Hole) -> TCM<()> {
    check_confluence_call(tc, rew1, rew2, |tc| check_sub_(tc, hdf, rew1, rew2, top_es, hole0))
}

fn check_sub_(tc: &mut Tc<'_>, hdf: Head, rew1: &GRule, rew2: &GRule, top_es: &[Elim], hole0: &Hole) -> TCM<()> {
    // A constructor-headed hole is compared at `defType <$> getConstInfo g`
    // as upstream, the constructor's type with its parameters.
    saving_warnings(tc, |tc| {
        let sub1 = make_meta_subst(tc, &rew1.tel)?;
        // ```haskell
        // let bvTel0     = ohBoundVars hole0
        //     k          = size bvTel0
        //     b0         = applySubst (liftS k sub1) $ ohType hole0
        //     es0        = applySubst (liftS k sub1) $ ohElims hole0
        // ```
        let bv_tel0 = &hole0.bvs;
        let k = bv_tel0.entries.len() as u32;
        if k > 0 && bvs_mention_rule_vars(tc, bv_tel0) {
            return Err(TCErr::NotImplemented(
                "confluence at a subpattern under a binder whose type mentions the rule's \
                 variables (addContext bvTel0 unsubstituted, Confluence.hs:280)",
            ));
        }
        let lsub1 = crate::substitute::lift_s(&mut tc.st.terms, k, sub1);
        let b0 = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, lsub1, hole0.ty);
        let hdg = hole0.head;
        let g = hdg.name(tc);
        let es0 = subst_elims(tc, lsub1, &hole0.elims);
        // "TODO: support IApply in forceEtaExpansion":
        // `unless (any isIApply $ drop (size es0) qs2)`.
        if rew2.pats.iter().skip(es0.len()).any(|e| matches!(e, GElim::IApply(..))) {
            return Ok(());
        }
        //
        // "If the second rewrite rule has more eliminations than the
        // subpattern of the first rule, the only chance of overlap is by
        // eta-expanding the subpattern of the first rule."
        // `mhole1 <- addContext bvTel0 $ forceEtaExpansion b0 (hdg es0) $ drop (size es0) qs2`.
        let v0 = hdg.apply(tc, &es0);
        let qs_rest: Vec<GElim> = rew2.pats.iter().skip(es0.len()).cloned().collect();
        // "Issue #8636: If eta-expansion is not possible … we skip it."
        let Some(hole1) = force_eta_expansion(tc, bv_tel0, b0, v0, &qs_rest)? else {
            return Ok(());
        };
        // `hole = hole1 `composeHole` hole0`: `ohBoundVars = bvTel0 `abstract`
        // ohBoundVars hole1`, `ohPlugHole = ohPlugHole hole0 . ohPlugHole hole1`.
        let mut bv_tel = bv_tel0.clone();
        bv_tel.entries.extend(hole1.bvs.entries.iter().cloned());
        let bv_tel = &bv_tel;
        let kk = bv_tel.entries.len() as u32;
        let sub2 = tc.add_context_tele(bv_tel, |tc| make_meta_subst(tc, &rew2.tel))?;
        // `es1 = applySubst (liftS (size bvTel) sub1) es'`.
        let lsub1k = crate::substitute::lift_s(&mut tc.st.terms, kk, sub1);
        let es1 = subst_elims(tc, lsub1k, &hole1.elims);
        let es2 = nl_elims(tc, &rew2.pats)?;
        let es2 = subst_elims(tc, sub2, &es2);
        // "Because we forced eta-expansion of es1, we know that it is at
        // least as long as es2."  `when (size es1 < size es2) __IMPOSSIBLE__`.
        let n = es2.len();
        if es1.len() < n {
            return Err(TCErr::NotImplemented("checkConfluenceSub: size es1 < size es2 (__IMPOSSIBLE__)"));
        }
        let (es1p, es1r) = (es1[..n].to_vec(), es1[n..].to_vec());
        let plugged = |tc: &mut Tc<'_>, w: TermId| -> TermId {
            let w = hole1.plug(tc, w);
            let es = plug(tc, top_es, &hole0.path, w);
            let t = hdf.apply(tc, &es);
            crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sub1, t)
        };
        let g1 = hdg.apply(tc, &es1);
        let lhs1 = plugged(tc, g1);
        let es2r: Vec<Elim> = es2.iter().chain(es1r.iter()).copied().collect();
        let g2 = hdg.apply(tc, &es2r);
        let lhs2 = plugged(tc, g2);
        let a = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, sub1, rew1.ty);
        let pair = try_unification(tc, lhs1, lhs2, |tc| {
            let ga = def_type(tc, g)?;
            let gpol = crate::conversion::atom::polarity_of(tc, Comparison::CmpEq, g);
            let h0 = hdg.apply(tc, &[]);
            // `onlyReduceTypes $ addContext bvTel $ compareElims gpol [] ga (hdg []) es1' es2`.
            only_reduce_types(tc, |tc| {
                tc.add_context_tele(bv_tel, |tc| {
                    crate::conversion::elims::compare_elims(tc, &gpol, &[], ga, h0, &es1p, &es2)
                })
            })?;
            let r1 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sub1, rew1.rhs);
            let w = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sub2, rew2.rhs);
            let w = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, w, &es1r);
            let r2 = plugged(tc, w);
            Ok((r1, r2))
        })?;
        if let Some((r1, r2)) = pair {
            // `applySubst sub1 $ plug $ hdg es1`.
            let w = hole1.plug(tc, g1);
            let es = plug(tc, top_es, &hole0.path, w);
            let es = subst_elims(tc, sub1, &es);
            check_critical_pair(tc, a, hdf, es, r1, r2)?;
        }
        Ok(())
    })
}

/// Guards shared by both entry points.
fn refuse_unsupported_options(tc: &Tc<'_>, chk: ConfluenceCheck) -> TCM<()> {
    let o = tc.st.pragma_options();
    let _ = chk;
    // `--cubical` is checked as upstream checks it: `IApply` eliminations
    // have no holes (`allHoles`), `forceEtaExpansion` skips them, and
    // `parReduce` leaves them alone; the REWRITE pragma warns
    // `ConfluenceForCubicalNotSupported` (`Rewriting.hs:157`).
    if o.cumulativity {
        return Err(TCErr::NotImplemented(
            "confluence checking under --cumulativity (eConflComputingOverlap, Conversion.hs:1564)",
        ));
    }
    Ok(())
}

/// `checkConfluenceOfRules confChk rews` (`Confluence.hs:115`).
pub fn check_confluence_of_rules(tc: &mut Tc<'_>, chk: ConfluenceCheck, rews: &[GRule]) -> TCM<()> {
    refuse_unsupported_options(tc, chk)?;
    tc.in_top_context(|tc| {
        tc.scoped(
            |e| std::rc::Rc::make_mut(&mut e.cold).abstract_mode = AbstractMode::AbstractMode,
            |tc| {
                // "Global confluence: we need to check the triangle property
                // for each rewrite rule of each head symbol as well as rules
                // that match on them."
                if chk == ConfluenceCheck::GlobalConfluenceCheck {
                    let mut syms: Vec<QNameId> = Vec::new();
                    for rew in rews {
                        syms.push(rew.head);
                        if let Some(d) = tc.st.def_id(rew.head).and_then(|d| tc.st.definition(d)) {
                            syms.extend(d.matchable.iter().copied());
                        }
                    }
                    syms.sort_unstable();
                    syms.dedup();
                    for f in syms {
                        for rew in all_rules_for(tc, f)? {
                            check_triangle(tc, &rew)?;
                        }
                    }
                }
                for (i, rew) in rews.iter().enumerate() {
                    check_rule(tc, rew, &rews[i + 1..])?;
                }
                Ok(())
            },
        )
    })
}

fn check_rule(tc: &mut Tc<'_>, rew: &GRule, rest: &[GRule]) -> TCM<()> {
    if std::env::var_os("RAGDA_CONF_DEBUG").is_some() {
        eprintln!("CONF check_rule {:?} head {}", rew.name.map(|q| tc.st.terms.qname(q).to_string()), tc.st.terms.qname(rew.head));
    }
    let f = rew.head;
    let (fa, hdf) = tc.add_context_tele(&rew.tel, |tc| make_head(tc, f, rew.ty))?;

    // Step 1: other rules that overlap at the top.
    for rew2 in all_rules_for(tc, f)? {
        let skip = same_rule_name(&rew2, rew)
            || rest.iter().any(|r| same_rule_name(&rew2, r))
            || (rew.from_clause && rew2.from_clause);
        if !skip {
            check_top(tc, hdf, rew, &rew2)?;
        }
    }

    // Step 2: rules that overlap with a subpattern of this one.
    let es = nl_elims(tc, &rew.pats)?;
    let holes = tc.add_context_tele(&rew.tel, |tc| { let h = hdf.apply(tc, &[]); all_holes(tc, fa, h, &es) })?;
    for item in &holes {
        match item {
            HoleItem::Hole(h) => {
                let g = h.head.name(tc);
                for rew2 in all_rules_for(tc, g)? {
                    if !rest.iter().any(|r| same_rule_name(&rew2, r)) {
                        check_sub(tc, hdf, rew, &rew2, &es, h)?;
                    }
                }
            }
            HoleItem::Opaque(names) => {
                for &g in names {
                    let rs = all_rules_for(tc, g)?;
                    if rs.iter().any(|r2| !rest.iter().any(|r| same_rule_name(r2, r))) {
                        return Err(TCErr::NotImplemented(
                            "confluence at a subpattern under a binder, in a sort or level, or \
                             after a projection (allHoles with ohBoundVars)",
                        ));
                    }
                }
            }
        }
    }

    // Step 3: rules with a subpattern that overlaps with this one.
    let mut gs: Vec<QNameId> = tc
        .st
        .def_id(f)
        .and_then(|d| tc.st.definition(d))
        .map(|d| d.matchable.iter().copied().collect())
        .unwrap_or_default();
    gs.sort_unstable();
    for g in gs {
        for rew2 in all_rules_for(tc, g)? {
            if rest.iter().any(|r| same_rule_name(&rew2, r)) {
                continue;
            }
            let es2 = nl_elims(tc, &rew2.pats)?;
            let (ga, hdg) = tc.add_context_tele(&rew2.tel, |tc| make_head(tc, g, rew2.ty))?;
            let holes = tc.add_context_tele(&rew2.tel, |tc| { let h = hdg.apply(tc, &[]); all_holes(tc, ga, h, &es2) })?;
            for item in &holes {
                match item {
                    HoleItem::Hole(h) => {
                        if h.head.name(tc) == f {
                            check_sub(tc, hdg, &rew2, rew, &es2, h)?;
                        }
                    }
                    HoleItem::Opaque(names) => {
                        if names.contains(&f) {
                            return Err(TCErr::NotImplemented(
                                "confluence at a subpattern under a binder, in a sort or level, \
                                 or after a projection (allHoles with ohBoundVars)",
                            ));
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// `checkConfluenceOfClauses confChk f` (`Confluence.hs:96`).
///
/// `range` is `getRange (qnameModule f)` of the `f` the caller holds: the
/// range of the rules `clauseQName` names (see [`GRule::range`]).
pub fn check_confluence_of_clauses(
    tc: &mut Tc<'_>,
    chk: ConfluenceCheck,
    f: QNameId,
    range: agda_syntax::position::Range,
) -> TCM<()> {
    raising(tc, |tc| check_confluence_of_clauses_(tc, chk, f, range))
}

fn check_confluence_of_clauses_(
    tc: &mut Tc<'_>,
    chk: ConfluenceCheck,
    f: QNameId,
    range: agda_syntax::position::Range,
) -> TCM<()> {
    let mut rews = clauses_as_rules(tc, f)?;
    for r in &mut rews {
        r.range = range.clone();
    }
    // `noMetasInPats`: the patterns of the clause with metas are dropped,
    // with a (non-error) warning.
    let mut kept = Vec::with_capacity(rews.len());
    for rew in rews {
        let mut ms = Vec::new();
        for p in rew.pats.iter().flat_map(|e| e.pats()) {
            let mut terms = Vec::new();
            collect_pat_terms(p, &mut terms);
            for u in terms {
                crate::meta_vars::all_metas_in(tc, u, &mut ms);
            }
        }
        if ms.is_empty() {
            kept.push(rew);
        } else {
            let fname = tc.st.terms.qname(f).to_string();
            warn(
                tc,
                "ConfluenceCheckingIncompleteBecauseOfMeta",
                format!(
                    "Confluence checking incomplete because the definition of {fname} contains \
                     unsolved metavariables."
                ),
            );
        }
    }
    let mut matchables: Vec<Vec<QNameId>> = Vec::with_capacity(kept.len());
    for rew in &kept {
        let ps = &rew.pats;
        let Some(ms) = crate::rewriting::get_matchables(&tc.st.terms, ps) else {
            return Err(TCErr::NotImplemented(
                "a clause whose matched symbols this build cannot enumerate (getMatchables)",
            ));
        };
        matchables.push(ms);
    }
    // `modifySignature $ setMatchableSymbols f $ concat matchables`.
    for g in matchables.iter().flatten().copied() {
        let Some(d) = tc.st.def_id(g) else { continue };
        let Some(mut set) = tc.st.definition(d).map(|def| def.matchable.clone()) else { continue };
        if set.insert(f) {
            tc.st.patch_defn(d, crate::monad::state::DefnPatch::DefMatchable(set));
        }
    }
    // `forM_ (zip rews matchables) \(rew, ms) -> unlessNullM (filterM hasRules
    // ms) \_ -> checkConfluenceOfRules confChk [rew]`.
    for (rew, ms) in kept.iter().zip(&matchables) {
        if ms.iter().any(|&g| !tc.st.visible_rewrite_rules(g).is_empty()) {
            check_confluence_of_rules(tc, chk, std::slice::from_ref(rew))?;
        }
    }
    Ok(())
}

/// The `PTerm` parts of a pattern.
fn collect_pat_terms(p: &NLPat, out: &mut Vec<TermId>) {
    let mut stack = vec![p];
    while let Some(p) = stack.pop() {
        match p {
            NLPat::Var { .. } => {}
            NLPat::Term(u) => out.push(u.get()),
            NLPat::Lam { body, .. } => stack.push(body),
            NLPat::BoundVar { args, .. } | NLPat::Def { args, .. } => {
                stack.extend(args.iter().flat_map(|e| e.pats()))
            }
            NLPat::Pi { dom, cod, .. } => {
                for t in [dom, cod] {
                    stack.extend(t.sort.level());
                    stack.push(&t.el);
                }
            }
            NLPat::Sort(s) => stack.extend(s.level()),
        }
    }
}


/// `checkConfluenceOfRules` for `REWRITE` rules just added.
pub fn check_confluence_of_new_rules(tc: &mut Tc<'_>, chk: ConfluenceCheck, rs: &[RewriteRule]) -> TCM<()> {
    let mut gs = Vec::with_capacity(rs.len());
    for r in rs {
        gs.push(grule_of(tc, r)?);
    }
    raising(tc, |tc| check_confluence_of_rules(tc, chk, &gs))
}

/// Run a check; if it raised one of the four confluence `errorWarnings`,
/// fail with the first of them.  Upstream keeps going and fails at the end of
/// the module (`errorWarnings` are fatal); failing as soon as the check
/// returns rejects the same modules.
fn raising(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> TCM<()>) -> TCM<()> {
    use crate::monad::base::TypeError;
    let before = tc.st.warning_count() as usize;
    k(tc)?;
    let ws = tc.st.warnings();
    let first = ws[before.min(ws.len())..].iter().find_map(|w| {
        let kind = match w.name {
            "RewriteNonConfluent" => TypeError::RewriteNonConfluent,
            "RewriteMaybeNonConfluent" => TypeError::RewriteMaybeNonConfluent,
            "RewriteAmbiguousRules" => TypeError::RewriteAmbiguousRules,
            "RewriteMissingRule" => TypeError::RewriteMissingRule,
            _ => return None,
        };
        Some((kind, w.range))
    });
    match first {
        // The error is reported where the warning was raised (its
        // `tcWarningRange`).
        Some((kind, range)) if !range.is_none() => tc.scoped(
            |e| std::rc::Rc::make_mut(&mut e.cold).range = range,
            |tc| crate::rules::type_error(tc, kind),
        ),
        Some((kind, _)) => crate::rules::type_error(tc, kind),
        None => Ok(()),
    }
}

/* -------------------------------------------------------------------------- */
/* The global check                                                           */
/* -------------------------------------------------------------------------- */

/// A [`GRule`] as the matcher's [`RewriteRule`]; a copattern clause's `Proj`
/// patterns are matched as `nonLinMatch` does (`NonLinMatch.hs:186`).
fn as_rewrite_rule(tc: &mut Tc<'_>, r: &GRule) -> TCM<RewriteRule> {
    Ok(RewriteRule {
        name: r.name.unwrap_or(r.head),
        tel: r.tel.clone(),
        head: r.head,
        pats: r.pats.clone().into_boxed_slice(),
        rhs: tc.st.terms.promote(r.rhs),
        ty: tc.st.terms.promote_ty(r.ty),
        top: tc.st.tc_name_space,
        range: r.range.clone(),
    })
}

/// `onlyReduceTypes (nonLinMatch (grContext r) (t, hd) (grPats r) es)`,
/// under the probe.
fn match_only_types(tc: &mut Tc<'_>, r: &GRule, t: Type, es: &[Elim]) -> TCM<Option<SubstId>> {
    let rr = as_rewrite_rule(tc, r)?;
    let res = probed(tc, |tc| only_reduce_types(tc, |tc| crate::rewriting::match_rule(tc, &rr, t, es)))?;
    if std::env::var_os("RAGDA_CONF_DEBUG").is_some() {
        let lhs = head_term(tc, r.head, es);
        eprintln!(
            "CONF match {} (clause={}) against {}: {}",
            tc.st.terms.qname(r.head),
            r.from_clause,
            show(tc, lhs),
            res.is_some()
        );
    }
    Ok(res)
}

/// `onlyReduceTypes $ pureEqualTerm a u v`, under the probe.
fn pure_equal_only_types(tc: &mut Tc<'_>, a: Type, u: TermId, v: TermId) -> TCM<bool> {
    use crate::rules::lhs::unify::Pure;
    probed(tc, |tc| {
        only_reduce_types(tc, |tc| {
            Ok(matches!(crate::rules::lhs::unify::pure_block_or_equal_term(tc, a, u, v)?, Pure::Equal))
        })
    })
}

/// `getTypedHead (hd [])` for the heads this port handles.
fn typed_head(tc: &mut Tc<'_>, hd: Head) -> TCM<(QNameId, Type)> {
    match hd {
        Head::Def(f) => Ok((f, def_type(tc, f)?)),
        Head::Con(c, _) => {
            let cname = tc.st.terms.con_head(c).name;
            match crate::rewriting::con_head_type(tc, cname)? {
                Some(t) => Ok((cname, t)),
                None => crate::monad::base::impossible(),
            }
        }
    }
}

/// `checkCriticalPair`'s `GlobalConfluenceCheck` arm (`Confluence.hs:400`),
/// in the critical pair's context.
fn global_critical_pair(
    tc: &mut Tc<'_>,
    a: Type,
    hd: Head,
    es: &[Elim],
    rhs1: TermId,
    rhs2: TermId,
) -> TCM<()> {
    let (f, t) = typed_head(tc, hd)?;
    let rews = all_rules_for(tc, f)?;
    // `sameRHS `or2M` anyM checkEqualLHS rews`, both short-circuiting.
    let mut ok = pure_equal_only_types(tc, a, rhs1, rhs2)?;
    if !ok {
        for r in &rews {
            if check_equal_lhs(tc, r, t, es)? {
                ok = true;
                break;
            }
        }
    }
    if !ok {
        let lhs = hd.apply(tc, es);
        let (l, r1, r2) = (show(tc, lhs), show(tc, rhs1), show(tc, rhs2));
        warn(
            tc,
            "RewriteAmbiguousRules",
            format!(
                "Global confluence check failed: {l} can be rewritten to either {r1} or {r2}. \
                 Possible fix: add a rewrite rule with left-hand side {l} to resolve the ambiguity."
            ),
        );
    }
    Ok(())
}

/// `checkEqualLHS` (`Confluence.hs:403`): `es` is an instance of the
/// left-hand side of `r` by a renaming of distinct variables.
fn check_equal_lhs(tc: &mut Tc<'_>, r: &GRule, t: Type, es: &[Elim]) -> TCM<bool> {
    let Some(sub) = match_only_types(tc, r, t, es)? else {
        return Ok(false);
    };
    let n = r.tel.entries.len() as u32;
    // `us = applySubst sub $ map var $ downFrom n`, `as = applySubst sub $
    // flattenTel delta`: entry `k` (outermost first) is variable `n-1-k`, and
    // its type, raised into the whole of `delta`, is `raise (n-k)`.
    let mut pairs: Vec<(TermId, ArgInfoId, Type)> = Vec::with_capacity(n as usize);
    for (k, e) in r.tel.entries.iter().enumerate() {
        let k = k as u32;
        let u = crate::substitute::lookup(&mut tc.st.terms, Tier::Scratch, sub, n - 1 - k);
        let dom = *tc.st.terms.dom(e.dom);
        let a0 = tc.st.terms.dom(e.dom).as_type();
        let rho = crate::substitute::raise_s(&mut tc.st.terms, n - k);
        let a1 = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, a0);
        let a2 = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, sub, a1);
        pairs.push((u, dom.info, a2));
    }
    // `allDistinctVars`: drop the irrelevant and `Prop` entries, then every
    // remaining instance must be an (eta-expanded) variable, all distinct.
    let mut seen: Vec<u32> = Vec::new();
    for (u, info, a) in pairs {
        if agda_syntax::common::is_irrelevant(tc.st.terms.arg_info(info)) {
            continue;
        }
        let prop = match crate::conversion::sorts::reduce_sort(tc, a.sort)? {
            crate::syntax_internal::Blocked::NotBlocked(_, s) => tc.st.terms.view_sort(s).is_prop(),
            crate::syntax_internal::Blocked::Blocked(..) => false,
        };
        if prop {
            continue;
        }
        match crate::rules::lhs::unify::is_eta_var(tc, u, a)? {
            Some(i) if !seen.contains(&i) => seen.push(i),
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// How many one-step parallel reducts this port enumerates before refusing.
const MAX_PAR_REDUCTS: usize = 4096;
/// How deep [`par_reduce`] may recurse before refusing.
const MAX_PAR_DEPTH: u32 = 64;

fn too_many() -> TCErr {
    TCErr::NotImplemented("more one-step parallel reducts than this build enumerates (parReduce)")
}

/// `sequence` in `ListT`: every combination, the first component varying
/// slowest.
fn product<X: Clone>(alts: &[Vec<X>]) -> TCM<Vec<Vec<X>>> {
    let mut out: Vec<Vec<X>> = vec![Vec::new()];
    for a in alts {
        let mut next = Vec::with_capacity(out.len() * a.len());
        for prefix in &out {
            for x in a {
                let mut p = prefix.clone();
                p.push(x.clone());
                next.push(p);
            }
        }
        if next.len() > MAX_PAR_REDUCTS {
            return Err(too_many());
        }
        out = next;
    }
    Ok(out)
}

/// `parReduce` on a spine.
fn par_reduce_elims(tc: &mut Tc<'_>, es: &[Elim], depth: u32) -> TCM<Vec<Vec<Elim>>> {
    let mut alts: Vec<Vec<Elim>> = Vec::with_capacity(es.len());
    for e in es {
        alts.push(match *e {
            Elim::Apply(i, u) => par_reduce(tc, u, depth)?.into_iter().map(|v| Elim::Apply(i, v)).collect(),
            // `parReduce e@Proj{} = pure e`, `e@IApply{} = pure e`.
            other => vec![other],
        });
    }
    product(&alts)
}

/// `allParallelReductions` / `parReduce` (`Confluence.hs:564-641`) in
/// `ListT`: every one-step parallel reduct, in upstream's order (the first
/// is the eager reduct `ρ(u)`, the last `u` itself).  Recursion bounded by
/// [`MAX_PAR_DEPTH`]; the number of reducts by [`MAX_PAR_REDUCTS`].
fn par_reduce(tc: &mut Tc<'_>, u: TermId, depth: u32) -> TCM<Vec<TermId>> {
    if depth > MAX_PAR_DEPTH {
        return Err(TCErr::NotImplemented("parReduce nested more deeply than this build's bound"));
    }
    let u = tc.st.terms.force(u);
    let es: Vec<Elim> = tc.st.terms.spine(u).to_vec();
    let mut out: Vec<TermId> = Vec::new();
    match tc.st.terms.view(u) {
        Term::Def(f, _) => {
            out.extend(top_level_reductions(tc, Head::Def(f), &es, depth)?);
            for es2 in par_reduce_elims(tc, &es, depth + 1)? {
                out.push(tc.st.terms.def(Tier::Scratch, f, &es2));
            }
        }
        Term::Con(c, ci, _) => {
            out.extend(top_level_reductions(tc, Head::Con(c, ci), &es, depth)?);
            for es2 in par_reduce_elims(tc, &es, depth + 1)? {
                out.push(tc.st.terms.con(Tier::Scratch, c, ci, &es2));
            }
        }
        Term::Var(i, _) => {
            for es2 in par_reduce_elims(tc, &es, depth + 1)? {
                out.push(tc.st.terms.var(Tier::Scratch, i, &es2));
            }
        }
        // `Lam i u -> Lam i <$> parReduce u`, the body under
        // `mapAbstraction __DUMMY_DOM__`.
        Term::Lam(info, b) => {
            for v in par_reduce_abs(tc, b.name, b.kind, b.body, depth + 1)? {
                let kind = match b.kind {
                    crate::syntax_internal::AbsKind::NoAbs => b.kind,
                    _ => crate::substitute::binder_kind(&mut tc.st.terms, v),
                };
                out.push(tc.st.terms.lam(Tier::Scratch, info, Abs { name: b.name, kind, body: v }));
            }
        }
        // `Pi a b -> Pi <$> parReduce a <*> parReduce b`: the domain's type
        // (a `Type'`, so its term), then the codomain under the dummy domain.
        Term::Pi(dom, b) => {
            let d = *tc.st.terms.dom(dom);
            let das = par_reduce(tc, d.value, depth + 1)?;
            let cbs = par_reduce_abs(tc, b.name, b.kind, b.body.term, depth + 1)?;
            for &da in &das {
                let dom2 = tc.st.terms.alloc_dom(Tier::Scratch, Dom { value: da, ..d });
                for &cb in &cbs {
                    let kind = match b.kind {
                        crate::syntax_internal::AbsKind::NoAbs => b.kind,
                        _ => crate::substitute::binder_kind(&mut tc.st.terms, cb),
                    };
                    let cod = Abs { name: b.name, kind, body: Type { sort: b.body.sort, term: cb } };
                    out.push(tc.st.terms.pi(Tier::Scratch, dom2, cod));
                    if out.len() > MAX_PAR_REDUCTS {
                        return Err(too_many());
                    }
                }
            }
        }
        Term::Sort(_) | Term::Lit(_) | Term::Level(_) | Term::DontCare(_) | Term::Dummy(..) => out.push(u),
        Term::MetaV(..) => return Err(TCErr::NotImplemented("parReduce of a metavariable (__IMPOSSIBLE__)")),
    }
    if out.len() > MAX_PAR_REDUCTS {
        return Err(too_many());
    }
    Ok(out)
}

/// `instance ParallelReduce (Abs a)`: `mapAbstraction __DUMMY_DOM__
/// parReduce` (`Confluence.hs:643`); a `NoAbs` body is in the outer context.
fn par_reduce_abs(
    tc: &mut Tc<'_>,
    name: agda_utils::Symbol,
    kind: crate::syntax_internal::AbsKind,
    body: TermId,
    depth: u32,
) -> TCM<Vec<TermId>> {
    if matches!(kind, crate::syntax_internal::AbsKind::NoAbs) {
        return par_reduce(tc, body, depth);
    }
    let ty = crate::conversion::dummy_type(tc).get();
    let info = tc.st.terms.intern_arg_info(agda_syntax::common::ArgInfo::default());
    let dom = tc.st.terms.alloc_dom(
        Tier::Scratch,
        Dom {
            info,
            name: NamedNameId::NONE,
            is_finite: false,
            tactic: None,
            sort: Some(ty.sort),
            value: ty.term,
        },
    );
    tc.add_context(crate::monad::context::CxEntry { name, dom }, |tc| par_reduce(tc, body, depth))
}

/// `topLevelReductions hd es` (`Confluence.hs:585`).
fn top_level_reductions(tc: &mut Tc<'_>, hd: Head, es: &[Elim], depth: u32) -> TCM<Vec<TermId>> {
    let f = hd.name(tc);
    let rules = all_rules_for(tc, f)?;
    if rules.is_empty() {
        return Ok(Vec::new());
    }
    let (_, t) = typed_head(tc, hd)?;
    let mut out = Vec::new();
    for r in &rules {
        // "Don't reduce if underapplied".
        if es.len() < r.pats.len() {
            continue;
        }
        let (es0, es1) = es.split_at(r.pats.len());
        let Some(sub) = match_only_types(tc, r, t, es0)? else { continue };
        let n = r.tel.entries.len() as u32;
        let mut vs_alts: Vec<Vec<TermId>> = Vec::with_capacity(n as usize);
        for i in 0..n {
            let v = crate::substitute::lookup(&mut tc.st.terms, Tier::Scratch, sub, i);
            vs_alts.push(par_reduce(tc, v, depth + 1)?);
        }
        let vs_combos = product(&vs_alts)?;
        let es1_combos = par_reduce_elims(tc, es1, depth + 1)?;
        for vs in &vs_combos {
            let sub2 = crate::substitute::parallel_s(&mut tc.st.terms, vs);
            for es1b in &es1_combos {
                let w = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sub2, r.rhs);
                out.push(crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, w, es1b));
                if out.len() > MAX_PAR_REDUCTS {
                    return Err(too_many());
                }
            }
        }
    }
    Ok(out)
}

/// `checkTrianglePropertyForRule` (`Confluence.hs:430`).
fn check_triangle(tc: &mut Tc<'_>, rew: &GRule) -> TCM<()> {
    tc.add_context_tele(&rew.tel, |tc| {
        let es = nl_elims(tc, &rew.pats)?;
        let u = head_term(tc, rew.head, &es);
        let alts = par_reduce(tc, u, 0)?;
        // "First element in the list is the best reduct ρ(u)"; "if present,
        // last element is always equal to u".
        if alts.len() < 2 {
            return Ok(());
        }
        let rhou = alts[0];
        if std::env::var_os("RAGDA_PROBE_DEBUG").is_some() {
            for &v in &alts {
                tc.st.terms.force_deep(v);
                eprintln!("CONF triangle alt {}", show(tc, v));
            }
        }
        for &v in &alts[1..alts.len() - 1] {
            if !check_parallel_reduction_step(tc, rew.ty, v, rhou)? {
                let (su, sv, sr) = (show(tc, u), show(tc, v), show(tc, rhou));
                warn(
                    tc,
                    "RewriteMissingRule",
                    format!(
                        "Global confluence check failed: {su} unfolds to {sv} which should further \
                         unfold to {sr} but it does not. Possible fix: add a rule to rewrite {sv} to {sr}"
                    ),
                );
            }
        }
        Ok(())
    })
}

/// `checkParallelReductionStep a u w`: some one-step parallel reduct of `u`
/// is `w`.
fn check_parallel_reduction_step(tc: &mut Tc<'_>, a: Type, u: TermId, w: TermId) -> TCM<bool> {
    for v in par_reduce(tc, u, 0)? {
        if pure_equal_only_types(tc, a, v, w)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `sortRulesOfSymbol f` (`Confluence.hs:463`): order `f`'s rules so that a
/// rule comes before every rule whose left-hand side is more general.
pub fn sort_rules_of_symbol(tc: &mut Tc<'_>, f: QNameId) -> TCM<()> {
    let rules: Vec<RewriteRule> = tc.st.rewrite_rules(f).to_vec();
    let own = tc.st.tc_name_space;
    // `getFilteredGlobalRewriteRulesFor False f`: every rule, whatever its
    // module.  Rules of other modules are not reordered here.
    if rules.iter().any(|r| r.top != own) {
        return Err(TCErr::NotImplemented(
            "sortRulesOfSymbol over rules of another module (#7969)",
        ));
    }
    // In a parameterised module the context is not empty, and
    // `moreGeneralLHS` adds `grContext r2` on top of it.  A global rule's
    // `grContext` starts with the whole context it was declared in, so its
    // types and patterns are closed on their own and the outer entries are
    // never referred to: the match is the same as in the empty context.
    let n = rules.len();
    let mut grs = Vec::with_capacity(n);
    for r in &rules {
        grs.push(grule_of(tc, r)?);
    }
    // `ordPairs = deleteLoops $ Set.fromList [(r1, r2) | moreGeneralLHS r2 r1]`.
    let mut ord = vec![vec![false; n]; n];
    for i in 0..n {
        for j in 0..n {
            ord[i][j] = more_general_lhs(tc, &grs[j], &grs[i])?;
        }
    }
    let mut parent = vec![vec![false; n]; n];
    for i in 0..n {
        for j in 0..n {
            parent[i][j] = ord[i][j] && !ord[j][i];
        }
    }
    // `topoSort parent rs`: repeatedly take the first remaining node with no
    // remaining parent (`parents x = [y | parent y x]`).
    let mut remaining: Vec<usize> = (0..n).collect();
    let mut order: Vec<usize> = Vec::with_capacity(n);
    while !remaining.is_empty() {
        let pick = remaining
            .iter()
            .position(|&x| !remaining.iter().any(|&y| parent[y][x]));
        let Some(p) = pick else {
            return Err(TCErr::NotImplemented("sortRulesOfSymbol: a cycle (__IMPOSSIBLE__)"));
        };
        order.push(remaining.remove(p));
    }
    let sorted: Vec<RewriteRule> = order.into_iter().map(|i| rules[i].clone()).collect();
    tc.st.set_rewrite_rules_for(f, sorted.into_boxed_slice());
    Ok(())
}

/// `moreGeneralLHS r1 r2`: `r1`'s left-hand side matches `r2`'s.
fn more_general_lhs(tc: &mut Tc<'_>, r1: &GRule, r2: &GRule) -> TCM<bool> {
    if same_rule_name(r1, r2) || r1.head != r2.head {
        return Ok(false);
    }
    tc.add_context_tele(&r2.tel, |tc| {
        let (t, _) = make_head(tc, r1.head, r2.ty)?;
        let vs = nl_elims(tc, &r2.pats)?;
        Ok(match_only_types(tc, r1, t, &vs)?.is_some())
    })
}
