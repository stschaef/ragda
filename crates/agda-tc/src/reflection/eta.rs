//! `Agda.TypeChecking.EtaContract`: eta-short forms, without reducing.
//!
//! ```haskell
//! etaContract :: (HasConstInfo m, TermLike a) => a -> m a
//! etaContract = traverseTermM etaOnce
//! ```
//!
//! `traverseTermM` is a **bottom-up** rewrite: every subterm (spine
//! arguments, `Pi` domains and codomains, the atoms of a `Level`, the body of a
//! `DontCare`) is contracted first, then `etaOnce` runs on the rebuilt node.
//! [`eta_contract`] is that traversal, carrying a depth budget.
//!
//! # Sorts
//!
//! `TermLike Sort` traverses the levels and terms inside a sort.  Only the
//! `Univ` case is descended into here — it is the only sort shape whose
//! components can contain a lambda in a well-typed `quoteTerm` argument; for
//! the rest the node is returned unchanged, which is what `traverseTermM`
//! does for every sort without subterms.  A `PiSort`/`FunSort`/`UnivSort`/
//! `MetaS`/`DefS` *with* subterms is quoted as `unknown` by `quoteSort`
//! anyway, so leaving its insides uncontracted cannot change the reflected
//! result.

use crate::monad::base::{Tc, TCM};
use crate::monad::state::Defn;
use crate::syntax_internal::{Abs, AbsKind, Elim, PlusLevel, Sort, Term, TermId, Tier, Type};
use agda_syntax::common::{self, Relevance};

/// `etaContract`.
pub fn eta_contract(tc: &mut Tc<'_>, t: TermId) -> TCM<TermId> {
    go(tc, t, 0)
}

/// `etaContract` at a `Type`: `TermLike (Type'' a b)` traverses the term only,
/// not the sort (`Syntax/Internal/Generic.hs:120-122`).
pub fn eta_contract_ty(tc: &mut Tc<'_>, t: Type) -> TCM<Type> {
    Ok(Type { sort: t.sort, term: go(tc, t.term, 0)? })
}

fn go_ty(tc: &mut Tc<'_>, t: Type, d: u32) -> TCM<Type> {
    Ok(Type {
        sort: go_sort(tc, t.sort, d)?,
        term: go(tc, t.term, d)?,
    })
}

fn go_sort(
    tc: &mut Tc<'_>,
    s: crate::syntax_internal::SortId,
    d: u32,
) -> TCM<crate::syntax_internal::SortId> {
    super::depth_check(tc, d, "etaContract")?;
    Ok(match tc.st.terms.view_sort(s) {
        Sort::Univ(u, l) => {
            let l = go_level(tc, l, d + 1)?;
            tc.st.terms.univ_sort(Tier::Scratch, u, l)
        }
        _ => s,
    })
}

fn go_level(
    tc: &mut Tc<'_>,
    l: crate::syntax_internal::LevelId,
    d: u32,
) -> TCM<crate::syntax_internal::LevelId> {
    let lv = tc.st.terms.level(l);
    let ps: Vec<PlusLevel> = tc.st.terms.level_plus(l).to_vec();
    let mut out = Vec::with_capacity(ps.len());
    for p in ps {
        out.push(PlusLevel {
            n: p.n,
            atom: go(tc, p.atom, d + 1)?,
        });
    }
    Ok(tc.st.terms.max_level(Tier::Scratch, lv.constant, &out))
}

fn go_spine(tc: &mut Tc<'_>, t: TermId, d: u32) -> TCM<Vec<Elim>> {
    let es: Vec<Elim> = tc.st.terms.spine(t).to_vec();
    let mut out = Vec::with_capacity(es.len());
    for e in es {
        out.push(match e {
            Elim::Apply(i, u) => Elim::Apply(i, go(tc, u, d + 1)?),
            Elim::Proj(o, f) => Elim::Proj(o, f),
            Elim::IApply(x, y, r) => Elim::IApply(
                go(tc, x, d + 1)?,
                go(tc, y, d + 1)?,
                go(tc, r, d + 1)?,
            ),
        });
    }
    Ok(out)
}

fn go(tc: &mut Tc<'_>, t: TermId, d: u32) -> TCM<TermId> {
    super::depth_check(tc, d, "etaContract")?;
    let rebuilt = match tc.st.terms.view(t) {
        Term::Var(i, _) => {
            let es = go_spine(tc, t, d)?;
            tc.st.terms.var(Tier::Scratch, i, &es)
        }
        Term::Def(f, _) => {
            let es = go_spine(tc, t, d)?;
            tc.st.terms.def(Tier::Scratch, f, &es)
        }
        Term::Con(c, ci, _) => {
            let es = go_spine(tc, t, d)?;
            tc.st.terms.con(Tier::Scratch, c, ci, &es)
        }
        Term::MetaV(m, _) => {
            let es = go_spine(tc, t, d)?;
            tc.st.terms.meta_v(Tier::Scratch, m, &es)
        }
        Term::Lam(info, b) => {
            let body = go(tc, b.body, d + 1)?;
            tc.st.terms.lam(Tier::Scratch, info, Abs { body, ..b })
        }
        Term::Pi(dom, cod) => {
            let dm = *tc.st.terms.dom(dom);
            let value = go(tc, dm.value, d + 1)?;
            let sort = match dm.sort {
                Some(s) => Some(go_sort(tc, s, d + 1)?),
                None => None,
            };
            let dom = tc.st.terms.alloc_dom(
                Tier::Scratch,
                crate::syntax_internal::Dom { value, sort, ..dm },
            );
            let body = go_ty(tc, cod.body, d + 1)?;
            tc.st.terms.pi(Tier::Scratch, dom, Abs { body, ..cod })
        }
        Term::Sort(s) => {
            let s = go_sort(tc, s, d + 1)?;
            tc.st.terms.sort_term(Tier::Scratch, s)
        }
        Term::Level(l) => {
            let l = go_level(tc, l, d + 1)?;
            tc.st.terms.level_term(Tier::Scratch, l)
        }
        Term::DontCare(u) => {
            let u = go(tc, u, d + 1)?;
            tc.st.terms.dont_care(Tier::Scratch, u)
        }
        Term::Lit(_) | Term::Dummy(..) => t,
    };
    eta_once(tc, rebuilt)
}

/// `etaOnce`.
pub(crate) fn eta_once(tc: &mut Tc<'_>, v: TermId) -> TCM<TermId> {
    match tc.st.terms.view(v) {
        // `Lam i (Abs x b) -> etaLam i x b  -- NoAbs can't be eta'd`
        Term::Lam(info, b) if b.kind == AbsKind::Abs => eta_lam(tc, v, info, b.body),
        // `Con c ci es -> etaCon c ci es etaContractRecord`
        Term::Con(c, ci, _) => eta_con(tc, v, c, ci),
        _ => Ok(v),
    }
}

/// `binAppView`, returning `(u, info, arg)` for `App u (Arg info arg)`.
fn bin_app_view(
    tc: &mut Tc<'_>,
    b: TermId,
) -> Option<(TermId, crate::syntax_internal::ArgInfoId, TermId)> {
    let node = tc.st.terms.view(b);
    // Andreas, 2013-09-17: do not eta-contract when body is a (record)
    // constructor.  Only data constructors take the `appE` path.
    let ok = match node {
        Term::Var(..) | Term::Def(..) => true,
        Term::Con(c, _, _) => matches!(tc.st.terms.con_head(c).data_record, agda_syntax::common::DataOrRecord::IsData),
        _ => false,
    };
    if !ok {
        return None;
    }
    let es: Vec<Elim> = tc.st.terms.spine(b).to_vec();
    let (last, init) = es.split_last()?;
    let Elim::Apply(info, arg) = *last else {
        return None;
    };
    let head = match node {
        Term::Var(i, _) => tc.st.terms.var(Tier::Scratch, i, init),
        Term::Def(f, _) => tc.st.terms.def(Tier::Scratch, f, init),
        Term::Con(c, ci, _) => tc.st.terms.con(Tier::Scratch, c, ci, init),
        _ => return None,
    };
    Some((head, info, arg))
}

/// `etaLam`.
fn eta_lam(
    tc: &mut Tc<'_>,
    fallback: TermId,
    i: crate::syntax_internal::ArgInfoId,
    b: TermId,
) -> TCM<TermId> {
    let Some((u, info, v)) = bin_app_view(tc, b) else {
        return Ok(fallback);
    };
    let ai = tc.st.terms.arg_info(i).clone();
    let bi = tc.st.terms.arg_info(info).clone();
    // `isVar0 tyty v && sameHiding i info && sameModality i info && not (freeIn 0 u)`.
    // `tyty` only matters to a commented-out clause upstream.
    if is_var0(tc, v)
        && common::same_hiding(&ai, &bi)
        && agda_syntax::common::same_modality(&ai, &bi)
        && !crate::free::free_in(&mut tc.st.terms, 0, &u)
    {
        // `strengthen impossible u`.
        let rho = crate::substitute::strengthen_s(&mut tc.st.terms, 1, crate::substitute::id_s());
        Ok(crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, u))
    } else {
        Ok(fallback)
    }
}

/// `isVar0`: `Var 0 []`, or a level `Max 0 [Plus 0 l]` with `isVar0 l`.
fn is_var0(tc: &mut Tc<'_>, mut v: TermId) -> bool {
    loop {
        match tc.st.terms.view(v) {
            Term::Var(0, _) => return tc.st.terms.spine(v).is_empty(),
            Term::Level(l) => {
                let lv = tc.st.terms.level(l);
                let ps = tc.st.terms.level_plus(l);
                if lv.constant == 0 && ps.len() == 1 && ps[0].n == 0 {
                    v = ps[0].atom;
                } else {
                    return false;
                }
            }
            _ => return false,
        }
    }
}

/// `etaCon c ci es etaContractRecord`.
fn eta_con(
    tc: &mut Tc<'_>,
    v: TermId,
    c: crate::syntax_internal::ConHeadId,
    ci: crate::syntax_internal::ConInfo,
) -> TCM<TermId> {
    let cname = tc.st.terms.con_head(c).name;
    // `getConstructorData (conName c)`, ignoring abstract mode.
    let r = match tc
        .st
        .def_id(cname)
        .and_then(|d| tc.st.definition(d))
        .map(|d| &d.the_def)
    {
        Some(Defn::Constructor(cd)) => cd.data_name,
        _ => return Ok(v),
    };
    if !crate::conversion::is_eta_record(tc, r) {
        return Ok(v);
    }
    let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
    let mut args = Vec::with_capacity(es.len());
    for e in &es {
        match *e {
            Elim::Apply(i, a) => args.push((i, a)),
            // `let Just args = allApplyElims es`: a record constructor's spine
            // is all `Apply`.
            _ => return Ok(v),
        }
    }
    eta_contract_record(tc, v, r, c, ci, &args)
}

/// `etaContractRecord` (`TypeChecking/Records.hs:794`).
fn eta_contract_record(
    tc: &mut Tc<'_>,
    fallback: TermId,
    r: crate::syntax_internal::QNameId,
    _c: crate::syntax_internal::ConHeadId,
    _ci: crate::syntax_internal::ConInfo,
    args: &[(crate::syntax_internal::ArgInfoId, TermId)],
) -> TCM<TermId> {
    // `if all (not . usableModality) args then fallBack`.
    if args
        .iter()
        .all(|(i, _)| !agda_syntax::common::usable_modality(tc.st.terms.arg_info(*i)))
    {
        return Ok(fallback);
    }
    let fields: Vec<crate::syntax_internal::QNameId> = match tc
        .st
        .def_id(r)
        .and_then(|d| tc.st.definition(d))
        .map(|d| &d.the_def)
    {
        Some(Defn::Record(rd)) => rd.fields.iter().map(|f| f.thing).collect(),
        _ => return crate::monad::base::impossible(),
    };
    if args.len() != fields.len() {
        return Ok(fallback);
    }
    // `zipWithM check args xs`, then `catMaybe'`, then "all equal".
    let mut found: Vec<TermId> = Vec::new();
    for ((i, a), f) in args.iter().zip(fields.iter()) {
        if matches!(tc.st.terms.arg_info(*i).modality.relevance, Relevance::Irrelevant(_)) {
            // `(Irrelevant{}, _) -> Just Nothing`.
            continue;
        }
        // `hasElims`: `Var`, `Def` or `MetaV` with a last `Proj _ f`.
        let node = tc.st.terms.view(*a);
        if !matches!(node, Term::Var(..) | Term::Def(..) | Term::MetaV(..)) {
            return Ok(fallback);
        }
        let es: Vec<Elim> = tc.st.terms.spine(*a).to_vec();
        let Some((Elim::Proj(_, g), init)) = es.split_last().map(|(l, i)| (*l, i)) else {
            return Ok(fallback);
        };
        if g != *f {
            return Ok(fallback);
        }
        let h = match node {
            Term::Var(x, _) => tc.st.terms.var(Tier::Scratch, x, init),
            Term::Def(q, _) => tc.st.terms.def(Tier::Scratch, q, init),
            Term::MetaV(m, _) => tc.st.terms.meta_v(Tier::Scratch, m, init),
            _ => return crate::monad::base::impossible(),
        };
        found.push(h);
    }
    let Some((&first, rest)) = found.split_first() else {
        // `_ -> fallBack -- just irrelevant terms`.
        return Ok(fallback);
    };
    // `all (a ==) as`: upstream's syntactic `Eq Term`
    // (`conversion::same_term_upto_spelling`).
    for &x in rest {
        if !crate::conversion::same_term_upto_spelling(tc, first, x) {
            return Ok(fallback);
        }
    }
    Ok(first)
}
