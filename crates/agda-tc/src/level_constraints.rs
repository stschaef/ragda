//! `Agda.TypeChecking.LevelConstraints`: `simplifyLevelConstraint`, and the
//! `simpl` step of `addConstraintTCM` (`Constraints.hs:96-118`) that uses it.
//!
//! When a level inequality is added and the *reverse* inequality is already
//! parked, the pair is an equality.  `addConstraint` then solves the equality
//! at once instead of parking a second half:
//!
//! ```haskell
//! caseMaybeM (simpl c) {-no-} (addConstraint' unblock c) $ {-yes-} \ cs -> do
//!     mapM_ solveConstraint_ cs
//! ```
//!
//! The inequalities come from both `LevelCmp CmpLeq a b` and from the
//! special equality shapes `a = a ⊔ b ⊔ c` (`b ≤ a`, `c ≤ a`).  That second
//! shape is what `Cubical.Foundations.Equiv`'s generalised signatures produce:
//! `_let i = bs.iter().position(|let i = as_.iter().position(|x| single_eq(t, x, &b1))?;| single_eq(t, x, &a1))?; = _x ⊔ _y` (`_y ≤ _x`) next to `_y = _x ⊔ _y` (`_x ≤ _y`).  Without
//! this step both stay parked, the two metas are generalised separately, and
//! the signature fails `NotLeqSort` (`compEquivIdEquiv`).
//!
//! # Contexts
//!
//! The constraints need not live in the same context; `matchLeq` renames the
//! other inequality's free variables onto this one's, in order of first
//! occurrence, as upstream does.

use crate::conversion::levels::{LevelView, Single};
use crate::monad::base::{Comparison, Tc, TCM};
use crate::monad::state::Constraint;
use crate::syntax_internal::{PlusLevel, Term, TermId, Tier};

/// `a :=< b`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Leq(Single, Single);

/// `==` on single levels, upstream's `Eq SingleLevel`: the offsets, and the
/// atoms under `Eq Term` ([`crate::syntax_internal::ord::compare_term`]),
/// not by handle.  Equal handles are equal terms, but not every pair of
/// equal terms has one handle (a scratch atom, or one read from another
/// tier), and a missed equality here changes which constraints simplify.
fn single_eq(t: &crate::syntax_internal::Terms, x: &Single, y: &Single) -> bool {
    match (x, y) {
        (Single::Closed(m), Single::Closed(n)) => m == n,
        (Single::Plus(p), Single::Plus(q)) => {
            p.n == q.n && crate::syntax_internal::ord::compare_term(t, p.atom, q.atom) == std::cmp::Ordering::Equal
        }
        _ => false,
    }
}

fn leq_eq(t: &crate::syntax_internal::Terms, a: &Leq, b: &Leq) -> bool {
    single_eq(t, &a.0, &b.0) && single_eq(t, &a.1, &b.1)
}

/// A level-comparison constraint's two sides, instantiated, with every atom
/// promoted.
fn sides(tc: &mut Tc<'_>, lhs: TermId, rhs: TermId, reduce: bool) -> TCM<(LevelView, LevelView)> {
    let a = side(tc, lhs, reduce)?;
    let b = side(tc, rhs, reduce)?;
    Ok((a, b))
}

fn side(tc: &mut Tc<'_>, t: TermId, reduce: bool) -> TCM<LevelView> {
    let t = crate::meta_vars::instantiate_full::instantiate_full(tc, t)?;
    let v = if reduce {
        crate::conversion::levels::level_view(tc, t)?
    } else {
        match tc.st.terms.view(t) {
            Term::Level(l) => crate::conversion::levels::view(&tc.st.terms, l),
            _ => crate::conversion::levels::atomic(t),
        }
    };
    let plus: Vec<PlusLevel> = v
        .plus
        .iter()
        .map(|p| PlusLevel {
            n: p.n,
            atom: tc.st.terms.promote(p.atom).get(),
        })
        .collect();
    Ok(crate::conversion::levels::level_max_view(
        &mut tc.st.terms,
        Tier::Scratch,
        v.constant,
        &plus,
    ))
}

/// `singleLevelView`.
fn single(v: &LevelView) -> Option<Single> {
    match v.max_view().as_slice() {
        [s] => Some(*s),
        _ => None,
    }
}

/// `inequalities`.
fn inequalities(t: &crate::syntax_internal::Terms, cmp: Comparison, a: &LevelView, b: &LevelView) -> Option<Vec<Leq>> {
    match cmp {
        // `inequalities (LevelCmp CmpLeq a b) | Just b' <- singleLevelView b`.
        Comparison::CmpLeq => {
            let b1 = single(b)?;
            Some(a.max_view().into_iter().map(|x| Leq(x, b1)).collect())
        }
        // The first matching `CmpEq` clause is final: a single `a` that does
        // not occur in `b` is `Nothing`, not a fall-through to the `b` clause.
        Comparison::CmpEq => {
            if let Some(a1) = single(a) {
                let bs = b.max_view();
                let i = bs.iter().position(|x| single_eq(t, x, &a1))?;
                Some(
                    bs.iter()
                        .enumerate()
                        .filter(|(j, _)| *j != i)
                        .map(|(_, x)| Leq(*x, a1))
                        .collect(),
                )
            } else if let Some(b1) = single(b) {
                let as_ = a.max_view();
                let i = as_.iter().position(|x| single_eq(t, x, &b1))?;
                Some(
                    as_.iter()
                        .enumerate()
                        .filter(|(j, _)| *j != i)
                        .map(|(_, x)| Leq(*x, b1))
                        .collect(),
                )
            } else {
                None
            }
        }
    }
}

/// `nubOn id . freeVarList $ (a, b)`: in order of first occurrence.
fn free_list(tc: &mut Tc<'_>, l: Leq) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    for s in [l.0, l.1] {
        if let Some(t) = s.atom() {
            for x in crate::free::free_var_list(&mut tc.st.terms, &t) {
                if !out.contains(&x) {
                    out.push(x);
                }
            }
        }
    }
    out
}

/// `matchLeq (a :=< b) (c :=< d)`: is `c :=< d`, renamed, `a :=< b`?
fn match_leq(tc: &mut Tc<'_>, ab: Leq, cd: Leq) -> bool {
    let xs = free_list(tc, ab);
    let ys = free_list(tc, cd);
    if xs.len() != ys.len() {
        return false;
    }
    // `rho = mkSub $ List.sort $ zip' ys xs`: `var y ↦ var x`; any other
    // variable below the largest `y` is `impossible`, and none occurs.
    let mut pairs: Vec<(u32, u32)> = ys.iter().copied().zip(xs.iter().copied()).collect();
    pairs.sort_unstable();
    let max_y = pairs.last().map_or(0, |p| p.0);
    let hole = tc
        .st
        .terms
        .dummy(Tier::Scratch, agda_utils::intern("matchLeq:impossible"), &[]);
    let mut rho = crate::substitute::id_s();
    if !pairs.is_empty() {
        for y in (0..=max_y).rev() {
            let t = match pairs.iter().find(|p| p.0 == y) {
                Some(&(_, x)) => tc.st.terms.var(Tier::Scratch, x, &[]),
                None => hole,
            };
            rho = crate::substitute::cons_s(&mut tc.st.terms, t, rho);
        }
    }
    let ren = |tc: &mut Tc<'_>, s: Single| -> Single {
        match s {
            Single::Closed(n) => Single::Closed(n),
            Single::Plus(p) => {
                let t = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, p.atom);
                Single::Plus(PlusLevel {
                    n: p.n,
                    atom: tc.st.terms.promote(t).get(),
                })
            }
        }
    };
    let c = ren(tc, cd.0);
    let d = ren(tc, cd.1);
    leq_eq(&tc.st.terms, &ab, &Leq(c, d))
}

/// `addConstraintTCM`'s `simpl` and `simplifyLevelConstraint c others`.
///
/// `Some(cs)`: the constraint is equivalent to `cs`, which the caller solves
/// in its place (`mapM_ solveConstraint_ cs`).  `None`: park it as usual.
pub fn simplify(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    lhs: TermId,
    rhs: TermId,
) -> TCM<Option<Vec<(Comparison, LevelView, LevelView)>>> {
    // `c <- reduce =<< instantiateFull c`.
    let (a, b) = sides(tc, lhs, rhs, true)?;
    let Some(cs) = inequalities(&tc.st.terms, cmp, &a, &b) else {
        return Ok(None);
    };
    // `lvlcs <- instantiateFull =<< … getAllConstraints`, level ones only.
    let ids: Vec<crate::monad::state::ConstraintId> = tc.st.live_constraints().collect();
    let mut leqs: Vec<Leq> = Vec::new();
    for id in ids {
        let (ocmp, ol, or) = match &tc.st.constraint(id).constraint.value {
            Constraint::LevelCmp { cmp, lhs, rhs } => (*cmp, lhs.get(), rhs.get()),
            _ => continue,
        };
        let (oa, ob) = sides(tc, ol, or, false)?;
        if let Some(ls) = inequalities(&tc.st.terms, ocmp, &oa, &ob) {
            leqs.extend(ls);
        }
    }
    if leqs.is_empty() {
        return Ok(None);
    }
    let mut dirty = false;
    let mut out = Vec::with_capacity(cs.len());
    for Leq(x, y) in cs {
        let mut rev = false;
        for &l in &leqs {
            if match_leq(tc, Leq(y, x), l) {
                rev = true;
                break;
            }
        }
        dirty |= rev;
        let cmp = if rev { Comparison::CmpEq } else { Comparison::CmpLeq };
        out.push((cmp, x.un_single(), y.un_single()));
    }
    if dirty && std::env::var_os("RAGDA_LEVEL_DEBUG").is_some() {
        let show = |tc: &mut Tc<'_>, v: &LevelView| {
            let l = crate::conversion::levels::alloc(&mut tc.st.terms, Tier::Scratch, v);
            let t = tc.st.terms.level_term(Tier::Scratch, l);
            agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, t))
        };
        let (sa, sb) = (show(tc, &a), show(tc, &b));
        eprintln!("LEVELSIMPL {cmp:?} {sa} vs {sb} (ctx {}) =>", tc.env.context.len());
        for (c, x, y) in &out {
            let (sx, sy) = (show(tc, x), show(tc, y));
            eprintln!("   {c:?} {sx} {sy}");
        }
    }
    Ok(dirty.then_some(out))
}
