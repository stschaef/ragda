//! Sized types: `TypeChecking/Monad/SizedTypes.hs` (builtins, `isSizeType`,
//! the size views) and `TypeChecking/SizedTypes.hs` (`checkSizeLtSat`,
//! `compareSizes`, `trySizeUniv`, the size-constraint tests).  The solver is
//! [`solve`] (`SizedTypes/Solve.hs`), over [`syntax`] (`SizedTypes/Syntax.hs`)
//! and [`warshall`] (`SizedTypes/WarshallSolver.hs`).
//!
//! Everything here is guarded the way upstream guards it: `isSizeTypeTest`
//! answers `Nothing` unless `--sized-types` is on, so with the option off no
//! type is a size type and none of the size paths below are reachable.
//!
//! Recursion: the views walk `↑` and `⊔ˢ` chains, which are user-sized, so
//! [`deep_size_view`] and [`size_max_view`] are iterative (an explicit
//! successor count, and an explicit stack of pending `max` operands).

use crate::conversion::{opts, CompareAs};
use crate::monad::base::{pattern_violation, Comparison, Tc, TCM};
use crate::syntax_internal::{Blocker, Elim, QNameId, Sort, Term, TermId, Tier, Type};
use agda_syntax::builtin::BuiltinId;
use agda_syntax::common::{MetaId, ProjOrigin};

pub mod solve;
pub mod syntax;
pub mod warshall;

/* -------------------------------------------------------------------------- */
/* Builtins (Monad/SizedTypes.hs:34-70)                                       */
/* -------------------------------------------------------------------------- */

/// `sizedTypesOption`, conjoined with the dialect (see `conversion::opts`).
#[must_use]
pub fn sized_types_option(tc: &Tc<'_>) -> bool {
    opts(tc).sized_types
}

/// `requireOptionSizedTypes reason` (`Monad/SizedTypes.hs:40`).
pub fn require_option_sized_types(tc: &mut Tc<'_>, reason: &str) -> TCM<()> {
    if sized_types_option(tc) {
        return Ok(());
    }
    crate::rules::generic_error(
        tc,
        format!("NeedOptionSizedTypes: Option --sized-types needed {reason}"),
    )
}

/// `getBuiltinSize`.
#[must_use]
pub fn get_builtin_size(tc: &Tc<'_>) -> (Option<QNameId>, Option<QNameId>) {
    (
        crate::monad::builtin::get_builtin_name(tc, BuiltinId::BuiltinSize),
        crate::monad::builtin::get_builtin_name(tc, BuiltinId::BuiltinSizeLt),
    )
}

/// `haveSizeLt`.
#[must_use]
pub fn have_size_lt(tc: &Tc<'_>) -> bool {
    crate::monad::builtin::get_builtin_name(tc, BuiltinId::BuiltinSizeLt).is_some()
}

/// `sizeBuiltins` (`Syntax/Builtin.hs:508`).
#[must_use]
pub fn is_size_builtin(b: BuiltinId) -> bool {
    matches!(
        b,
        BuiltinId::BuiltinSizeUniv
            | BuiltinId::BuiltinSize
            | BuiltinId::BuiltinSizeLt
            | BuiltinId::BuiltinSizeSuc
            | BuiltinId::BuiltinSizeInf
            | BuiltinId::BuiltinSizeMax
    )
}

/// `builtinSizeHook s q t` (`Monad/SizedTypes.hs:55`): polarity and
/// occurrence information for `SIZELT`, `SIZESUC` (one covariant, strictly
/// positive argument) and `SIZEMAX` (two).
pub fn builtin_size_hook(tc: &mut Tc<'_>, b: BuiltinId, q: QNameId) {
    use crate::positivity::occurrence::Occurrence;
    use crate::monad::state::Polarity;
    let n = match b {
        BuiltinId::BuiltinSizeLt | BuiltinId::BuiltinSizeSuc => 1,
        BuiltinId::BuiltinSizeMax => 2,
        _ => return,
    };
    let Some(d) = tc.st.def_id(q) else { return };
    use crate::monad::state::DefnPatch;
    tc.st
        .patch_defn(d, DefnPatch::DefPolarity(vec![Polarity::Covariant; n].into_boxed_slice()));
    tc.st
        .patch_defn(d, DefnPatch::DefArgOccurrences(vec![Occurrence::StrictPos; n]));
}

/* -------------------------------------------------------------------------- */
/* Testing for type `Size` (Monad/SizedTypes.hs:72-121)                        */
/* -------------------------------------------------------------------------- */

/// `BoundedSize`: is size variable `i` bounded by another size?
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BoundedSize {
    /// `BoundedLt t`: yes, `i : Size< t`.
    BoundedLt(TermId),
    /// `BoundedNo`.
    BoundedNo,
}

/// The test `isSizeTypeTest` returns, as data: `None` with the option off.
#[derive(Clone, Copy, Debug)]
pub struct SizeTypeTest {
    size: Option<QNameId>,
    sizelt: Option<QNameId>,
}

impl SizeTypeTest {
    /// `testType`.  The argument should be reduced (and forced).
    pub fn test(&self, terms: &mut crate::syntax_internal::Terms, v: TermId) -> Option<BoundedSize> {
        let v = terms.force(v);
        match terms.view(v) {
            Term::Def(d, _) => {
                let es = terms.spine(v);
                if es.is_empty() && Some(d) == self.size {
                    return Some(BoundedSize::BoundedNo);
                }
                if es.len() == 1 && Some(d) == self.sizelt {
                    if let Elim::Apply(_, u) = es[0] {
                        return Some(BoundedSize::BoundedLt(u));
                    }
                }
                None
            }
            _ => None,
        }
    }
}

/// `isSizeTypeTest` (`Monad/SizedTypes.hs:104`).
#[must_use]
pub fn is_size_type_test(tc: &Tc<'_>) -> Option<SizeTypeTest> {
    if !sized_types_option(tc) {
        return None;
    }
    let (size, sizelt) = get_builtin_size(tc);
    Some(SizeTypeTest { size, sizelt })
}

/// `isSizeType` on a term (`instance IsSizeType Term`).  The argument
/// should be reduced.
pub fn is_size_type_term(tc: &mut Tc<'_>, v: TermId) -> Option<BoundedSize> {
    let t = is_size_type_test(tc)?;
    t.test(&mut tc.st.terms, v)
}

/// `isSizeType` on a type (`instance IsSizeType (Type' a)`).
pub fn is_size_type(tc: &mut Tc<'_>, a: Type) -> Option<BoundedSize> {
    is_size_type_term(tc, a.term)
}

/// `reduce a >>= isSizeType`, the shape nearly every caller wants.
pub fn is_size_type_reduced(tc: &mut Tc<'_>, a: Type) -> TCM<Option<BoundedSize>> {
    if !sized_types_option(tc) {
        return Ok(None);
    }
    let t = crate::reduce::reduce(tc, a.term)?;
    Ok(is_size_type_term(tc, t))
}

/// `isSizeType` on a `CompareAs` (`instance IsSizeType CompareAs`).
pub fn is_size_type_as(tc: &mut Tc<'_>, a: CompareAs) -> Option<BoundedSize> {
    match a {
        CompareAs::AsTermsOf(t) => is_size_type(tc, t),
        CompareAs::AsSizes => Some(BoundedSize::BoundedNo),
        CompareAs::AsTypes => None,
    }
}

/// `isSizeNameTest`.
#[must_use]
pub fn is_size_name_test(tc: &Tc<'_>) -> Option<(Option<QNameId>, Option<QNameId>)> {
    if !sized_types_option(tc) {
        return None;
    }
    Some(get_builtin_size(tc))
}

/// `isSizeNameTest <*> pure q`.
#[must_use]
pub fn is_size_name(tc: &Tc<'_>, q: QNameId) -> bool {
    match is_size_name_test(tc) {
        Some((a, b)) => Some(q) == a || Some(q) == b,
        None => false,
    }
}

/* -------------------------------------------------------------------------- */
/* Constructors (Monad/SizedTypes.hs:123-171)                                 */
/* -------------------------------------------------------------------------- */

/// `sizeSort = mkType 0`.
pub fn size_sort(tc: &mut Tc<'_>) -> crate::syntax_internal::SortId {
    let l0 = tc.st.terms.closed_level(Tier::Scratch, 0);
    tc.st.terms.univ_sort(Tier::Scratch, crate::syntax_internal::Univ::UType, l0)
}

/// `sizeType`: `El sizeSort (Def size [])`.  `__IMPOSSIBLE__` upstream when
/// `SIZE` is unbound; an internal error here.
pub fn size_type(tc: &mut Tc<'_>) -> TCM<Type> {
    let Some(t) = crate::monad::builtin::get_builtin(tc, BuiltinId::BuiltinSize) else {
        return crate::monad::base::impossible();
    };
    let sort = size_sort(tc);
    Ok(Type { sort, term: t })
}

/// `sizeSucName`.
#[must_use]
pub fn size_suc_name(tc: &mut Tc<'_>) -> Option<QNameId> {
    if !sized_types_option(tc) {
        return None;
    }
    let t = crate::monad::builtin::get_builtin(tc, BuiltinId::BuiltinSizeSuc)?;
    let t = tc.st.terms.force(t);
    match tc.st.terms.view(t) {
        Term::Def(x, _) if tc.st.terms.spine(t).is_empty() => Some(x),
        _ => None,
    }
}

fn default_info(tc: &mut Tc<'_>) -> crate::syntax_internal::ArgInfoId {
    tc.st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info())
}

/// `sizeSuc_ suc v = Def suc [Apply $ defaultArg v]`.
pub fn size_suc_(tc: &mut Tc<'_>, suc: QNameId, v: TermId) -> TermId {
    let info = default_info(tc);
    tc.st.terms.def(Tier::Scratch, suc, &[Elim::Apply(info, v)])
}

/// `sizeSuc n v`.
pub fn size_suc(tc: &mut Tc<'_>, n: u32, v: TermId) -> TCM<TermId> {
    if n == 0 {
        return Ok(v);
    }
    let Some(suc) = crate::monad::builtin::get_builtin_name(tc, BuiltinId::BuiltinSizeSuc) else {
        return crate::monad::base::impossible();
    };
    let mut v = v;
    for _ in 0..n {
        v = size_suc_(tc, suc, v);
    }
    Ok(v)
}

/// `sizeMax vs`: a right-nested binary maximum.
pub fn size_max(tc: &mut Tc<'_>, vs: &[TermId]) -> TCM<TermId> {
    match vs {
        [] => crate::monad::base::impossible(),
        [v] => Ok(*v),
        _ => {
            let max = crate::monad::builtin::get_builtin_name_(tc, BuiltinId::BuiltinSizeMax)?;
            let info = default_info(tc);
            // `foldr1 (\ u v -> Def max [u, v]) vs`, from the right.
            let mut acc = *vs.last().unwrap_or(&vs[0]);
            for &u in vs[..vs.len() - 1].iter().rev() {
                acc = tc
                    .st
                    .terms
                    .def(Tier::Scratch, max, &[Elim::Apply(info, u), Elim::Apply(info, acc)]);
            }
            Ok(acc)
        }
    }
}

/// `primSizeInf`.
pub fn prim_size_inf(tc: &mut Tc<'_>) -> TCM<TermId> {
    crate::monad::builtin::get_builtin_(tc, BuiltinId::BuiltinSizeInf)
}

/* -------------------------------------------------------------------------- */
/* Views (Monad/SizedTypes.hs:173-290)                                        */
/* -------------------------------------------------------------------------- */

/// `SizeView`.
#[derive(Clone, Copy, Debug)]
pub enum SizeView {
    SizeInf,
    SizeSuc(TermId),
    OtherSize(TermId),
}

/// `sizeView`: expects its argument to be reduced.
pub fn size_view(tc: &mut Tc<'_>, v: TermId) -> TCM<SizeView> {
    let inf = crate::monad::builtin::get_builtin_name(tc, BuiltinId::BuiltinSizeInf);
    let suc = crate::monad::builtin::get_builtin_name(tc, BuiltinId::BuiltinSizeSuc);
    let (Some(inf), Some(suc)) = (inf, suc) else {
        return crate::monad::base::impossible();
    };
    let v = tc.st.terms.force(v);
    if let Term::Def(x, _) = tc.st.terms.view(v) {
        let es = tc.st.terms.spine(v);
        if x == inf && es.is_empty() {
            return Ok(SizeView::SizeInf);
        }
        if x == suc && es.len() == 1 {
            if let Elim::Apply(_, u) = es[0] {
                return Ok(SizeView::SizeSuc(u));
            }
        }
    }
    Ok(SizeView::OtherSize(v))
}

/// `ProjectedVar`: a de Bruijn index under some projections.  Equality
/// ignores the `ProjOrigin`s.
#[derive(Clone, Debug)]
pub struct ProjectedVar {
    pub index: u32,
    pub projs: Vec<(ProjOrigin, QNameId)>,
}

impl PartialEq for ProjectedVar {
    fn eq(&self, o: &Self) -> bool {
        self.index == o.index
            && self.projs.len() == o.projs.len()
            && self.projs.iter().zip(&o.projs).all(|(a, b)| a.1 == b.1)
    }
}
impl Eq for ProjectedVar {}

/// `viewProjectedVar`, on a forced term.
pub fn view_projected_var(terms: &mut crate::syntax_internal::Terms, v: TermId) -> Option<ProjectedVar> {
    let v = terms.force(v);
    let Term::Var(i, _) = terms.view(v) else {
        return None;
    };
    let mut projs = Vec::new();
    for e in terms.spine(v) {
        match *e {
            Elim::Proj(o, q) => projs.push((o, q)),
            _ => return None,
        }
    }
    Some(ProjectedVar { index: i, projs })
}

/// `unviewProjectedVar`.
pub fn unview_projected_var(tc: &mut Tc<'_>, pv: &ProjectedVar) -> TermId {
    let es: Vec<Elim> = pv.projs.iter().map(|&(o, q)| Elim::Proj(o, q)).collect();
    tc.st.terms.var(Tier::Scratch, pv.index, &es)
}

/// `DeepSizeView`.
#[derive(Clone, Debug)]
pub enum DeepSizeView {
    DSizeInf,
    DSizeVar(ProjectedVar, u32),
    DSizeMeta(MetaId, Vec<Elim>, u32),
    DOtherSize(TermId),
}

/// `SizeViewComparable`.
#[derive(Clone, Debug)]
pub enum SizeViewComparable<A> {
    NotComparable,
    YesAbove(DeepSizeView, A),
    YesBelow(DeepSizeView, A),
}

/// `sizeViewComparable v w`: `YesAbove` if `v >= w`, `YesBelow` if
/// `v <= w`.
#[must_use]
pub fn size_view_comparable(v: &DeepSizeView, w: &DeepSizeView) -> SizeViewComparable<()> {
    use DeepSizeView::*;
    match (v, w) {
        (DSizeInf, _) => SizeViewComparable::YesAbove(w.clone(), ()),
        (_, DSizeInf) => SizeViewComparable::YesBelow(w.clone(), ()),
        (DSizeVar(x, n), DSizeVar(y, m)) if x == y => {
            if n >= m {
                SizeViewComparable::YesAbove(w.clone(), ())
            } else {
                SizeViewComparable::YesBelow(w.clone(), ())
            }
        }
        _ => SizeViewComparable::NotComparable,
    }
}

/// `sizeViewSuc_`.
pub fn size_view_suc_(tc: &mut Tc<'_>, suc: QNameId, v: DeepSizeView) -> DeepSizeView {
    use DeepSizeView::*;
    match v {
        DSizeInf => DSizeInf,
        DSizeVar(i, n) => DSizeVar(i, n + 1),
        DSizeMeta(x, vs, n) => DSizeMeta(x, vs, n + 1),
        DOtherSize(u) => DOtherSize(size_suc_(tc, suc, u)),
    }
}

/// `sizeViewPred k v`: decrement `v` by `k` (must be possible).
pub fn size_view_pred(k: u32, v: DeepSizeView) -> TCM<DeepSizeView> {
    use DeepSizeView::*;
    if k == 0 {
        return Ok(v);
    }
    match v {
        DSizeInf => Ok(DSizeInf),
        DSizeVar(i, n) if n >= k => Ok(DSizeVar(i, n - k)),
        DSizeMeta(x, vs, n) if n >= k => Ok(DSizeMeta(x, vs, n - k)),
        _ => crate::monad::base::impossible(),
    }
}

/// `sizeViewOffset`: the number of successors, `None` for `∞`.
#[must_use]
pub fn size_view_offset(v: &DeepSizeView) -> Option<u32> {
    use DeepSizeView::*;
    match v {
        DSizeInf => None,
        DSizeVar(_, n) | DSizeMeta(_, _, n) => Some(*n),
        DOtherSize(_) => Some(0),
    }
}

/// `removeSucs`: remove the successors common to both sides.
pub fn remove_sucs(v: DeepSizeView, w: DeepSizeView) -> TCM<(DeepSizeView, DeepSizeView)> {
    let k = match (size_view_offset(&v), size_view_offset(&w)) {
        (Some(n), Some(m)) => n.min(m),
        (Some(n), None) => n,
        (None, Some(m)) => m,
        (None, None) => 0,
    };
    Ok((size_view_pred(k, v)?, size_view_pred(k, w)?))
}

/// `unSizeView`.
pub fn un_size_view(tc: &mut Tc<'_>, v: SizeView) -> TCM<TermId> {
    match v {
        SizeView::SizeInf => prim_size_inf(tc),
        SizeView::SizeSuc(v) => size_suc(tc, 1, v),
        SizeView::OtherSize(v) => Ok(v),
    }
}

/// `unDeepSizeView`.
pub fn un_deep_size_view(tc: &mut Tc<'_>, v: &DeepSizeView) -> TCM<TermId> {
    use DeepSizeView::*;
    match v {
        DSizeInf => prim_size_inf(tc),
        DSizeVar(pv, n) => {
            let t = unview_projected_var(tc, pv);
            size_suc(tc, *n, t)
        }
        DSizeMeta(x, us, n) => {
            let t = tc.st.terms.meta_v(Tier::Scratch, *x, us);
            size_suc(tc, *n, t)
        }
        DOtherSize(u) => Ok(*u),
    }
}

/// `SizeMaxView`: a non-empty list.
pub type SizeMaxView = Vec<DeepSizeView>;

/// `maxViewMax`.
pub fn max_view_max(v: SizeMaxView, w: SizeMaxView) -> SizeMaxView {
    if matches!(v.first(), Some(DeepSizeView::DSizeInf))
        || matches!(w.first(), Some(DeepSizeView::DSizeInf))
    {
        return vec![DeepSizeView::DSizeInf];
    }
    // `Fold.foldr maxViewCons w v`.
    let mut acc = w;
    for x in v.into_iter().rev() {
        acc = max_view_cons(x, acc);
    }
    acc
}

/// `maxViewCons v ws = max v ws`: add `v` unless subsumed.
pub fn max_view_cons(v: DeepSizeView, ws: SizeMaxView) -> SizeMaxView {
    if matches!(ws.first(), Some(DeepSizeView::DSizeInf)) || matches!(v, DeepSizeView::DSizeInf) {
        return vec![DeepSizeView::DSizeInf];
    }
    match size_view_comparable_with_max(&v, &ws) {
        SizeViewComparable::NotComparable => {
            let mut out = Vec::with_capacity(ws.len() + 1);
            out.push(v);
            out.extend(ws);
            out
        }
        SizeViewComparable::YesAbove(_, rest) => {
            let mut out = Vec::with_capacity(rest.len() + 1);
            out.push(v);
            out.extend(rest);
            out
        }
        SizeViewComparable::YesBelow(..) => ws,
    }
}

/// `sizeViewComparableWithMax v ws`: find the `w` in `ws` that compares with
/// `v` and single it out; the payload is `ws` without it.
#[must_use]
pub fn size_view_comparable_with_max(
    v: &DeepSizeView,
    ws: &[DeepSizeView],
) -> SizeViewComparable<Vec<DeepSizeView>> {
    // The recursion walks `ws` left to right; the first comparable element
    // (or the last element, whatever it answers) decides.
    for (k, w) in ws.iter().enumerate() {
        let last = k + 1 == ws.len();
        let r = size_view_comparable(v, w);
        if matches!(r, SizeViewComparable::NotComparable) && !last {
            continue;
        }
        let mut rest: Vec<DeepSizeView> = ws[..k].to_vec();
        rest.extend(ws[k + 1..].iter().cloned());
        return match r {
            SizeViewComparable::NotComparable => SizeViewComparable::NotComparable,
            SizeViewComparable::YesAbove(d, ()) => SizeViewComparable::YesAbove(d, rest),
            SizeViewComparable::YesBelow(d, ()) => SizeViewComparable::YesBelow(d, rest),
        };
    }
    SizeViewComparable::NotComparable
}

/// `unMaxView`.
pub fn un_max_view(tc: &mut Tc<'_>, vs: &[DeepSizeView]) -> TCM<TermId> {
    let mut ts = Vec::with_capacity(vs.len());
    for v in vs {
        ts.push(un_deep_size_view(tc, v)?);
    }
    size_max(tc, &ts)
}

/// `deepSizeView`.  Precondition: sized types are enabled.  Iterative over
/// the `↑` chain.
pub fn deep_size_view(tc: &mut Tc<'_>, v: TermId) -> TCM<DeepSizeView> {
    let inf = crate::monad::builtin::get_builtin_name_(tc, BuiltinId::BuiltinSizeInf)?;
    let suc = crate::monad::builtin::get_builtin_name_(tc, BuiltinId::BuiltinSizeSuc)?;
    let mut sucs = 0u32;
    let mut v = v;
    let base = loop {
        let w = crate::reduce::reduce(tc, v)?;
        let w = tc.st.terms.force(w);
        match tc.st.terms.view(w) {
            Term::Def(x, _) => {
                let es = tc.st.terms.spine(w);
                if x == inf && es.is_empty() {
                    break DeepSizeView::DSizeInf;
                }
                if x == suc && es.len() == 1 {
                    if let Elim::Apply(_, u) = es[0] {
                        sucs += 1;
                        v = u;
                        continue;
                    }
                }
                break DeepSizeView::DOtherSize(w);
            }
            Term::Var(..) => match view_projected_var(&mut tc.st.terms, w) {
                Some(pv) => break DeepSizeView::DSizeVar(pv, 0),
                None => break DeepSizeView::DOtherSize(w),
            },
            Term::MetaV(x, _) => {
                let us = tc.st.terms.spine(w).to_vec();
                break DeepSizeView::DSizeMeta(x, us, 0);
            }
            _ => break DeepSizeView::DOtherSize(w),
        }
    };
    // `sizeViewSuc_ suc <$> loop u`, applied `sucs` times from the inside.
    let mut r = base;
    for _ in 0..sucs {
        r = size_view_suc_(tc, suc, r);
    }
    Ok(r)
}

/// `sizeMaxView`.  Iterative: a stack of frames, each a pending term or a
/// pending combination.
pub fn size_max_view(tc: &mut Tc<'_>, v: TermId) -> TCM<SizeMaxView> {
    let inf = crate::monad::builtin::get_builtin_name(tc, BuiltinId::BuiltinSizeInf);
    let suc = crate::monad::builtin::get_builtin_name(tc, BuiltinId::BuiltinSizeSuc);
    let max = crate::monad::builtin::get_builtin_name(tc, BuiltinId::BuiltinSizeMax);
    enum Frame {
        Eval(TermId),
        Suc,
        Max,
    }
    let mut work = vec![Frame::Eval(v)];
    let mut vals: Vec<SizeMaxView> = Vec::new();
    while let Some(f) = work.pop() {
        match f {
            Frame::Suc => {
                let Some(s) = suc else { return crate::monad::base::impossible() };
                let Some(x) = vals.pop() else { return crate::monad::base::impossible() };
                let mut out = Vec::with_capacity(x.len());
                for d in x {
                    out.push(size_view_suc_(tc, s, d));
                }
                vals.push(out);
            }
            Frame::Max => {
                // Operands were pushed left then right; the right is on top.
                let (Some(b), Some(a)) = (vals.pop(), vals.pop()) else {
                    return crate::monad::base::impossible();
                };
                vals.push(max_view_max(a, b));
            }
            Frame::Eval(v) => {
                let w = crate::reduce::reduce(tc, v)?;
                let w = tc.st.terms.force(w);
                let r = match tc.st.terms.view(w) {
                    Term::Def(x, _) => {
                        let es = tc.st.terms.spine(w).to_vec();
                        if Some(x) == inf && es.is_empty() {
                            Some(DeepSizeView::DSizeInf)
                        } else if Some(x) == suc && es.len() == 1 && matches!(es[0], Elim::Apply(..)) {
                            let Elim::Apply(_, u) = es[0] else { unreachable!() };
                            work.push(Frame::Suc);
                            work.push(Frame::Eval(u));
                            None
                        } else if Some(x) == max
                            && es.len() == 2
                            && matches!((es[0], es[1]), (Elim::Apply(..), Elim::Apply(..)))
                        {
                            let (Elim::Apply(_, u1), Elim::Apply(_, u2)) = (es[0], es[1]) else {
                                unreachable!()
                            };
                            // Evaluate u1 first (it ends up deeper in `vals`).
                            work.push(Frame::Max);
                            work.push(Frame::Eval(u2));
                            work.push(Frame::Eval(u1));
                            None
                        } else {
                            Some(DeepSizeView::DOtherSize(w))
                        }
                    }
                    Term::Var(..) => match view_projected_var(&mut tc.st.terms, w) {
                        Some(pv) => Some(DeepSizeView::DSizeVar(pv, 0)),
                        None => Some(DeepSizeView::DOtherSize(w)),
                    },
                    Term::MetaV(x, _) => {
                        let us = tc.st.terms.spine(w).to_vec();
                        Some(DeepSizeView::DSizeMeta(x, us, 0))
                    }
                    _ => Some(DeepSizeView::DOtherSize(w)),
                };
                if let Some(d) = r {
                    vals.push(vec![d]);
                }
            }
        }
    }
    match vals.pop() {
        Some(v) if vals.is_empty() => Ok(v),
        _ => crate::monad::base::impossible(),
    }
}

/* -------------------------------------------------------------------------- */
/* SIZELT stuff (SizedTypes.hs:49-252)                                        */
/* -------------------------------------------------------------------------- */

/// `ifBlocked t blocked unblocked`: reduce `t` and dispatch on whether it is
/// blocked.  The unblocked continuation gets the reduced term.
fn if_blocked<R>(
    tc: &mut Tc<'_>,
    t: TermId,
    blocked: impl FnOnce(&mut Tc<'_>, Blocker, TermId) -> TCM<R>,
    unblocked: impl FnOnce(&mut Tc<'_>, TermId) -> TCM<R>,
) -> TCM<R> {
    match crate::reduce::whnf(tc, t)? {
        crate::syntax_internal::Blocked::Blocked(b, t) => blocked(tc, b, t),
        crate::syntax_internal::Blocked::NotBlocked(_, t) => {
            // `ifBlocked` also treats a meta head as blocked.
            let t = tc.st.terms.force(t);
            if let Term::MetaV(x, _) = tc.st.terms.view(t) {
                return blocked(tc, Blocker::UnblockOnMeta(x), t);
            }
            unblocked(tc, t)
        }
    }
}

/// `addConstraint b (CheckSizeLtSat t)`.
fn postpone_size_lt_sat(tc: &mut Tc<'_>, b: Blocker, t: TermId) -> TCM<()> {
    let p = tc.st.terms.promote(t);
    crate::constraints::add_constraint(tc, b, crate::monad::state::Constraint::CheckSizeLtSat(p))
}

/// `checkSizeLtSat t` (`SizedTypes.hs:54`): check that `t` is either not a
/// `SIZELT` or a non-empty one.
pub fn check_size_lt_sat(tc: &mut Tc<'_>, t: TermId) -> TCM<()> {
    if !have_size_lt(tc) {
        return Ok(());
    }
    if_blocked(
        tc,
        t,
        |tc, b, t| postpone_size_lt_sat(tc, b, t),
        |tc, t| {
            let Some(b) = is_size_type_term(tc, t) else {
                return Ok(());
            };
            match b {
                BoundedSize::BoundedNo => Ok(()),
                BoundedSize::BoundedLt(b) => if_blocked(
                    tc,
                    b,
                    |tc, x, _| postpone_size_lt_sat(tc, x, t),
                    |tc, b| {
                        // `catchConstraint (CheckSizeLtSat t) $ unlessM
                        // (checkSizeNeverZero b) $ typeError $ EmptyTypeOfSizes t`
                        crate::monad::base::catch_pattern_err(
                            tc,
                            |tc| {
                                if check_size_never_zero(tc, b)? {
                                    Ok(())
                                } else {
                                    crate::rules::generic_error(
                                        tc,
                                        "EmptyTypeOfSizes: Possibly empty type of sizes",
                                    )
                                }
                            },
                            |tc, blk| postpone_size_lt_sat(tc, blk, t),
                        )
                    },
                ),
            }
        },
    )
}

/// `checkSizeNeverZero u`: precondition `u` reduced and not blocked.  Throws
/// a pattern violation if undecided.
pub fn check_size_never_zero(tc: &mut Tc<'_>, u: TermId) -> TCM<bool> {
    match size_view(tc, u)? {
        SizeView::SizeInf | SizeView::SizeSuc(_) => Ok(true),
        SizeView::OtherSize(u) => {
            let u = tc.st.terms.force(u);
            match tc.st.terms.view(u) {
                Term::Var(i, _) if tc.st.terms.spine(u).is_empty() => {
                    check_size_var_never_zero(tc, i)
                }
                _ => Ok(false),
            }
        }
    }
}

/// `checkSizeVarNeverZero i` (`SizedTypes.hs:136`): is variable `i`
/// ensured to be `> 0` by the bounds of the later variables in context?
pub fn check_size_var_never_zero(tc: &mut Tc<'_>, i: u32) -> TCM<bool> {
    // `ts <- map ctxEntryType . cxTake i <$> getContext`: the types of the
    // `i` innermost entries, each in the context *it* lives in (unraised, as
    // upstream: `minSizeValAux` reads the bounds as indices relative to each
    // entry's own position).
    let mut ts: Vec<Type> = Vec::with_capacity(i as usize);
    for k in 0..i {
        let Some(t) = crate::conversion::elims::type_of_bv(tc, k) else {
            return crate::monad::base::impossible();
        };
        ts.push(t);
    }
    // `minSizeValAux ts (repeat 0)`.  `ns` is the infinite list of minimal
    // values; `ns[j]` is the value for the variable `j` entries further out
    // than the current one.
    let mut ns: std::collections::VecDeque<i64> = std::collections::VecDeque::new();
    let mut n: i64 = 0;
    let mut blockers: Vec<Blocker> = Vec::new();
    let get = |ns: &std::collections::VecDeque<i64>, j: usize| ns.get(j).copied().unwrap_or(0);
    for t in ts {
        // `n` is the min. value for variable 0, which has type `t`.
        // `cont = minSizeValAux ts ns`: shift to the next variable.
        let mut next_ns = ns.clone();
        let wb = crate::reduce::whnf(tc, t.term)?;
        let blocked_on = match &wb {
            crate::syntax_internal::Blocked::Blocked(b, _) => Some(b.clone()),
            crate::syntax_internal::Blocked::NotBlocked(_, t) => {
                let t = tc.st.terms.force(*t);
                match tc.st.terms.view(t) {
                    Term::MetaV(x, _) => Some(Blocker::UnblockOnMeta(x)),
                    _ => None,
                }
            }
        };
        if let Some(b) = blocked_on {
            blockers.push(b);
        } else {
            let t = wb.ignore();
            if let Some(BoundedSize::BoundedLt(u)) = is_size_type_term(tc, t) {
                let ub = crate::reduce::whnf(tc, u)?;
                let ub_blocked = match &ub {
                    crate::syntax_internal::Blocked::Blocked(b, _) => Some(b.clone()),
                    crate::syntax_internal::Blocked::NotBlocked(_, u) => {
                        let u = tc.st.terms.force(*u);
                        match tc.st.terms.view(u) {
                            Term::MetaV(x, _) => Some(Blocker::UnblockOnMeta(x)),
                            _ => None,
                        }
                    }
                };
                if let Some(b) = ub_blocked {
                    blockers.push(b);
                } else {
                    let u = ub.ignore();
                    match deep_size_view(tc, u)? {
                        // Variable 0 has bound `< j + m`, so
                        // `minval(j) >= n + 1 - m`.
                        DeepSizeView::DSizeVar(pv, m) if pv.projs.is_empty() => {
                            let j = pv.index as usize;
                            while next_ns.len() <= j {
                                next_ns.push_back(0);
                            }
                            let cur = get(&next_ns, j);
                            next_ns[j] = cur.max(n + 1 - i64::from(m));
                        }
                        DeepSizeView::DSizeMeta(x, _, _) => {
                            blockers.push(Blocker::UnblockOnMeta(x));
                        }
                        _ => {}
                    }
                }
            }
        }
        // `minSizeValAux ts ns'`: the head of `ns'` is the next `n`.
        n = next_ns.pop_front().unwrap_or(0);
        ns = next_ns;
    }
    if n > 0 {
        return Ok(true);
    }
    let blocker = Blocker::all(blockers);
    if blocker.is_always() {
        Ok(false)
    } else {
        pattern_violation(blocker)
    }
}

/// `isBounded i`.
pub fn is_bounded(tc: &mut Tc<'_>, i: u32) -> TCM<BoundedSize> {
    let Some(t) = crate::conversion::elims::type_of_bv_shifted(tc, i) else {
        return crate::monad::base::impossible();
    };
    is_bounded_size_type(tc, t)
}

/// `isBoundedProjVar pv = isBoundedSizeType =<< infer (unviewProjectedVar pv)`.
pub fn is_bounded_proj_var(tc: &mut Tc<'_>, pv: &ProjectedVar) -> TCM<BoundedSize> {
    if pv.projs.is_empty() {
        return is_bounded(tc, pv.index);
    }
    let v = unview_projected_var(tc, pv);
    let t = crate::check_internal::infer(tc, v)?;
    is_bounded_size_type(tc, t)
}

/// `isBoundedSizeType t`.
pub fn is_bounded_size_type(tc: &mut Tc<'_>, t: Type) -> TCM<BoundedSize> {
    let v = crate::reduce::reduce(tc, t.term)?;
    let v = tc.st.terms.force(v);
    if let Term::Def(x, _) = tc.st.terms.view(v) {
        let es = tc.st.terms.spine(v);
        if es.len() == 1 {
            if let Elim::Apply(_, u) = es[0] {
                let sizelt = crate::monad::builtin::get_builtin(tc, BuiltinId::BuiltinSizeLt);
                let is = match sizelt {
                    Some(s) => {
                        let s = tc.st.terms.force(s);
                        matches!(tc.st.terms.view(s), Term::Def(y, _) if y == x && tc.st.terms.spine(s).is_empty())
                    }
                    None => false,
                };
                return Ok(if is { BoundedSize::BoundedLt(u) } else { BoundedSize::BoundedNo });
            }
        }
    }
    Ok(BoundedSize::BoundedNo)
}

/// `trySizeUniv cmp t m n x els1 y els2` (`SizedTypes.hs:232`): the last
/// resort for a comparison of two definitions with different heads,
/// accounting for `Size< i =< Size`.
#[allow(clippy::too_many_arguments)]
pub fn try_size_univ(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    t: CompareAs,
    m: TermId,
    n: TermId,
    x: QNameId,
    els1: &[Elim],
    y: QNameId,
    els2: &[Elim],
) -> TCM<()> {
    let failure = |tc: &mut Tc<'_>| crate::conversion::fail_conversion(tc, cmp, m, n, t);
    let (Some(size), Some(sizelt)) = get_builtin_size(tc) else {
        return failure(tc);
    };
    let force_infty = |tc: &mut Tc<'_>, u: TermId| -> TCM<()> {
        let inf = prim_size_inf(tc)?;
        compare_sizes(tc, Comparison::CmpEq, u, inf)
    };
    match (cmp, els1, els2) {
        // `Size< _ <= Size`: true.
        (Comparison::CmpLeq, [_], []) if x == sizelt && y == size => Ok(()),
        // `Size< u = Size` forces `u = ∞`.
        (_, [Elim::Apply(_, u)], []) if x == sizelt && y == size => force_infty(tc, *u),
        (_, [], [Elim::Apply(_, u)]) if x == size && y == sizelt => force_infty(tc, *u),
        _ => failure(tc),
    }
}

/* -------------------------------------------------------------------------- */
/* Size comparison (SizedTypes.hs:292-414)                                    */
/* -------------------------------------------------------------------------- */

/// `compareSizes cmp u v`.
pub fn compare_sizes(tc: &mut Tc<'_>, cmp: Comparison, u: TermId, v: TermId) -> TCM<()> {
    let us = size_max_view(tc, u)?;
    let vs = size_max_view(tc, v)?;
    compare_max_views(tc, cmp, &us, &vs)
}

/// `compareMaxViews cmp us vs`.
pub fn compare_max_views(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    us: &[DeepSizeView],
    vs: &[DeepSizeView],
) -> TCM<()> {
    match (cmp, us, vs) {
        (Comparison::CmpLeq, _, [DeepSizeView::DSizeInf, ..]) => Ok(()),
        (cmp, [u], [v]) => compare_size_views(tc, cmp, u.clone(), v.clone()),
        (Comparison::CmpLeq, us, [v]) => {
            for u in us {
                compare_size_views(tc, cmp, u.clone(), v.clone())?;
            }
            Ok(())
        }
        (Comparison::CmpLeq, us, vs) => {
            for u in us {
                compare_below_max(tc, u, vs)?;
            }
            Ok(())
        }
        (Comparison::CmpEq, us, vs) => {
            compare_max_views(tc, Comparison::CmpLeq, us, vs)?;
            compare_max_views(tc, Comparison::CmpLeq, vs, us)
        }
    }
}

/// `c1 `catchError` const c2`: TCM's `catchError` restores the state
/// before running the handler.
fn alt(
    tc: &mut Tc<'_>,
    c1: impl FnOnce(&mut Tc<'_>) -> TCM<()>,
    c2: impl FnOnce(&mut Tc<'_>) -> TCM<()>,
) -> TCM<()> {
    let mark = tc.st.undo_mark();
    match c1(tc) {
        Ok(()) => {
            tc.st.commit(mark);
            Ok(())
        }
        Err(e) if e.is_refusal() => {
            tc.st.commit(mark);
            Err(e)
        }
        Err(_) => {
            tc.st.rollback(mark);
            c2(tc)
        }
    }
}

/// `dontAssignMetas`.
fn dont_assign_metas<R>(tc: &mut Tc<'_>, f: impl FnOnce(&mut Tc<'_>) -> TCM<R>) -> TCM<R> {
    tc.scoped(|e| e.flags.set_assign_metas(false), f)
}

/// `compareBelowMax u vs`: `u <= max vs`, precondition `size vs >= 2`.
pub fn compare_below_max(tc: &mut Tc<'_>, u: &DeepSizeView, vs: &[DeepSizeView]) -> TCM<()> {
    let u0 = u.clone();
    let vs0 = vs.to_vec();
    alt(
        tc,
        |tc| {
            dont_assign_metas(tc, |tc| {
                // `Fold.foldr1 alt $ fmap (compareSizeViews CmpLeq u) vs`.
                try_each(tc, u, vs)
            })
        },
        move |tc| {
            let u = un_deep_size_view(tc, &u0)?;
            let v = un_max_view(tc, &vs0)?;
            let size = size_type(tc)?;
            give_up(tc, Comparison::CmpLeq, size, u, v)
        },
    )
}

/// `foldr1 alt [c_1, …, c_n]` = `c_1 `alt` (c_2 `alt` … c_n)`.
fn try_each(tc: &mut Tc<'_>, u: &DeepSizeView, vs: &[DeepSizeView]) -> TCM<()> {
    // Iterative: try each alternative in turn, rolling back a failure;
    // the last one's error is the result.
    let mut i = 0;
    loop {
        let v = vs[i].clone();
        if i + 1 == vs.len() {
            return compare_size_views(tc, Comparison::CmpLeq, u.clone(), v);
        }
        let mark = tc.st.undo_mark();
        match compare_size_views(tc, Comparison::CmpLeq, u.clone(), v) {
            Ok(()) => {
                tc.st.commit(mark);
                return Ok(());
            }
            Err(e) if e.is_refusal() => {
                tc.st.commit(mark);
                return Err(e);
            }
            Err(_) => {
                tc.st.rollback(mark);
                i += 1;
            }
        }
    }
}

/// `compareSizeViews cmp s1' s2'`.
pub fn compare_size_views(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    s1p: DeepSizeView,
    s2p: DeepSizeView,
) -> TCM<()> {
    use DeepSizeView::*;
    let size = size_type(tc)?;
    let (s1, s2) = remove_sucs(s1p, s2p)?;
    let failure = |tc: &mut Tc<'_>, s1: &DeepSizeView, s2: &DeepSizeView| -> TCM<()> {
        let u = un_deep_size_view(tc, s1)?;
        let v = un_deep_size_view(tc, s2)?;
        crate::conversion::fail_conversion(tc, cmp, u, v, CompareAs::AsSizes)
    };
    let continue_ = |tc: &mut Tc<'_>, c: Comparison, s1: &DeepSizeView, s2: &DeepSizeView| -> TCM<()> {
        let u = un_deep_size_view(tc, s1)?;
        let v = un_deep_size_view(tc, s2)?;
        crate::conversion::compare_atom(tc, c, CompareAs::AsSizes, u, v)
    };
    match (cmp, &s1, &s2) {
        (Comparison::CmpLeq, _, DSizeInf) => Ok(()),
        (Comparison::CmpEq, DSizeInf, DSizeInf) => Ok(()),
        (Comparison::CmpEq, DSizeVar(..), DSizeInf) => failure(tc, &s1, &s2),
        (_, DSizeInf, DSizeVar(..)) => failure(tc, &s1, &s2),
        (_, DSizeInf, _) => continue_(tc, Comparison::CmpEq, &s1, &s2),
        (Comparison::CmpLeq, DSizeVar(i, n), DSizeVar(j, m)) if i == j => {
            if n <= m {
                Ok(())
            } else {
                failure(tc, &s1, &s2)
            }
        }
        (Comparison::CmpLeq, DSizeVar(i, n), DSizeVar(..)) => {
            let n = *n;
            match is_bounded_proj_var(tc, i)? {
                BoundedSize::BoundedNo => failure(tc, &s1, &s2),
                BoundedSize::BoundedLt(u1) => {
                    // now we have i < u', in the worst case i+1 = u', and we
                    // want to check i+n <= v
                    let v = un_deep_size_view(tc, &s2)?;
                    if n > 0 {
                        let u2 = size_suc(tc, n - 1, u1)?;
                        compare_sizes(tc, cmp, u2, v)
                    } else {
                        let v1 = size_suc(tc, 1, v)?;
                        compare_sizes(tc, cmp, u1, v1)
                    }
                }
            }
        }
        (Comparison::CmpLeq, _, _) => {
            let u = un_deep_size_view(tc, &s1)?;
            let v = un_deep_size_view(tc, &s2)?;
            if trivial(tc, u, v)? {
                Ok(())
            } else {
                give_up(tc, Comparison::CmpLeq, size, u, v)
            }
        }
        (Comparison::CmpEq, _, _) => continue_(tc, cmp, &s1, &s2),
    }
}

/// `giveUp cmp size u v`: postpone as a constraint if metas may be
/// assigned, otherwise fail hard (we may be testing alternatives).
pub fn give_up(tc: &mut Tc<'_>, cmp: Comparison, _size: Type, u: TermId, v: TermId) -> TCM<()> {
    if tc.env.flags.assign_metas() {
        let u = crate::meta_vars::instantiate_full::instantiate_full(tc, u)?;
        let v = crate::meta_vars::instantiate_full::instantiate_full(tc, v)?;
        let b1 = crate::meta_vars::unblock_on_any_meta_in(tc, u)?;
        let b2 = crate::meta_vars::unblock_on_any_meta_in(tc, v)?;
        let unblock = Blocker::any([b1, b2]);
        let lhs = tc.st.terms.promote(u);
        let rhs = tc.st.terms.promote(v);
        let ty = crate::conversion::dummy_type(tc);
        crate::constraints::add_constraint(
            tc,
            unblock,
            crate::monad::state::Constraint::ValueCmp {
                cmp: Comparison::CmpLeq,
                as_kind: crate::monad::state::CompareAsKind::Sizes,
                ty,
                lhs,
                rhs,
            },
        )
    } else {
        crate::conversion::fail_conversion(tc, cmp, u, v, CompareAs::AsSizes)
    }
}

/// `trivial u v`: is the constraint trivial, like `X <= X+1`?
pub fn trivial(tc: &mut Tc<'_>, u: TermId, v: TermId) -> TCM<bool> {
    let r = (|| -> TCM<bool> {
        let (e, n) = old_size_expr(tc, u)?;
        let (e2, n2) = old_size_expr(tc, v)?;
        Ok(e == e2 && n <= n2)
    })();
    match r {
        Ok(b) => Ok(b),
        Err(e) if e.is_refusal() => Err(e),
        Err(_) => Ok(false),
    }
}

/// `OldSizeExpr`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum OldSizeExpr {
    SizeMeta(MetaId, Vec<u32>),
    Rigid(u32),
}

/// `oldSizeExpr u`: a size expression with offset, or a pattern violation.
pub fn old_size_expr(tc: &mut Tc<'_>, u: TermId) -> TCM<(OldSizeExpr, i64)> {
    let mut off = 0i64;
    let mut u = u;
    loop {
        let w = crate::reduce::reduce(tc, u)?;
        match size_view(tc, w)? {
            SizeView::SizeInf => return pattern_violation(Blocker::never()),
            SizeView::SizeSuc(v) => {
                off += 1;
                u = v;
            }
            SizeView::OtherSize(w) => {
                let w = tc.st.terms.force(w);
                return match tc.st.terms.view(w) {
                    Term::Var(i, _) if tc.st.terms.spine(w).is_empty() => {
                        Ok((OldSizeExpr::Rigid(i), off))
                    }
                    Term::MetaV(m, _) => {
                        let es = tc.st.terms.spine(w).to_vec();
                        match meta_args_as_vars(tc, &es) {
                            Some(xs) if fast_distinct(&xs) => Ok((OldSizeExpr::SizeMeta(m, xs), off)),
                            _ => pattern_violation(Blocker::never()),
                        }
                    }
                    _ => pattern_violation(Blocker::never()),
                };
            }
        }
    }
}

/// `mapM isVar es` of `oldSizeExpr`/`sizeExpr`.
pub(crate) fn meta_args_as_vars(tc: &mut Tc<'_>, es: &[Elim]) -> Option<Vec<u32>> {
    let mut xs = Vec::with_capacity(es.len());
    for e in es {
        let v = match *e {
            Elim::Proj(..) => return None,
            Elim::IApply(_, _, v) | Elim::Apply(_, v) => v,
        };
        let v = tc.st.terms.force(v);
        match tc.st.terms.view(v) {
            Term::Var(i, _) if tc.st.terms.spine(v).is_empty() => xs.push(i),
            _ => return None,
        }
    }
    Some(xs)
}

pub(crate) fn fast_distinct(xs: &[u32]) -> bool {
    let mut s: Vec<u32> = xs.to_vec();
    s.sort_unstable();
    s.windows(2).all(|w| w[0] != w[1])
}

/* -------------------------------------------------------------------------- */
/* Size constraints (SizedTypes.hs:416-472)                                   */
/* -------------------------------------------------------------------------- */

/// `isSizeConstraint_ isSizeType p c` on a stored constraint.
pub fn is_size_constraint(
    tc: &mut Tc<'_>,
    test: &SizeTypeTest,
    p: impl Fn(Comparison) -> bool,
    c: &crate::monad::state::Constraint,
) -> bool {
    use crate::monad::state::{CompareAsKind, Constraint};
    match c {
        Constraint::ValueCmp { cmp, as_kind: CompareAsKind::Sizes, .. } => p(*cmp),
        Constraint::ValueCmp { cmp, as_kind: CompareAsKind::TermsOf, ty, .. } => {
            p(*cmp) && test.test(&mut tc.st.terms, ty.get().term).is_some()
        }
        _ => false,
    }
}

/// `isSizeProblem pid`: does the problem consist only of size constraints?
pub fn is_size_problem(tc: &mut Tc<'_>, pid: agda_syntax::common::ProblemId) -> bool {
    let Some(test) = is_size_type_test(tc) else {
        // `isSizeTypeTest` is `const Nothing`, so `all` holds only for a
        // problem with no constraints at all.
        return tc.st.constraints_for_problem(pid).is_empty();
    };
    let cs = tc.st.constraints_for_problem(pid);
    cs.into_iter().all(|c| {
        let k = tc.st.constraint(c).constraint.value.clone();
        is_size_constraint(tc, &test, |_| true, &k)
    })
}

/// `Sort::SizeUniv`?
#[must_use]
pub fn is_size_univ(tc: &mut Tc<'_>, s: crate::syntax_internal::SortId) -> bool {
    matches!(tc.st.terms.view_sort(s), Sort::SizeUniv)
}

/* -------------------------------------------------------------------------- */
/* coerceSize (Conversion.hs:1347-1400)                                       */
/* -------------------------------------------------------------------------- */

/// `coerceSize cmp v t1 t2`: account for `k : (Size< j) <= (Size< k + 1)`
/// with upstream's "cheap heuristics".  Off `--sized-types` (no size type)
/// it is `compareType cmp t1 t2`.
pub fn coerce_size(tc: &mut Tc<'_>, cmp: Comparison, v: TermId, t1: Type, t2: Type) -> TCM<()> {
    crate::rules::modality::work_on_types(tc, |tc| {
        let fallback = |tc: &mut Tc<'_>| crate::conversion::compare_type(tc, cmp, t1, t2);
        if !sized_types_option(tc) {
            return fallback(tc);
        }
        let done = |tc: &mut Tc<'_>| -> TCM<()> {
            match is_size_type_reduced(tc, t1)? {
                None => crate::conversion::compare_type(tc, cmp, t1, t2),
                Some(_) => Ok(()),
            }
        };
        // "If t1 is a meta and t2 a type like Size< v2, we need to make sure
        // we do not miss the constraint v < v2!"
        let Some(b2) = is_size_type_reduced(tc, t2)? else {
            return fallback(tc);
        };
        // "If v is not a size suitable for the solver, like a neutral term,
        // we can only rely on the type."
        let mv = size_max_view(tc, v)?;
        if mv.iter().any(|d| matches!(d, DeepSizeView::DOtherSize(_))) {
            return fallback(tc);
        }
        // "do not instantiate metas here (triggers issue 1203)".
        let ok = crate::conversion::try_conversion(tc, |tc| {
            dont_assign_metas(tc, |tc| crate::conversion::compare_type(tc, cmp, t1, t2))
        })?;
        if ok {
            return Ok(());
        }
        match b2 {
            // `t2 = Size`.  We are done!
            BoundedSize::BoundedNo => done(tc),
            // `t2 = Size< v2`.
            BoundedSize::BoundedLt(v2) => match size_view(tc, v2)? {
                SizeView::SizeInf => done(tc),
                SizeView::OtherSize(_) => {
                    // "Issue 1203: For now, just treat v < v2 as suc v <= v2".
                    let vinc = size_suc(tc, 1, v)?;
                    compare_sizes(tc, Comparison::CmpLeq, vinc, v2)?;
                    done(tc)
                }
                // `v2 = a2 + 1`: try `v <= a2`.
                SizeView::SizeSuc(a2) => {
                    compare_sizes(tc, Comparison::CmpLeq, v, a2)?;
                    done(tc)
                }
            },
        }
    })
}
